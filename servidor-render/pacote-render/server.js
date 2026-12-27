// Reinos Voxel — Servidor Multiplayer (grátis, sem dependências)
// WebSocket implementado com módulos nativos do Node (http + crypto).
// Zero dependências de propósito: sobe em qualquer plano free só com
// `node server.js`, sem npm install (decisão do Pacote E vs. lib `ws`:
// o parser abaixo foi endurecido — máscara obrigatória, RSV, frames de
// controle, teto de tamanho, backpressure e rate-limit por tipo).
//
// PACOTE A (21/12/2026): protocolo alinhado com o cliente do jogo.
// PACOTE E (21/12/2026): multiplayer de verdade —
//   * token secreto de conta guest: o 1º hello reivindica o personagem
//     (servidor guarda só o SHA-256); sem o token ninguém entra como você;
//   * nome de herói único (registro persistente); colisão ganha sufixo e
//     o nome final volta no welcome;
//   * chat moderado: filtro de palavrões, links/telefone barrados,
//     anti-spam/repetição, canais geral/grupo/guilda roteados de verdade,
//     denúncia (/denunciar) com silêncio automático após 3 denúncias;
//   * convites com validade, aceite de guilda de verdade, grupo máx. 4;
//   * limites: conexões por IP/total, hello com prazo, ociosidade,
//     rate-limit por tipo de mensagem, Origin opcional via env.
// Envelope único nos dois sentidos: { v:1, t:'tipo', seq, ts, d:{...} }
// Cliente -> servidor: hello, input, action, chat, party_invite,
//   party_accept, party_leave, guild_create, guild_invite, guild_accept,
//   guild_leave, report, ping
// Servidor -> cliente: welcome, snapshot, chat, party_state, guild_state,
//   invite, error, pong
// O cliente manda INTENÇÃO de movimento (mx/mz) + posição declarada; o
// servidor valida com teto de velocidade — anti-teleporte de verdade.
// Limite honesto (decisão 94): inimigos/chefões/loot seguem locais de cada
// jogador nesta etapa; o compartilhado é presença, movimento validado,
// ações animadas, HP, chat, grupo e guilda. Mundo autoritativo completo
// (monstros no servidor) é o próximo salto, não fingido aqui.
const http = require('http');
const crypto = require('crypto');
const fs = require('fs');
const path = require('path');

const PORT = process.env.PORT || 8080;
const SAVE_FILE = process.env.JOGADORES_FILE || path.join(__dirname, 'jogadores.json');
const TICK_MS = 50;                // simulacao 20x/s (combate/mobs responsivos)
const SNAPSHOT_EVERY = 2;          // ECONOMIA BANDA 2026-12-27: snapshot 10x/s (Render free 5GB)
const ROSTER_FULL_MS = 10000;      // campos fixos: join/mudanca + reenvio raro de seguranca
const WORLD = 378;                 // limite do mapa (±378, igual ao cliente BOUND=380)
const MAX_FRAME = 262144; /* save na nuvem cabe numa mensagem */           // mesmo teto do cliente (NET_MAX_MSG)
const CLASS_SPEED = { guerreiro: 6.3, patrulheiro: 7.0, ronin: 7.5, mago: 6.6, necromante: 6.5, arcano: 7.1, druida: 6.9, marionetes: 7.1, paladino: 6.9, cronomante: 7.1, engenheiro: 6.9, pirata: 7.1, berserker: 6.5, xama: 6.7, duelista: 7.9 };
const SPEED_TOLERANCE = 1.45;      // folga p/ bônus de velocidade legítimos
const SPAWN = { x: 0, z: 182 };    // vila do Vale (spawn do cliente)
const MAX_CONN = 200;              // teto total de conexões
const MAX_CONN_IP = 5;             // teto por IP (família/casa ok, flood não)
const HELLO_TIMEOUT_MS = 10000;    // conectou e não disse hello: cai
const IDLE_TIMEOUT_MS = 150000;    // sem mensagem nem pong: cai (ping do servidor mantem vivo)
const PARTY_MAX = 4;
const INVITE_TTL_MS = 60000;
const ALLOWED_ORIGINS = (process.env.ALLOWED_ORIGINS || '').split(',').map(s => s.trim()).filter(Boolean);

// characterId -> {name, cls, level, x, z, guild, tokenHash}
let salvos = {};           // characterId -> registro do personagem
let contas = {};           // usuario -> {salt,hash,charId,sessionHash,sessionExp,criadaEm}
let nuvem = {};            // chave (conta ou char:id) -> {save,savedAt,level,cls}
let statsRank = {};        // characterId -> {name,cls,level,kills,bosses,tower,dungeons,power}
try {
  const bruto = JSON.parse(fs.readFileSync(SAVE_FILE, 'utf8')) || {};
  if (bruto.__v2) { salvos = bruto.chars || {}; contas = bruto.contas || {}; nuvem = bruto.nuvem || {}; statsRank = bruto.stats || {}; }
  else salvos = bruto;     // formato antigo (so personagens): migra sem perder nada
} catch { salvos = {}; }
let salvando = false, salvarPendente = false;
function salvar() {
  if (salvando) { salvarPendente = true; return; }
  salvando = true;
  const tmp = SAVE_FILE + '.tmp';
  fs.writeFile(tmp, JSON.stringify({ __v2: 1, chars: salvos, contas, nuvem, stats: statsRank }), (err) => {
    const fim = () => { salvando = false; if (salvarPendente) { salvarPendente = false; salvar(); } };
    if (!err) fs.rename(tmp, SAVE_FILE, fim); else fim();
  });
}
setInterval(() => salvar(), 15000); /* chama a versao atual (com mercado/autoridade), nao a original */

const clientes = new Map();        // socket -> jogador
const porNome = new Map();         // nome minúsculo -> jogador online
const grupos = new Map();          // partyId -> Set<jogador>
const porIp = new Map();           // ip -> nº de conexões
const denuncias = new Map();       // characterId -> {de:Set, ate:timestamp silêncio}

const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
function cleanName(v) {
  if (typeof v !== 'string') return null;
  const n = v.replace(/[<>&"'`]/g, '').replace(/\s+/g, ' ').trim().slice(0, 16);
  return n.length >= 3 ? n : null;
}
function cleanText(v, max) {
  return String(v || '').replace(/[<>&"'`]/g, '').slice(0, max).trim();
}
function cleanId(v) {
  return typeof v === 'string' && /^[a-zA-Z0-9-]{4,80}$/.test(v) ? v : null;
}
function hashToken(token) {
  return crypto.createHash('sha256').update(String(token)).digest('hex');
}
function tokenOk(esperadoHash, token) {
  if (!esperadoHash) return true;               // personagem ainda não reivindicado
  if (typeof token !== 'string' || token.length < 16) return false;
  const a = Buffer.from(esperadoHash), b = Buffer.from(hashToken(token));
  return a.length === b.length && crypto.timingSafeEqual(a, b);
}
// nome único: registro persistente + quem está online
function nomeLivre(nome, charId) {
  const chave = nome.toLowerCase();
  const online = porNome.get(chave);
  if (online && online.id !== charId) return false;
  for (const [id, s] of Object.entries(salvos)) {
    if (id !== charId && s && typeof s.name === 'string' && s.name.toLowerCase() === chave) return false;
  }
  return true;
}
function nomeUnico(nome, charId) {
  if (nomeLivre(nome, charId)) return nome;
  for (let i = 2; i < 100; i++) {
    const cand = (nome.slice(0, 14) + i).slice(0, 16);
    if (nomeLivre(cand, charId)) return cand;
  }
  return nome.slice(0, 12) + Math.floor(Math.random() * 900 + 100);
}

// --- moderação de chat (mínima, de verdade) ---
const PALAVROES = ['porra', 'caralho', 'puta', 'merda', 'foda', 'fodase', 'cuzao', 'viado',
  'buceta', 'piroca', 'xoxota', 'arrombado', 'desgracado', 'vagabunda', 'piranha', 'otario',
  'imbecil', 'idiota', 'babaca', 'corno', 'fdp', 'pqp', 'vsf', 'tnc'];
function moderarChat(texto) {
  // links e telefone: criança pode jogar — contato externo não passa
  if (/(https?:\/\/|www\.|\.com\b|\.net\b|\.br\b|wa\.me|t\.me|discord\.gg)/i.test(texto)) return null;
  if (/(\d[\s.-]?){8,}\d/.test(texto)) return null;
  let out = texto;
  const norm = s => s.normalize('NFD').replace(/[\u0300-\u036f]/g, '').toLowerCase();
  for (const p of PALAVROES) {
    const re = new RegExp('\\b' + p.split('').join('[\\s._-]*') + '\\b', 'gi');
    out = out.replace(re, m => '*'.repeat(Math.min(m.length, 8)));
  }
  // versão sem acento também (ex.: cuzao com til): compara palavra a palavra
  out = out.split(/(\s+)/).map(palavra => {
    const n = norm(palavra).replace(/[^a-z]/g, '');
    return n.length <= 14 && PALAVROES.some(p => n === p || n.startsWith(p) || (p.length >= 6 && n.includes(p)))
      ? '*'.repeat(Math.min(palavra.length, 8)) : palavra;
  }).join('');
  return out;
}

let serverSeq = 0;
function enviar(socket, t, d) {
  if (socket.destroyed || !socket.writable) return;
  if (socket.writableLength > 262144) return;   // backpressure: cliente lento perde snapshot, não trava o servidor
  const dados = Buffer.from(JSON.stringify({ v: 1, t, seq: ++serverSeq, ts: Date.now(), d: d || {} }));
  const len = dados.length;
  let cab;
  if (len < 126) { cab = Buffer.from([0x81, len]); }
  else if (len < 65536) { cab = Buffer.alloc(4); cab[0] = 0x81; cab[1] = 126; cab.writeUInt16BE(len, 2); }
  else { cab = Buffer.alloc(10); cab[0] = 0x81; cab[1] = 127; cab.writeBigUInt64BE(BigInt(len), 2); }
  try { socket.write(Buffer.concat([cab, dados])); } catch {}
}
function broadcast(t, d, exceto) {
  for (const [s, j] of clientes) if (j.id && s !== exceto) enviar(s, t, d);
}

/* =====================================================================
   PETS + LOTES DE CASA (2026-12-23, pedido do Eduardo)
   Causa: snapshot nao levava pet nenhum (pet do outro invisivel) e a
   casa era um lote unico fixo (0,120) p/ todo mundo / visita sempre
   no mesmo lugar. Agora: pet validado no snapshot (forma/nivel/cor/
   posicao; cliente antigo ganha Fagulha padrao ao lado do dono) e
   bairro de lotes: cada dono com casa ganha lote proprio persistido
   em salvos[charId].casa; lista de casas vai em 'houses' (welcome +
   mudanca), visita teleporta p/ o lote DO DONO com decor/nivel.
   ===================================================================== */
const LOTES_CASA = (() => {
  const lotes = [{ x: 0, z: 120 }];               // lote 0: o de sempre (norte da vila)
  for (const x of [34, 68, 102, -102]) lotes.push({ x, z: 120 });
  for (const z of [86, 52, 18, -16, -50])
    for (const x of [-102, -68, -34, 0, 34, 68, 102]) {
      if (z === 86 && x < 0) continue;            // arena (-58,108) + guilda (-30,104)
      if (z === 52 && x === -34) continue;        // circulo do REI GOBLIN (-40,48)
      lotes.push({ x, z });
    }
  return lotes;                                    // 38 lotes, espacamento 34x34
})();
function casaPublica(charId, reg) {
  const c = reg && reg.casa;
  if (!c || !c.owned || !LOTES_CASA[c.lote]) return null;
  const L = LOTES_CASA[c.lote];
  return { ownerId: charId, ownerName: reg.name || '', lot: c.lote, x: L.x, z: L.z,
    level: clamp(Math.floor(+c.level) || 0, 0, 5),
    decor: Array.isArray(c.decor) ? c.decor.slice(0, 24) : [],
    furniture: (c.furniture && typeof c.furniture === 'object') ? c.furniture : {},
    roof: (typeof c.roof === 'number' && isFinite(c.roof)) ? clamp(Math.round(c.roof), 0, 16777215) : null,
    wall: (typeof c.wall === 'number' && isFinite(c.wall)) ? clamp(Math.round(c.wall), 0, 16777215) : null,
    sign: typeof c.sign === 'string' ? c.sign.slice(0, 28) : '' };
}
function listaCasas() {
  const out = [];
  for (const [id, reg] of Object.entries(salvos)) {
    const c = casaPublica(id, reg);
    if (c) out.push(c);
    if (out.length >= 64) break;
  }
  return out;
}
function loteLivre(excetoId) {
  const usados = new Set();
  for (const [id, reg] of Object.entries(salvos))
    if (id !== excetoId && reg && reg.casa && reg.casa.owned) usados.add(reg.casa.lote);
  for (let i = 0; i < LOTES_CASA.length; i++) if (!usados.has(i)) return i;
  return -1;
}
/* sincroniza casa declarada pelo cliente (hello/input/house_sync).
   Lote e do SERVIDOR: 1o dono com casa pega o lote 0, proximos os
   seguintes; lote nunca muda depois de dado (persistido). */
function casaSincronizar(eu, h) {
  if (!h || typeof h !== 'object') return false;
  const reg = salvos[eu.id] || (salvos[eu.id] = { name: eu.name });
  const antes = JSON.stringify(reg.casa || null);
  if (h.owned) {
    let lote = (reg.casa && reg.casa.owned && LOTES_CASA[reg.casa.lote]) ? reg.casa.lote : loteLivre(eu.id);
    if (lote < 0) { enviar(eu.socket, 'houses', { list: listaCasas(), mine: null,
      message: 'Bairro cheio por enquanto: todos os lotes têm dono.' }); return false; }
    const decor = [];
    const fonteDecor = Array.isArray(h.decor) ? h.decor
      : (h.decor && typeof h.decor === 'object') ? Object.keys(h.decor).filter(k => h.decor[k]) : [];
    for (const k of fonteDecor.slice(0, 24))
      if (typeof k === 'string' && /^[a-z0-9_]{1,24}$/i.test(k)) decor.push(k);
    const furniture = {};
    if (h.furniture && typeof h.furniture === 'object')
      for (const k of Object.keys(h.furniture).slice(0, 24))
        if (/^[a-z0-9_]{1,24}$/i.test(k)) furniture[k] = !!h.furniture[k];
    reg.casa = { owned: true, lote, level: clamp(Math.floor(+h.level) || 0, 0, 5), decor, furniture,
      roof: (typeof h.roof === 'number' && isFinite(h.roof)) ? clamp(Math.round(h.roof), 0, 16777215) : (reg.casa && reg.casa.roof) ?? null,
      wall: (typeof h.wall === 'number' && isFinite(h.wall)) ? clamp(Math.round(h.wall), 0, 16777215) : (reg.casa && reg.casa.wall) ?? null,
      sign: typeof h.sign === 'string' ? h.sign.replace(/[<>&"'`]/g, '').slice(0, 28) : ((reg.casa && reg.casa.sign) || '') };
  } else if (h.owned === false && reg.casa && reg.casa.owned && h.release === true) {
    delete reg.casa;   // so libera lote com pedido explicito (save velho nao apaga casa)
  }
  eu.casa = casaPublica(eu.id, reg);
  if (JSON.stringify(reg.casa || null) !== antes) {
    salvar();
    broadcast('houses', { list: listaCasas() });
    enviar(eu.socket, 'houses', { list: listaCasas(), mine: eu.casa });
    return true;
  }
  return false;
}
/* pet declarado (hello ch.pet / input d.pet; aliases petForm etc.).
   Sem declaracao: Fagulha padrao forma 0 ao lado do dono (cliente
   antigo passa a ter pet visivel p/ os outros). */
function petSincronizar(eu, pet, ch) {
  const p = (pet && typeof pet === 'object') ? pet : null;
  const base = eu.pet || { form: 0, level: 1, color: null, kind: 'fagulha', x: null, z: null, y: 1.6, angle: 0 };
  if (p) {
    if (p.form != null && isFinite(+p.form)) base.form = clamp(Math.floor(+p.form), 0, 4);
    if (p.level != null && isFinite(+p.level)) base.level = clamp(Math.floor(+p.level), 1, 50);
    if (p.color === null || (typeof p.color === 'number' && isFinite(p.color)))
      base.color = p.color === null ? null : clamp(Math.round(p.color), 0, 16777215);
    if (typeof p.kind === 'string' && /^[a-z0-9_-]{1,24}$/i.test(p.kind)) base.kind = p.kind;
    if (typeof p.name === 'string') base.name = p.name.replace(/[<>&"'`]/g, '').slice(0, 20);
    if (Number.isFinite(+p.x) && p.x !== null && Number.isFinite(+p.z) && p.z !== null) {
      const dx = +p.x - eu.x, dz = +p.z - eu.z, d = Math.hypot(dx, dz);
      if (d <= 32) { base.x = +p.x; base.z = +p.z; }
      else { base.x = eu.x + dx / d * 32; base.z = eu.z + dz / d * 32; }
    }
    if (p.y != null && isFinite(+p.y)) base.y = clamp(+p.y, 0, 12);
    if (p.angle != null && isFinite(+p.angle)) base.angle = +p.angle;
  } else if (ch && typeof ch === 'object') {
    if (ch.petForm != null && isFinite(+ch.petForm)) base.form = clamp(Math.floor(+ch.petForm), 0, 4);
    if (ch.petLevel != null && isFinite(+ch.petLevel)) base.level = clamp(Math.floor(+ch.petLevel), 1, 50);
    if (typeof ch.petColor === 'number' && isFinite(ch.petColor)) base.color = clamp(Math.round(ch.petColor), 0, 16777215);
    if (typeof ch.petKind === 'string' && /^[a-z0-9_-]{1,24}$/i.test(ch.petKind)) base.kind = ch.petKind;
  }
  eu.pet = base;
}
function petPublico(j) {
  const p = j.pet || { form: 0, level: 1, color: null, kind: 'fagulha', x: null, z: null, y: 1.6, angle: 0 };
  const temPos = Number.isFinite(p.x) && Number.isFinite(p.z) && Math.hypot(p.x - j.x, p.z - j.z) <= 40;
  const px = temPos ? p.x : j.x - Math.sin(j.angle || 0) * 2.2 + 1.4;
  const pz = temPos ? p.z : j.z - Math.cos(j.angle || 0) * 2.2;
  return { form: p.form | 0, level: p.level | 0, color: (p.color == null ? null : p.color),
    kind: p.kind || 'fagulha', name: p.name || '',
    x: +px.toFixed(2), z: +pz.toFixed(2), y: +(p.y == null ? 1.6 : p.y).toFixed(2),
    angle: +(p.angle || 0).toFixed(3) };
}
/* montaria declarada (input d.mounted/mount/mountArmor/y; hello ch.*):
   cliente desenha o amigo sentado na especie certa, na altura do voo.
   Validado/clampado; cliente antigo = a pe, y 0 (nunca invisivel). */
function montariaSincronizar(eu, d) {
  if (!d || typeof d !== 'object') return;
  if (d.mounted != null) eu.mounted = !!d.mounted;
  if (typeof d.mount === 'string' && /^[a-z0-9_-]{0,24}$/i.test(d.mount)) eu.mount = d.mount;
  else if (d.mount === '') eu.mount = '';
  if (d.mountArmor != null && isFinite(+d.mountArmor)) eu.mountArmor = clamp(Math.round(+d.mountArmor), 0, 4);
  if (d.y != null && isFinite(+d.y)) eu.y = clamp(+d.y, 0, 12);
  if (!eu.mounted) eu.mount = '';
}
/* ECONOMIA DE BANDA (2026-12-27, aprovado Eduardo): snapshot frequente
   10x/s so com campos dinamicos (posicao/velocidade/hp/flags/montaria/pet-pos).
   Campos fixos (nome/classe/guilda/titulo/skin/capa/casa/pet-forma e, nos
   mobs, tipo/nome/nivel/regiao/maxHp) vao so quando o destinatario ainda
   nao conhece a entidade, quando mudam, ou a cada 10s (seguranca).
   Cliente mescla com o cache (roster) — visual identico, bytes bem menores. */
function snapshot(para) {
  const agora = Date.now();
  const full = !para || !para.rosterOk || !para._rosterAt || (agora - para._rosterAt >= ROSTER_FULL_MS); /* cliente antigo sem roster: sempre completo (so 10/s) */
  if (para && full) para._rosterAt = agora;
  if (para && !para._rosterP) { para._rosterP = new Map(); para._rosterE = new Map(); }
  const players = [];
  for (const j of clientes.values()) {
    if (!j.id) continue;
    const pet = petPublico(j);
    const fixo = {
      name: j.name, cls: j.cls, guild: j.guild || '', title: j.title || '',
      guildLevel: j.guild ? guildaExtra(j.guild).level : 0,
      guildEmblem: j.guild ? guildaExtra(j.guild).emblema : null,
      setInfo: j.setInfo || null,
      level: j.level, maxHp: j.maxHp,
      skin: j.skin || 'padrao', cape: (j.cape == null ? null : j.cape), armorCol: (j.armorCol == null ? null : j.armorCol),
      petFixo: { form: pet.form, level: pet.level, color: pet.color, kind: pet.kind, name: pet.name },
      house: j.casa ? { lot: j.casa.lot, x: j.casa.x, z: j.casa.z, level: j.casa.level } : null
    };
    const sig = JSON.stringify(fixo);
    const mandaFixo = full || !para || para._rosterP.get(j.id) !== sig;
    if (para && mandaFixo) para._rosterP.set(j.id, sig);
    const dyn = {
      id: j.id,
      x: +j.x.toFixed(2), z: +j.z.toFixed(2), vx: +(j.vx||0).toFixed(2), vz: +(j.vz||0).toFixed(2), angle: +j.angle.toFixed(3),
      hp: j.hp, status: j.status || 'online',
      attack: !!j.flags.attack, block: !!j.flags.block, skill: !!j.flags.skill, eq: (typeof j.eq === 'number' ? j.eq : -1),
      ult: !!j.flags.ult, dash: !!j.flags.dash, jump: !!j.flags.jump, emote: !!j.flags.emote,
      mounted: !!j.mounted, mount: j.mounted ? (j.mount || 'padrao') : '',
      mountArmor: clamp(Math.round(j.mountArmor) || 0, 0, 4),
      y: +(clamp(+j.y || 0, 0, 12)).toFixed(2),
      pet: { x: pet.x, z: pet.z, y: pet.y, angle: pet.angle }
    };
    players.push(mandaFixo ? Object.assign(dyn, fixo, { pet: Object.assign({}, fixo.petFixo, dyn.pet) }) : dyn);
    if (mandaFixo) delete players[players.length - 1].petFixo;
  }
  const enemies = listaInimigos(para).map((e) => {
    const fixo = { type: e.type, maxHp: e.maxHp, level: e.level, region: e.region,
      elite: e.elite, boss: e.boss, mini: e.mini, name: e.name };
    const sig = JSON.stringify(fixo);
    const mandaFixo = full || !para || para._rosterE.get(e.id) !== sig;
    if (para && mandaFixo) para._rosterE.set(e.id, sig);
    const dyn = { id: e.id, x: e.x, z: e.z, vx: e.vx, vz: e.vz, angle: e.angle, hp: e.hp, aggro: e.aggro };
    return mandaFixo ? Object.assign(dyn, fixo) : dyn;
  });
  const out = { players, enemies };
  const evSig = proximoEventoEm + '|' + (eventoAtual ? eventoAtual.nome : '');
  if (full || !para || para._evSig !== evSig) {
    out.nextEventAt = proximoEventoEm;
    out.eventName = eventoAtual ? eventoAtual.nome : null;
    if (para) para._evSig = evSig;
  }
  return out;
}
function estadoGrupo(partyId) {
  const membros = [...(grupos.get(partyId) || [])].map(j => ({ id: j.id, name: j.name, level: j.level, cls: j.cls, hp: j.hp, maxHp: j.maxHp }));
  return { id: partyId, members: membros };
}
function avisarGrupo(partyId) {
  const st = estadoGrupo(partyId);
  for (const j of grupos.get(partyId) || []) enviar(j.socket, 'party_state', st);
}
function sairDoGrupo(j) {
  if (!j.partyId) return;
  if (typeof vozDesligar === 'function') vozDesligar(j);
  const g = grupos.get(j.partyId);
  const pid = j.partyId; j.partyId = null;
  if (g) { g.delete(j); if (g.size) avisarGrupo(pid);
    else if (typeof linksGrupo === 'undefined' ||
      ![...linksGrupo.values()].some(r => r.partyId === pid && r.ate > Date.now())) grupos.delete(pid); }
  enviar(j.socket, 'party_state', { id: null, members: [] });
}
function membrosGuilda(nome) { return estadoGuilda(nome).members; }
function avisarGuilda(nome) {
  if (!nome) return;
  const st = estadoGuilda(nome);
  for (const j of clientes.values()) if (j.id && j.guild === nome) enviar(j.socket, 'guild_state', st);
}


/* =====================================================================
   12 MELHORIAS (2026-12-21): mundo compartilhado de verdade.
   O servidor simula monstros/chefões com as MESMAS regras justas do
   solo: teto por área, nascimento espaçado longe do jogador, aggro
   curto, leash (desiste e volta pra casa) e limite de perseguidores.
   ===================================================================== */
const SAFE = { x: 0, z: 152, r: 36 };
const ZONAS_SRV = [
  { cx: 0, cz: 148, lvlMin: 1, lvlMax: 120, bossLevel: 120, bossHome: [80, 216], bossType: 'orc', bossName: 'GROTH, O SAQUEADOR',
    enemies: ['slime','goblin','boar','frog','shroom','bandit','bat','spider','rat','zombie','wildfox','harpy','treant','thornboar','valeArcher','scarecrow','bee','snail','turtle','beetle','jelly','mimic','cactus','moth','druid','ninja','centaur'] },
  { cx: -156, cz: 0, lvlMin: 100, lvlMax: 320, bossLevel: 320, bossHome: [-76, -72], bossType: 'wolf', bossName: 'PRESA BRANCA, A RAINHA',
    enemies: ['wolf','frostwolf','skeleton','iceimp','yeti','icegolem','frostmage','bear','frostbat','viking','frostwraith','snowspider','penguin','mammoth','owl','snowman','gargoyle','wyvern','valkyrie','shaman','troll'] },
  { cx: 156, cz: 0, lvlMin: 280, lvlMax: 600, bossLevel: 600, bossHome: [236, -72], bossType: 'golem', bossName: 'FORJA VIVA, O COLOSSO',
    enemies: ['imp','orc','scorpion','magmaslime','lavabat','golem','hellhound','firemage','minotaur','bombimp','obsidiangolem','ashmage','salamander','crab','phoenix','hydra','worm','cyclops','berserker','chimera','gladiator'] },
  { cx: 0, cz: -156, lvlMin: 550, lvlMax: 1000, bossLevel: 1000, bossHome: [0, -236], bossType: 'boss', bossName: 'GUARDIÃO DO CRISTAL',
    enemies: ['cultist','darkknight','wraith','voidspider','voidimp','crystalgolem','vampire','lich','shadowwolf','crystalspider','deathknight','voiddrake','voidpriest','voideye','lantern','serpent','squid','medusa','necromancer','sphinx','manticore','basilisk'] },
  /* 4 regioes nos cantos, ENCOSTADAS nas originais (centros +-224; mapa 760x760) */
  { cx: -224, cz: 224, lvlMin: 150, lvlMax: 420, bossLevel: 420, bossHome: [-144, 156], bossType: 'treantUmbral', bossName: 'ANCIÃO UMBRAL, A RAIZ VIVA',
    enemies: ['sombraLobo','cogumeloUmbral','corujaUmbral','bruxaUmbral','aranhaUmbral','cervoUmbral','vagalume','treant','spider','shroom','ninja'] },
  { cx: 224, cz: 224, lvlMin: 380, lvlMax: 680, bossLevel: 680, bossHome: [144, 156], bossType: 'escorpiaoReal', bossName: 'REI ESCORPIÃO, O OURO VIVO',
    enemies: ['chacal','escorpiaoDourado','mumia','serpenteAreia','abutre','golemAreia','sacerdoteSol','besouroSol','cactus','sphinx'] },
  { cx: -224, cz: -224, lvlMin: 620, lvlMax: 900, bossLevel: 900, bossHome: [-144, -156], bossType: 'leviataGelo', bossName: 'LEVIATÃ GLACIAL, O ABISMO',
    enemies: ['loboAbissal','espectroGelo','golemAbismo','serpenteGelo','bruxoAbismo','aranhaAbismo','yetiAbissal','corujaAbismo','frostwraith','wyvern'] },
  { cx: 224, cz: -224, lvlMin: 820, lvlMax: 1000, bossLevel: 1000, bossHome: [144, -156], bossType: 'serafimCaido', bossName: 'SERAFIM CAÍDO, A ASA PARTIDA',
    enemies: ['anjoCaido','drakeCeu','olhoCeleste','golemNuvem','serpenteCeu','sacerdoteCeu','aranhaCeu','fenixCeu','valkyrie','lantern'] }
];
const TIPOS_SRV = {
  slime:[34,2.6,8,12],goblin:[48,3.6,11,16],boar:[72,3.9,13,20],frog:[42,3.1,10,15],shroom:[58,2.7,12,19],
  bandit:[66,4,14,24],bat:[40,4.6,11,18],spider:[52,5.4,12,20],rat:[30,4.8,7,10],zombie:[95,2.2,15,26],
  wildfox:[44,6,11,20],harpy:[52,5.2,13,24],treant:[260,2,20,55],thornboar:[110,3.7,15,34],valeArcher:[58,4.3,14,30,1],
  wolf:[55,5.2,13,22],frostwolf:[74,5.6,16,30],skeleton:[62,3.4,14,24,1],iceimp:[58,4.2,15,26],yeti:[210,3,22,52],
  icegolem:[240,2.3,24,58],frostmage:[70,3.4,18,40,1],bear:[220,3.6,24,58],frostbat:[60,5.4,16,34],
  viking:[150,3.8,22,50],frostwraith:[130,4.5,22,64],snowspider:[105,5.9,20,56],
  imp:[66,4.4,17,28],orc:[130,2.9,21,42],scorpion:[96,4.8,19,38],magmaslime:[88,2.9,18,36],lavabat:[70,5,17,34],
  golem:[190,2.4,25,60],hellhound:[95,6.2,21,52],firemage:[85,3.5,22,56,1],minotaur:[320,3.4,30,85],
  bombimp:[55,5,16,44],obsidiangolem:[340,2.2,30,92],ashmage:[95,3.6,21,66,1],
  cultist:[86,3.5,20,48,1],darkknight:[230,3.3,27,78],wraith:[120,4.3,24,70],voidspider:[110,5.8,22,62],
  voidimp:[96,4.7,22,58],crystalgolem:[300,2.5,30,95],vampire:[150,4.6,26,80,1],lich:[170,3.2,30,95,1],
  shadowwolf:[140,6.4,26,78],crystalspider:[150,5.9,25,82],deathknight:[380,3.5,34,120],
  voiddrake:[420,4.4,32,140,1],voidpriest:[165,3.6,27,105,1],boss:[950,2.9,30,420],
  scarecrow:[88,2.8,14,30],bee:[38,5.8,12,22],snail:[175,1.9,16,38],
  penguin:[92,3.9,17,42],mammoth:[345,2.6,26,80],owl:[76,5.4,19,48,1],
  salamander:[132,4.6,22,64,1],crab:[265,2.8,27,86],phoenix:[122,5.6,25,84,1],
  voideye:[182,3.9,29,104,1],lantern:[152,3.4,27,98,1],serpent:[305,4.8,32,128],
  turtle:[230,2.1,15,44],beetle:[96,4.4,16,36],jelly:[64,3,14,34],mimic:[150,3.8,20,58],
  cactus:[120,2.6,16,40,1],moth:[58,5,15,38,1],druid:[92,3.6,17,52,1],ninja:[84,6.6,19,56],
  centaur:[210,5.6,21,66],snowman:[170,2.9,20,62],gargoyle:[190,4.6,23,74],wyvern:[260,5.2,26,92,1],
  valkyrie:[165,5.4,25,88],shaman:[120,3.5,23,80,1],troll:[380,2.8,29,105],hydra:[340,3.6,28,112,1],
  worm:[240,3.9,26,96],cyclops:[330,3.1,30,108],berserker:[180,5,28,98],chimera:[300,4.9,29,118],
  gladiator:[220,4.2,27,100],squid:[210,4.4,29,116,1],medusa:[200,4,30,124,1],
  necromancer:[185,3.5,30,132,1],sphinx:[360,4.3,32,142],manticore:[320,5.3,33,148,1],basilisk:[390,4.1,34,155],
  sombraLobo:[150,6.2,25,82],cogumeloUmbral:[140,2.8,22,78],corujaUmbral:[110,5.6,24,84,1],bruxaUmbral:[150,3.6,27,98,1],
  aranhaUmbral:[145,5.9,24,86],cervoUmbral:[240,5.8,27,96],vagalume:[90,4.6,20,72],treantUmbral:[430,2.1,32,165],
  chacal:[165,6.4,28,96],escorpiaoDourado:[210,5,30,112],mumia:[300,2.7,30,118],serpenteAreia:[260,5.2,32,126],
  abutre:[140,5.8,27,102],golemAreia:[380,2.4,34,140],sacerdoteSol:[175,3.6,31,128,1],besouroSol:[190,4.8,29,110],
  escorpiaoReal:[480,4.6,38,200],
  loboAbissal:[230,6.4,34,138],espectroGelo:[200,4.8,34,146],golemAbismo:[460,2.3,38,172],serpenteGelo:[330,5,37,160],
  bruxoAbismo:[220,3.6,38,168,1],aranhaAbismo:[215,6,33,142],yetiAbissal:[420,3.1,39,176],corujaAbismo:[170,5.8,33,140,1],
  leviataGelo:[560,4.8,42,240,1],
  anjoCaido:[320,5.6,40,190],drakeCeu:[480,5,42,220,1],olhoCeleste:[280,4.2,40,196,1],golemNuvem:[540,2.4,44,230],
  serpenteCeu:[400,5.2,43,216],sacerdoteCeu:[260,3.7,42,210,1],aranhaCeu:[270,6.1,39,188],fenixCeu:[240,6,41,204,1],
  serafimCaido:[620,4.6,48,300],
  royalslime:[120,2.4,14,40],bombgolem:[300,2.3,27,88],crystalbat:[135,5.3,25,84,1]
};
const SPAWN_SRV = { capPerto: 7, capTotal: 36, intervalo: 1.1, aggro: 11.5, leashDist: 21, leashCasa: 40, perseguidores: 5, persegueMax: 14 }; /* 2026-12-23: menos mob, espacado, longe da safezone */
const inimigos = new Map();       // id -> monstro simulado
let inimigoSeq = 0, spawnAcum = 0;
const chefaoRespawn = [0, 0, 0, 0, 0, 0, 0, 0];
/* MINI-CHEFOES (2026-12-22, mesmas coords/niveis do cliente): 1 por regiao,
   arena/circulo proprio. Online quem manda e o servidor: eles nascem aqui,
   confinados ao circulo, e resetam se o jogador sair. */
const MINI_CHEFOES_SRV = [
  { region: 0, type: 'goblin', name: 'REI GOBLIN, O SAQUEADOR-MOR', level: 70, x: -40, z: 48 },
  { region: 1, type: 'mammoth', name: 'MAMUTE ANCESTRAL', level: 210, x: -192, z: 104 },
  { region: 2, type: 'hydra', name: 'HIDRA DA CALDEIRA', level: 440, x: 128, z: -52 },
  { region: 3, type: 'lich', name: 'LICH DO VÉU', level: 760, x: 84, z: -136 },
  { region: 4, type: 'bruxaUmbral', name: 'BRUXA MÃE UMBRAL', level: 300, x: -160, z: 236 },
  { region: 5, type: 'sphinx', name: 'ESFINGE DAS DUNAS', level: 540, x: 164, z: 240 },
  { region: 6, type: 'yeti', name: 'YETI REI DO ABISMO', level: 780, x: -196, z: -276 },
  { region: 7, type: 'wyvern', name: 'DRAKE DO CÉU PARTIDO', level: 920, x: 196, z: -276 }
];
const miniRespawn = [0, 0, 0, 0, 0, 0, 0, 0];
/* CONFINAMENTO (igual ao cliente): chefao raio 16, mini-chefao 13.5.
   So agride quem esta dentro do circulo; saiu/foi pra zona segura, ele
   desiste, volta pra casa e a vida reseta. Nunca entra na zona segura. */
const ARENA_CHEFAO_R = 16, ARENA_MINI_R = 13.5;
function arenaRaio(e) { return e.mini ? ARENA_MINI_R : ARENA_CHEFAO_R; }
function confinado(e) { return !!(e.boss || e.mini) && !e.inst && !e.evento && !e.raidId; }
const codigosGrupo = new Map();   // codigo -> {partyId, donoId, ate}
let eventoAtual = null;
function proximoSlotEvento(t) { const slot = 20 * 60 * 1000; return Math.ceil((t + 1) / slot) * slot; }
let proximoEventoEm = proximoSlotEvento(Date.now());

function migrarPosAntiga(x, z) {
  // mapa antigo: regioes dos cantos em +-440; agora +-224 (andaram 216 p/ o centro)
  if (Math.abs(x) <= WORLD && Math.abs(z) <= WORLD) return [x, z];
  const OLD8 = [[0,148],[-156,0],[156,0],[0,-156],[-440,440],[440,440],[-440,-440],[440,-440]];
  let bi = 0, bd = 1e18;
  OLD8.forEach((c, i) => { const d = (x - c[0]) ** 2 + (z - c[1]) ** 2; if (d < bd) { bd = d; bi = i; } });
  if (bi >= 4) return [x - Math.sign(x) * 216, z - Math.sign(z) * 216];
  return [x, z];
}
function regiaoSrv(x, z) {
  let best = 0, bd = 1e18;
  ZONAS_SRV.forEach((zn, i) => { const d = (x - zn.cx) ** 2 + (z - zn.cz) ** 2; if (d < bd) { bd = d; best = i; } });
  return best;
}
function criarInimigo(type, x, z, opts) {
  opts = opts || {};
  const t = TIPOS_SRV[type] || TIPOS_SRV.slime;
  const region = opts.region !== undefined ? opts.region : regiaoSrv(x, z);
  const zn = ZONAS_SRV[region];
  const level = clamp(Math.floor(opts.level) || zn.lvlMin, 1, 1000);
  let escala = Math.pow(1.052, Math.min(level, 45) - 1) * Math.pow(1.034, Math.max(0, Math.min(level, 100) - 45));
  if (level > 100) escala *= Math.pow(1 + (level - 100) / 100, 1.68);
  const hpMul = opts.boss ? (type === 'boss' ? 1.6 : 9) : (opts.mini ? 4.2 : (opts.elite ? 3.4 : 1)); /* guardiao final online: grupo, mas sem esponja */
  const e = {
    id: 'srv-' + (++inimigoSeq), type, x, z, homeX: x, homeZ: z, angle: Math.random() * 6.28,
    level, region, elite: !!opts.elite, boss: !!opts.boss, mini: !!opts.mini, bossZone: opts.bossZone !== undefined ? opts.bossZone : -1,
    name: opts.name || type, ranged: !!t[4],
    hp: Math.round(t[0] * escala * hpMul * 1.18), maxHp: Math.round(t[0] * escala * hpMul * 1.18),
    speed: t[1] * (1.12 + Math.random() * 0.22), /* mob nao anda em camera lenta */ dmg: t[2] * (level <= 100 ? (1 + (level - 1) * 0.10) : (10.9 * Math.pow(1 + (level - 100) / 100, 0.95))) * 1.12 * (opts.boss ? 1.25 : opts.elite ? 1.22 : 1),
    xp: Math.round(t[3] * (1 + (level - 1) * 0.55) * (level > 100 ? Math.pow(1 + (level - 100) / 100, 0.36) : 1) * (opts.boss || opts.mini ? 3.2 : opts.elite ? 2.2 : 1)),
    aggro: false, alvoId: null, chaseT: 0, atkCd: 0.6, wanderA: Math.random() * 6.28, wanderT: 2, evento: !!opts.evento
  };
  inimigos.set(e.id, e);
  return e;
}
const RAIO_INTERESSE = 82; // so mobs perto de quem recebe: payload leve e os mesmos mobs pros dois juntos
function listaInimigos(para) {
  const cand = [];
  for (const e of inimigos.values()) {
    if (e.inst && (!para || para.partyId !== e.inst)) continue; // masmorra em grupo: so o grupo ve
    const d = para ? Math.hypot(e.x - para.x, e.z - para.z) : 0;
    if (para && !e.inst && !(e.boss || e.mini) && d > RAIO_INTERESSE) continue; // chefao/mini sempre (marcador no mapa)
    cand.push([d, e]);
  }
  cand.sort((a, b) => a[0] - b[0]); // mais perto primeiro: corte nunca some com o mob da frente
  /* chefao/mini NUNCA sao cortados do snapshot (marcador no mapa e
     arena sempre povoada): entram todos, comuns preenchem ate 48 */
  const chefes = cand.filter(([, e]) => e.boss || e.mini);
  const instancia = cand.filter(([, e]) => e.inst && !(e.boss || e.mini)); /* onda da masmorra nunca cortada */
  const comuns = cand.filter(([, e]) => !e.inst && !(e.boss || e.mini));
  return chefes.concat(instancia, comuns.slice(0, Math.max(0, 40 - chefes.length - instancia.length))).map(([, e]) => ({ id: e.id, type: e.type,
    x: +e.x.toFixed(2), z: +e.z.toFixed(2), vx: +(e.vx||0).toFixed(2), vz: +(e.vz||0).toFixed(2),
    angle: +e.angle.toFixed(2), hp: Math.ceil(e.hp), maxHp: e.maxHp, level: e.level, region: e.region,
    elite: e.elite ? 1 : 0, boss: e.boss ? 1 : 0, mini: e.mini ? 1 : 0, name: e.name, aggro: e.aggro ? 1 : 0 }));
}
/* efeito de habilidade/ataque pros outros verem: quem, classe, tipo do
   golpe, onde e pra onde. So quem esta perto recebe (raio 95). */
function broadcastFx(eu, hitKind, alvo) {
  const d = { kind: 'fx', fromId: eu.id, from: eu.name, cls: eu.cls, hitKind,
    x: +eu.x.toFixed(2), z: +eu.z.toFixed(2), angle: +eu.angle.toFixed(3) };
  if (alvo) { d.targetId = alvo.id; d.tx = +alvo.x.toFixed(2); d.tz = +alvo.z.toFixed(2); }
  for (const [s2, j] of clientes)
    if (j.id && j !== eu && Math.hypot(j.x - eu.x, j.z - eu.z) <= RAIO_INTERESSE) enviar(s2, 'event', d);
}
function jogadoresOnline() { return [...clientes.values()].filter(j => j.id); }
function diretorSpawn(dt) {
  spawnAcum += dt;
  if (spawnAcum < SPAWN_SRV.intervalo) return;
  spawnAcum = 0;
  const js = jogadoresOnline();
  /* teto conta so mob comum: os 16 chefoes/minis sempre presentes
     nao roubam vaga de spawn */
  const comunsTotal = () => { let n = 0; for (const e of inimigos.values()) if (!e.boss && !e.mini) n++; return n; };
  if (!js.length || comunsTotal() >= SPAWN_SRV.capTotal) return;
  for (const j of js) {
    if (comunsTotal() >= SPAWN_SRV.capTotal) break;
    if (Math.hypot(j.x - SAFE.x, j.z - SAFE.z) < SAFE.r + 20) continue;  // perto da safezone: nao nasce enxame na porta da vila
    if (j.instancia) continue;                                            // em raid/masmorra/torre: mundo aberto nao spawna em cima
    let perto = 0;
    for (const e of inimigos.values()) if (!e.boss && Math.hypot(e.x - j.x, e.z - j.z) < 35) perto++;
    if (perto >= SPAWN_SRV.capPerto) continue;
    for (let tent = 0; tent < 24; tent++) {
      const a = Math.random() * Math.PI * 2, r = 19 + Math.random() * 9;  // nasce a vista, sem aggro instantaneo
      const x = clamp(j.x + Math.cos(a) * r, -376, 376), z = clamp(j.z + Math.sin(a) * r, -376, 376);
      if (Math.hypot(x - SAFE.x, z - SAFE.z) < SAFE.r + 16) continue;    // longe da safezone
      let colado = false;                                                 // nada de mob um em cima do outro
      for (const e of inimigos.values()) if (!e.inst && Math.hypot(e.x - x, e.z - z) < 7.5) { colado = true; break; }
      if (colado) continue;
      let pertoJogador = false;
      for (const o of js) if (Math.hypot(o.x - x, o.z - z) < 15) { pertoJogador = true; break; }
      if (pertoJogador) continue;
      if (typeof dentroEstruturaSrv === 'function' && dentroEstruturaSrv(x, z)) continue; // arena/treino/torre/POI: sem mob dentro
      let pertoInstancia = false; /* mob aberto nao nasce na porta da dungeon/raid/torre ativa */
      for (const o of js) if (o.instancia && Math.hypot(o.instancia.x - x, o.instancia.z - z) < 30) { pertoInstancia = true; break; }
      if (pertoInstancia) continue;
      const region = regiaoSrv(x, z), zn = ZONAS_SRV[region];
      const dHome = Math.hypot(x - zn.cx, z - zn.cz);
      let dSecond = 1e12;
      ZONAS_SRV.forEach((zo, oi) => { if (oi !== region) dSecond = Math.min(dSecond, Math.hypot(x - zo.cx, z - zo.cz)); });
      if (dHome > 106 && dSecond < dHome + 42) continue; /* fronteira entre biomas: sem spawn */
      if (dHome <= 106 && dSecond < dHome + 26) continue;
      const type = zn.enemies[Math.floor(Math.random() * zn.enemies.length)];
      const level = clamp(Math.min(zn.lvlMax, Math.max(zn.lvlMin, j.level + Math.floor(Math.random() * 5) - 2)), 1, 1000);
      criarInimigo(type, x, z, { region, level, elite: Math.random() < 0.055 });
      break;                                                                // um por jogador por ciclo: sem enxame
    }
  }
}
function garantirMiniChefoes() {
  /* CHEFOES SEMPRE (2026-12-22): mini-chefao MORA no circulo dele,
     visivel pra qualquer nivel (igual ao solo). Antes so nascia com
     jogador a ate 25 niveis dele online -> "os bosses nao aparecem".
     Ele ignora quem esta muito abaixo do nivel (aggro) e e intocavel
     de fora do circulo, entao nao assusta nem mata nivel baixo. */
  if (!jogadoresOnline().length) return;
  MINI_CHEFOES_SRV.forEach((def, i) => {
    let existe = false;
    for (const e of inimigos.values()) if (e.mini && e.region === def.region) existe = true;
    if (!existe && Date.now() >= miniRespawn[i]) {
      criarInimigo(def.type, def.x, def.z,
        { region: def.region, level: def.level, mini: true, bossZone: def.region, name: def.name });
    }
  });
}
function garantirChefoes() {
  /* CHEFOES SEMPRE (2026-12-22): chefao MORA na arena da regiao,
     visivel pra qualquer nivel (igual ao solo, bossNearLevel=true).
     Antes so nascia com jogador a ate 25 niveis dele online (GROTH
     Nv.120 exigia Nv.95) -> "os bosses nao aparecem". Ele ignora
     quem esta muito abaixo do nivel (aggro) e e intocavel de fora
     do circulo, entao ver o perigo nao mata nivel baixo. */
  if (!jogadoresOnline().length) return;
  ZONAS_SRV.forEach((zn, zi) => {
    let existe = false;
    for (const e of inimigos.values()) if (e.boss && e.bossZone === zi) existe = true;
    if (!existe && Date.now() >= chefaoRespawn[zi]) {
      criarInimigo(zn.bossType, zn.bossHome[0], zn.bossHome[1],
        { region: zi, level: zn.bossLevel, boss: true, bossZone: zi, name: zn.bossName });
    }
  });
}
function eventoAgendado() {
  const agora = Date.now();
  if (agora < proximoEventoEm) return;
  proximoEventoEm = proximoSlotEvento(agora);
  const js = jogadoresOnline();
  const nomes = ['INVASÃO DA VILA', 'CHEFÃO ERRANTE', 'CHUVA DE CRISTAIS'];
  const nome = nomes[Math.floor(agora / (20 * 60 * 1000)) % nomes.length];
  eventoAtual = { nome, ate: agora + 5 * 60 * 1000 };
  broadcast('event', { kind: 'world_event', name: nome, nextEventAt: proximoEventoEm });
  broadcast('chat', { from: 'Reinos', channel: 'geral', text: '★ EVENTO: ' + nome + ' começou! Juntem-se, heróis!' });
  if (js.length) {
    const nivelMedio = clamp(Math.round(js.reduce((a, j) => a + j.level, 0) / js.length), 1, 1000);
    const chefe = criarInimigo(nivelMedio >= 45 ? 'golem' : 'orc', 0, 104,
      { region: 0, level: clamp(nivelMedio + 3, 1, 1000), elite: true, evento: true, name: '★ ' + nome });
    chefe.hp = chefe.maxHp = Math.round(chefe.maxHp * (1 + js.length * 0.6));
    for (let i = 0; i < Math.min(4, 1 + js.length); i++) {
      const a = i / 4 * Math.PI * 2;
      criarInimigo('goblin', Math.sin(a) * 8, 104 + Math.cos(a) * 8, { region: 0, level: nivelMedio, evento: true });
    }
  }
}
function simularMundo(dt) {
  garantirChefoes();
  garantirMiniChefoes();
  eventoAgendado();
  if (eventoAtual && Date.now() > eventoAtual.ate) eventoAtual = null;
  const js = jogadoresOnline();
  if (!js.length) return;
  diretorSpawn(dt);
  separarMobs();
  const perseguidores = {};
  for (const e of inimigos.values()) if (e.aggro && e.alvoId) perseguidores[e.alvoId] = (perseguidores[e.alvoId] || 0) + 1;
  for (const e of [...inimigos.values()]) {
    // alvo: jogador vivo mais perto
    let alvo = null, dAlvo = 1e9;
    for (const j of js) {
      if (j.hp <= 0) continue;
      if (e.inst && j.partyId !== e.inst) continue; /* mob de instancia so ve o grupo dela */
      if (e.inst && e.instHome && Math.hypot(j.x - e.instHome.x, j.z - e.instHome.z) > 14) continue; /* fora da arena: nao persegue pra fora */
      const d = Math.hypot(j.x - e.x, j.z - e.z);
      if (d < dAlvo) { dAlvo = d; alvo = j; }
    }
    /* protegido: safezone, dentro de construcao (casa/guilda/arena/CT/
       torre/POI) ou em instancia de outro grupo — mob do mundo aberto
       nao agride nem acerta quem esta dentro (2026-12-23) */
    const alvoSeguro = alvo && (Math.hypot(alvo.x - SAFE.x, alvo.z - SAFE.z) < SAFE.r ||
      (!e.inst && typeof dentroEstruturaSrv === 'function' && dentroEstruturaSrv(alvo.x, alvo.z)) ||
      (alvo.instancia && e.inst !== alvo.partyId));
    if (e.aggroEm && Date.now() < e.aggroEm) { e.aggro = false; e.alvoId = null; } // graca ao entrar na instancia
    const dCasa = Math.hypot(e.x - e.homeX, e.z - e.homeZ);
    const conf = confinado(e);
    const alvoNaArena = alvo && Math.hypot(alvo.x - e.homeX, alvo.z - e.homeZ) <= arenaRaio(e);
    if (!e.aggro && alvo && !alvoSeguro && dAlvo < ((e.boss || e.mini) ? 24 : SPAWN_SRV.aggro) &&
        !(conf && !alvoNaArena) &&
        !((e.boss || e.mini) && alvo.level < e.level - 40)) { /* chefao ignora quem esta muito abaixo do nivel dele */
      if (e.boss || e.mini || (perseguidores[alvo.id] || 0) < SPAWN_SRV.perseguidores) {
        e.aggro = true; e.alvoId = alvo.id; e.chaseT = 0;
        perseguidores[alvo.id] = (perseguidores[alvo.id] || 0) + 1;
      }
    }
    if (e.aggro) {
      e.chaseT += dt;
      const desistir = !alvo || alvoSeguro || dAlvo > ((e.boss || e.mini) ? 40 : SPAWN_SRV.leashDist) ||
        (conf && (!alvoNaArena || dCasa > arenaRaio(e) + 2.5)) ||
        (!e.boss && !e.mini && dCasa > SPAWN_SRV.leashCasa) || (!e.boss && !e.mini && e.chaseT > SPAWN_SRV.persegueMax && dAlvo > 5) ||
        (e.inst && e.instHome && Math.hypot(e.x - e.instHome.x, e.z - e.instHome.z) > 12);
      if (desistir) { e.aggro = false; e.alvoId = null; e.chaseT = 0; if (e.boss || e.mini) e.hp = e.maxHp; }
    }
    e.atkCd -= dt;
    let vx = 0, vz = 0, andando = false;
    if (e.aggro && alvo) {
      const dx = alvo.x - e.x, dz = alvo.z - e.z, d = Math.max(0.01, dAlvo);
      e.angle = Math.atan2(dx, dz);
      const parar = e.ranged ? 8.5 : ((e.boss || e.mini) ? 2.6 : 1.8);
      if (d > parar) { const sp = e.speed * 1.18; vx = dx / d * sp; vz = dz / d * sp; andando = true; } /* persegue de verdade, sem delay */
      else if (e.ranged && d < 5) { vx = -dx / d * e.speed * 0.8; vz = -dz / d * e.speed * 0.8; andando = true; }
      const alcance = e.ranged ? 11 : ((e.boss || e.mini) ? 3.4 : 2.3);
      if (d < alcance && e.atkCd <= 0 && !alvoSeguro) {
        e.atkCd = e.ranged ? 2.1 : 1.15;
        enviar(alvo.socket, 'event', { kind: 'enemy_hit', dmg: Math.round(e.dmg), from: e.name, ranged: e.ranged ? 1 : 0, id: e.id, type: e.type, x: +e.x.toFixed(2), z: +e.z.toFixed(2) });
      }
    } else if (dCasa > 3) {
      const dx = e.homeX - e.x, dz = e.homeZ - e.z, d = Math.max(0.01, dCasa);
      vx = dx / d * e.speed * 0.55; vz = dz / d * e.speed * 0.55; e.angle = Math.atan2(dx, dz); andando = true;
      if (e.hp < e.maxHp) e.hp = Math.min(e.maxHp, e.hp + e.maxHp * ((e.boss || e.mini) ? 0.08 : 0.04) * dt);
    } else {
      e.wanderT -= dt;
      if (e.wanderT <= 0) { e.wanderT = 1.5 + Math.random() * 2; e.wanderA = Math.random() * 6.28; }
      vx = Math.sin(e.wanderA) * e.speed * 0.45; vz = Math.cos(e.wanderA) * e.speed * 0.45;
      e.angle = e.wanderA; andando = true;
    }
    e.vx = andando ? vx : 0; e.vz = andando ? vz : 0;
    if (andando) {
      e.x = clamp(e.x + vx * dt, -376, 376);
      e.z = clamp(e.z + vz * dt, -376, 376);
      if (conf) { /* parede invisivel do circulo: chefao/mini nunca sai da arena */
        const hd = Math.hypot(e.x - e.homeX, e.z - e.homeZ), rr = arenaRaio(e);
        if (hd > rr && hd > 0.01) {
          e.x = e.homeX + (e.x - e.homeX) / hd * rr;
          e.z = e.homeZ + (e.z - e.homeZ) / hd * rr;
        }
      }
      if (e.inst && e.instHome) { /* parede da instancia: onda nunca sai da dungeon/raid */
        const hd2 = Math.hypot(e.x - e.instHome.x, e.z - e.instHome.z), rr2 = e.instHome.r || 11.5;
        if (hd2 > rr2 && hd2 > 0.01) {
          e.x = e.instHome.x + (e.x - e.instHome.x) / hd2 * rr2;
          e.z = e.instHome.z + (e.z - e.instHome.z) / hd2 * rr2;
        }
      }
      const sd = Math.hypot(e.x - SAFE.x, e.z - SAFE.z);
      if (!e.inst && sd < SAFE.r + 1.1 && sd > 0.01) { /* zona segura: nenhum mob entra, chefao incluso */
        e.x = SAFE.x + (e.x - SAFE.x) / sd * (SAFE.r + 1.1);
        e.z = SAFE.z + (e.z - SAFE.z) / sd * (SAFE.r + 1.1);
        e.aggro = false; e.alvoId = null;
        if (e.boss || e.mini) e.hp = e.maxHp;
      }
    }
    /* mob comum do mundo aberto nao mora dentro de construcao nem
       colado na safezone: empurra p/ fora / some (2026-12-23) */
    if (!e.boss && !e.mini && !e.evento && !e.inst && typeof estruturaSrv === 'function') {
      const est = estruturaSrv(e.x, e.z);
      if (est) {
        const hd = Math.hypot(e.x - est.x, e.z - est.z) || 0.01;
        e.x = est.x + (e.x - est.x) / hd * (est.r + 1.2);
        e.z = est.z + (e.z - est.z) / hd * (est.r + 1.2);
        e.aggro = false; e.alvoId = null; e.homeX = e.x; e.homeZ = e.z;
      }
      if (Math.hypot(e.x - SAFE.x, e.z - SAFE.z) < SAFE.r + 5) { inimigos.delete(e.id); continue; }
    }
    // longe de todo mundo e sem dono: some p/ liberar o teto (chefao fica)
    if (!e.boss && !e.mini && !e.evento && !e.inst && dAlvo > 75) inimigos.delete(e.id);
  }
}
/* separacao: mob nao fica um dentro do outro (empurra suave) */
function separarMobs() {
  const lista = [...inimigos.values()].filter(e => !e.boss && !e.mini);
  for (let i = 0; i < lista.length; i++) for (let k = i + 1; k < lista.length; k++) {
    const a = lista[i], b = lista[k];
    if ((a.inst || null) !== (b.inst || null)) continue;
    const dx = b.x - a.x, dz = b.z - a.z, d = Math.hypot(dx, dz);
    if (d >= 2.3) continue;
    const push = (2.3 - Math.max(d, 0.01)) / 2, ux = d > 0.01 ? dx / d : 1, uz = d > 0.01 ? dz / d : 0;
    a.x -= ux * push; a.z -= uz * push; b.x += ux * push; b.z += uz * push;
  }
  for (const e of lista) if (e.inst && e.instHome) {
    const hd = Math.hypot(e.x - e.instHome.x, e.z - e.instHome.z), rr = e.instHome.r || 11.5;
    if (hd > rr && hd > 0.01) { e.x = e.instHome.x + (e.x - e.instHome.x) / hd * rr; e.z = e.instHome.z + (e.z - e.instHome.z) / hd * rr; }
  }
}
/* dano autoritativo: cliente manda o TIPO do golpe (intencao), o
   servidor rola o numero. dmg declarado e ignorado. Recarga por tipo
   com janela de area (o mesmo cast acerta varios alvos em 350ms). */
const CLASS_DMG_SRV = { guerreiro: 20, patrulheiro: 15, ronin: 17, mago: 22, necromante: 19, arcano: 17, druida: 16, marionetes: 17, paladino: 16, cronomante: 17, engenheiro: 16, pirata: 16, berserker: 23, xama: 20, duelista: 11.5 };
const CLASS_RATE_SRV = { guerreiro: .48, patrulheiro: .36, ronin: .33, mago: .58, necromante: .52, arcano: .44, druida: .46, marionetes: .44, paladino: .46, cronomante: .44, engenheiro: .46, pirata: .38, berserker: .55, xama: .5, duelista: .24 };
const GOLPE_SRV = {
  basic:    { multMax: 1.35, cd: 0 },     // cd = ritmo da classe
  finisher: { multMax: 2.7,  cd: 0 },
  skill:    { multMax: 3.7,  cd: 2200 },
  skill2:   { multMax: 3.7,  cd: 2200 },
  ult:      { multMax: 2.6,  cd: 6000 },
  charge:   { multMax: 4.1,  cd: 900 },
  pet:      { multMax: 1.6,  cd: 650 }
};
function danoServidor(eu, d) {
  const agora = Date.now();
  const kind = GOLPE_SRV[d.kind] ? d.kind : 'basic';
  const def = GOLPE_SRV[kind];
  const rate = CLASS_RATE_SRV[eu.cls] || .45;
  const cd = def.cd || (kind === 'finisher' ? rate * 1900 : rate * 720);
  eu.golpes = eu.golpes || {};
  const ultimo = eu.golpes[kind] || 0;
  const mesmaArea = agora - ultimo < 350 && (kind === 'skill' || kind === 'skill2' || kind === 'ult' || kind === 'charge' || kind === 'finisher');
  if (!mesmaArea && agora - ultimo < cd) return 0; // golpe rapido demais p/ o tipo: recusado
  if (!mesmaArea) eu.golpes[kind] = agora;
  // teto global de golpes (anti-flood), sem punir area legitima
  eu.janelaGolpes = (eu.janelaGolpes || []).filter(t => agora - t < 1000);
  if (eu.janelaGolpes.length >= 42) return 0;
  eu.janelaGolpes.push(agora);
  const nivel = eu.level || 1;
  const nivelMul = Math.pow(1.03, Math.min(nivel, 100) - 1) * Math.pow(1.0008, Math.max(0, nivel - 100));
  const gearMul = 1 + Math.min(1.6, eu.equipDmg || 0) + Math.min(1.2, (eu.forca || 0) * .025) + .18; // talentos/buffs: folga
  const sb = eu.setBonus || {};
  const setMul = 1 + (sb.dmg || 0) + ((kind === 'skill' || kind === 'skill2') ? (sb.skillDmg || 0) : 0) + (kind === 'ult' ? (sb.ultDmg || 0) : 0);
  const guildMul = 1 + (eu.guild ? guildaBonusDano(eu.guild) : 0);
  const mult = clamp(+d.mul || 1, .25, def.multMax);
  let dmg = (CLASS_DMG_SRV[eu.cls] || 16) * nivelMul * gearMul * setMul * guildMul * mult * (0.9 + Math.random() * 0.22);
  if (Math.random() < .16 + (sb.crit || 0)) dmg *= 1.9 + (sb.critDmg || 0); // critico rolado no servidor
  return Math.max(1, Math.round(dmg));
}
function acertarInimigo(eu, d) {
  const e = inimigos.get(String(d.id || ''));
  if (!e) return;
  if (e.inst && eu.partyId !== e.inst) return; // monstro de masmorra de outro grupo
  if (Math.hypot(e.x - eu.x, e.z - eu.z) > 17) return;            // longe demais: nao acerta
  if (Math.hypot(eu.x - SAFE.x, eu.z - SAFE.z) < SAFE.r) return;  // vila segura: sem combate
  /* de dentro de construcao nao ataca mob de fora; em instancia so
     acerta mob da propria instancia (2026-12-23) */
  if (eu.instancia && e.inst !== eu.partyId) return;
  if (!e.inst && typeof dentroEstruturaSrv === 'function' && dentroEstruturaSrv(eu.x, eu.z)) return;
  if (confinado(e) && Math.hypot(eu.x - e.homeX, eu.z - e.homeZ) > arenaRaio(e) + 1.5) return; // fora do circulo: chefao intocavel
  const agora = Date.now();
  let dmg = danoServidor(eu, d); // d.dmg declarado NUNCA entra
  if (dmg <= 0) return;
  // mecanica de chefao: escudo enquanto houver lacaios vivos por perto
  if (e.boss) {
    let lacaios = 0;
    for (const o of inimigos.values()) if (o !== e && !o.boss && !o.inst && Math.hypot(o.x - e.x, o.z - e.z) < 22) lacaios++;
    if (lacaios >= 2) dmg = Math.max(1, Math.round(dmg * 0.2));
    if (!e.aggroDesde) e.aggroDesde = agora;
    if (!e.enfurecido && agora - e.aggroDesde > 150000) { e.enfurecido = true; e.speed *= 1.22; e.dmg *= 1.25; }
  }
  if (e.semanal && e.participantes) e.participantes.add(eu.id);
  e.hp -= dmg;
  broadcastFx(eu, GOLPE_SRV[d.kind] ? d.kind : 'basic', e);
  e.aggro = true; e.alvoId = eu.id; e.chaseT = 0;
  if (e.hp > 0) return;
  inimigos.delete(e.id);
  if (e.raidId && typeof raid4Concluir === 'function') raid4Concluir(e, eu);
  if (e.boss && e.bossZone >= 0) chefaoRespawn[e.bossZone] = Date.now() + 240000;
  if (e.mini && e.region >= 0) miniRespawn[e.region] = Date.now() + 180000;
  /* ouro no ritmo do cliente solo: moeda ~8.5*(1+min(nv,100)*.15+...) x moedas */
  const moeda = 8.5 * (1 + Math.min(e.level, 100) * .15 + Math.max(0, e.level - 100) * .045);
  const ouro = Math.max(1, Math.round(moeda * (e.boss ? 4 : e.mini ? 3 : e.elite ? 2 : 1.15)));
  /* XP: forte paga ate +60%, fraco despenca (anti-farm, igual cliente) */
  const difNv = e.level - (eu.level || 1);
  const xpFator = difNv >= 0 ? 1 + Math.min(.6, difNv * .05) : Math.max(.05, 1 + difNv * .12);
  const xpGanho = Math.max(1, Math.round(e.xp * xpFator));
  broadcast('event', { kind: 'enemy_died', id: e.id, killerId: eu.id, killerName: eu.name,
    name: e.name, type: e.type, level: e.level, region: e.region, boss: e.boss ? 1 : 0, mini: e.mini ? 1 : 0, elite: e.elite ? 1 : 0,
    xp: xpGanho, gold: ouro, key: (e.boss || e.mini) ? 1 : 0, keyRegion: e.region, x: +e.x.toFixed(1), z: +e.z.toFixed(1) });
  // grupo divide XP (50% p/ cada aliado perto) — XP autoritativo tambem
  if (eu.partyId) {
    for (const j of grupos.get(eu.partyId) || []) {
      if (j !== eu && Math.hypot(j.x - e.x, j.z - e.z) < 45) {
        authGanharXp(j, Math.round(xpGanho * 0.5));
        enviar(j.socket, 'event', { kind: 'xp_share', xp: Math.round(xpGanho * 0.5), from: eu.name });
      }
    }
  }
  // abate/XP/ouro decididos aqui (nunca pelo cliente)
  const a = authDe(eu);
  a.kills++; if (e.boss || e.mini) a.bosses++;
  a.ouro = clamp(a.ouro + ouro, 0, 999999999);
  authGanharXp(eu, xpGanho);
  registrarStats(eu, {});
  pontosTemporada(eu, 1, (e.boss || e.mini) ? 1 : 0);
  if (eu.guild) guildaRegistrarAbate(eu, e);
  if (e.semanal && e.participantes) {
    for (const pid of e.participantes)
      for (const j of clientes.values()) if (j.id === pid) enviar(j.socket, 'event', { kind: 'weekly_reward' });
    if (chefeSemanal === e) chefeSemanal = null;
  }
  salvar();
}
/* ---- contas, nuvem, ranking, codigo de grupo ---- */
const tentativasLogin = new Map();
/* Usuario normalizado: "Eduardo Fernando", "eduardo fernando" e
   "Éduardo_Fernando" sao a MESMA conta. Sem isso a mesma pessoa
   criava/logava com grafia diferente e parecia senha errada. */
function normalizarUsuario(u) {
  return String(u || '').trim().toLowerCase().normalize('NFD')
    .replace(/[\u0300-\u036f]/g, '').replace(/\s+/g, '_');
}
function usuarioOk(u) { return /^[a-z0-9_.-]{3,20}$/.test(u); }
/* migra chaves antigas de contas/nuvem p/ forma normalizada */
for (const k of Object.keys(contas)) {
  const nk = normalizarUsuario(k);
  if (nk !== k && !contas[nk]) { contas[nk] = contas[k]; delete contas[k]; }
}
for (const k of Object.keys(nuvem)) {
  if (k.startsWith('conta:')) {
    const nk = 'conta:' + normalizarUsuario(k.slice(6));
    if (nk !== k && !nuvem[nk]) { nuvem[nk] = nuvem[k]; delete nuvem[k]; }
  }
}
function hashSenha(senha, salt) { return crypto.scryptSync(String(senha), salt, 64).toString('hex'); }
/* Varias sessoes ao mesmo tempo (celular + PC): antes era UMA so,
   logar num aparelho derrubava a sessao do outro ("sessao expirou"
   com a senha certa). Mantem as 5 mais recentes, 30 dias cada. */
function sessoesDaConta(conta) {
  if (!Array.isArray(conta.sessions)) conta.sessions = [];
  if (conta.sessionHash) { /* formato antigo -> migra */
    conta.sessions.push({ hash: conta.sessionHash, exp: conta.sessionExp || 0 });
    conta.sessionHash = null; conta.sessionExp = 0; conta.sessions = [];
  }
  conta.sessions = conta.sessions.filter(x => x && x.hash && x.exp > Date.now());
  return conta.sessions;
}
function novaSessao(conta) {
  const token = crypto.randomBytes(32).toString('hex');
  const lista = sessoesDaConta(conta);
  lista.push({ hash: hashToken(token), exp: Date.now() + 30 * 24 * 3600 * 1000 });
  conta.sessions = lista.slice(-5);
  return token;
}
function sessaoValida(conta, token) {
  return sessoesDaConta(conta).some(x => tokenOk(x.hash, token));
}
function contaRegistrar(eu, d) {
  const user = normalizarUsuario(d.user), pass = String(d.pass || '');
  if (!usuarioOk(user)) return enviar(eu.socket, 'error', { code: 'user_invalid', message: 'Usuário inválido: use 3 a 20 letras/números (espaço vira _).' });
  if (pass.length < 6 || pass.length > 72) return enviar(eu.socket, 'error', { code: 'pass_invalid', message: 'Senha precisa de 6 a 72 caracteres.' });
  if (contas[user]) return enviar(eu.socket, 'error', { code: 'user_exists', message: 'A conta "' + user + '" já existe. Toque ENTRAR com a mesma senha (ou recupere pelo código).' });
  const salt = crypto.randomBytes(16).toString('hex');
  contas[user] = { salt, hash: hashSenha(pass, salt), charId: eu.id, criadaEm: Date.now() };
  const emailReg = cleanText(d.email, 80).toLowerCase();
  if (emailReg && /^[^@\s]+@[^@\s]+\.[^@\s]+$/.test(emailReg)) contas[user].email = emailReg;
  eu.contaUser = user;
  const token = novaSessao(contas[user]);
  salvar();
  enviar(eu.socket, 'account', { user, session: token, charId: eu.id, cloud: metaNuvem(user), created: 1, createdAt: contas[user].criadaEm, cloudSavedAt: (metaNuvem(user) || {}).savedAt || 0, message: 'Conta "' + user + '" criada e ativa neste aparelho. Toque ENVIAR SAVE P/ NUVEM p/ guardar o progresso.' });
}
function contaEntrar(eu, d) {
  const user = normalizarUsuario(d.user), pass = String(d.pass || '');
  const chave = eu.ip + ':' + user, agora = Date.now();
  const tent = (tentativasLogin.get(chave) || []).filter(t => agora - t < 10 * 60 * 1000);
  if (tent.length >= 8) return enviar(eu.socket, 'error', { code: 'rate_limit', message: 'Muitas tentativas erradas. Espere alguns minutos e tente de novo.' });
  const conta = contas[user];
  if (!conta) {
    tent.push(agora); tentativasLogin.set(chave, tent);
    return enviar(eu.socket, 'error', { code: 'user_not_found',
      message: 'Conta "' + user + '" não encontrada neste servidor. Confira o usuário ou toque CRIAR CONTA (se o servidor reiniciou, crie de novo com a mesma senha — seu save do aparelho continua).' });
  }
  let ok = false;
  if (pass.length >= 6 && pass.length <= 72) {
    const a = Buffer.from(conta.hash), b = Buffer.from(hashSenha(pass, conta.salt));
    ok = a.length === b.length && crypto.timingSafeEqual(a, b);
  }
  if (!ok) {
    tent.push(agora); tentativasLogin.set(chave, tent);
    return enviar(eu.socket, 'error', { code: 'wrong_password',
      message: 'Senha não confere p/ a conta "' + user + '". Confira maiúsculas/espaços ou recupere pelo código.' });
  }
  tentativasLogin.delete(chave);
  conta.charId = eu.id;
  eu.contaUser = user;
  const token = novaSessao(conta);
  salvar();
  enviar(eu.socket, 'account', { user, session: token, charId: eu.id, cloud: metaNuvem(user), created: 0, createdAt: conta.criadaEm || 0, cloudSavedAt: (metaNuvem(user) || {}).savedAt || 0, message: 'Conta "' + user + '" ativa.' + (metaNuvem(user) ? ' Save na nuvem encontrado.' : ' Ainda sem save na nuvem — toque ENVIAR SAVE P/ NUVEM.') });
}
function contaSessao(eu, d) {
  const user = normalizarUsuario(d.user), conta = contas[user];
  if (!conta) return enviar(eu.socket, 'error', { code: 'user_not_found',
    message: 'Conta "' + user + '" não está neste servidor (pode ter reiniciado). Toque CRIAR CONTA com o mesmo usuário e senha.' });
  if (!sessaoValida(conta, d.session)) {
    return enviar(eu.socket, 'error', { code: 'session_expired', message: 'Sessão expirou neste aparelho. Entre com usuário e senha (sua conta e nuvem continuam).' });
  }
  eu.contaUser = user;
  enviar(eu.socket, 'account', { user, session: d.session, charId: conta.charId, cloud: metaNuvem(user), created: 0, createdAt: conta.criadaEm || 0, cloudSavedAt: (metaNuvem(user) || {}).savedAt || 0, message: 'Conta ativa.' });
}
function chaveNuvem(eu) { return eu.contaUser ? 'conta:' + eu.contaUser : 'char:' + eu.id; }
function metaNuvem(user) {
  const n = nuvem['conta:' + user];
  return n ? { savedAt: n.savedAt, level: n.level, cls: n.cls } : null;
}
function nuvemGuardar(eu, d, tipoResposta) {
  const respT = tipoResposta === 'offline_sync' ? 'offline_sync' : 'cloud';
  const save = typeof d.save === 'string' ? d.save : '';
  if (!save || save.length > 240000) return respT === 'offline_sync' ? enviar(eu.socket, respT, { ok: 0, message: 'Save grande demais p/ nuvem.' }) : enviar(eu.socket, 'error', { message: 'Save grande demais p/ nuvem.' });
  let parsed; try { parsed = JSON.parse(save); } catch { return enviar(eu.socket, 'error', { message: 'Save inválido.' }); }
  if (!parsed || typeof parsed !== 'object' || !parsed.cls) return enviar(eu.socket, 'error', { message: 'Save inválido.' });
  const chave = chaveNuvem(eu);
  const savedAt = clamp(Math.floor(+d.savedAt) || Date.now(), 0, Date.now() + 60000);
  const atual = nuvem[chave];
  if (atual && atual.savedAt > savedAt && !d.force) {
    return enviar(eu.socket, respT, { ok: 0, savedAt: atual.savedAt, level: atual.level, cls: atual.cls,
      message: 'A nuvem tem um save mais novo (' + new Date(atual.savedAt).toLocaleString('pt-BR') + '). Baixe ele antes.' });
  }
  nuvem[chave] = { save, savedAt, level: clamp(Math.floor(+parsed.level) || 1, 1, 1000), cls: String(parsed.cls).slice(0, 20) };
  if (!nuvemVersoes[chave]) nuvemVersoes[chave] = [];
  if (!nuvemVersoes[chave].length || nuvemVersoes[chave][0].savedAt !== savedAt) {
    nuvemVersoes[chave].unshift({ save, savedAt, level: nuvem[chave].level, cls: nuvem[chave].cls });
    nuvemVersoes[chave] = nuvemVersoes[chave].slice(0, 5);
  }
  salvar();
  enviar(eu.socket, respT, { ok: 1, savedAt, level: nuvem[chave].level, cls: nuvem[chave].cls, cloudSavedAt: savedAt, account: eu.contaUser || null, message: eu.contaUser ? 'Progresso salvo na nuvem da conta "' + eu.contaUser + '".' : 'Save guardado só p/ este personagem/aparelho. Crie/entre numa conta p/ valer em qualquer aparelho.' });
}
function nuvemPegar(eu) {
  const n = nuvem[chaveNuvem(eu)];
  if (!n) return enviar(eu.socket, 'error', { code: 'cloud_empty', message: eu.contaUser ? 'A conta "' + eu.contaUser + '" ainda não tem save na nuvem. Toque ENVIAR SAVE P/ NUVEM.' : 'Entre numa conta primeiro — sem conta, a nuvem é só deste personagem.' });
  enviar(eu.socket, 'cloud_save', { save: n.save, savedAt: n.savedAt, level: n.level, cls: n.cls });
}
/* =====================================================================
   SERVIDOR AUTORITATIVO (2026-12-22): nivel, XP, abates, ouro e dano
   sao calculados/validados AQUI. O cliente manda intencao (tipo de
   golpe, alvo) e o servidor decide o numero. Valores declarados pelo
   cliente (level/kills/dmg/ouro) nao entram direto:
   - nivel/XP/abates/ouro online nascem de eventos do servidor
     (monstro morto aqui, XP/ouro calculados aqui);
   - migracao: quem ja tinha personagem salvo no servidor mantem o
     nivel que o SERVIDOR ja conhecia; personagem novo comeca Nv.1
     online e o progresso solo sincroniza com teto (+10 na hora e
     +30/dia) — declarar Nv.1000 nao vira Nv.1000;
   - ouro p/ depositar no mercado sai do saldo ganho online (semeado
     uma vez na migracao, com teto por nivel);
   - dano e rolado no servidor (classe+nivel+equipamento validado+
     tipo de golpe+recarga); dmg declarado e ignorado.
   Limite honesto: o jogo solo continua local (save no aparelho); o
   que o servidor garante e tudo que vale online/ranking/mercado.
   ===================================================================== */
function xpCurveSrv(lv, pts) {
  if (lv <= pts[0][0]) return pts[0][1];
  for (let i = 1; i < pts.length; i++) {
    if (lv <= pts[i][0]) {
      const t = (Math.log(lv) - Math.log(pts[i - 1][0])) / (Math.log(pts[i][0]) - Math.log(pts[i - 1][0]));
      return pts[i - 1][1] + (pts[i][1] - pts[i - 1][1]) * t;
    }
  }
  return pts[pts.length - 1][1];
}
function xpNeedSrv(level) { /* identica ao xpNeedFor do cliente (grind consistente) */
  const lv = Math.max(1, Math.min(level, 999));
  const base = xpCurveSrv(lv, [[1,18],[50,24],[100,32],[200,55],[350,75],[550,100],[750,140],[1000,190]]);
  const kills = xpCurveSrv(lv, [[1,8],[10,16],[30,25],[70,32],[120,36],[400,42],[1000,50]]);
  const factor = (1 + (lv - 1) * .55) * (lv > 100 ? Math.pow(lv / 100, .36) : 1);
  return Math.round(base * factor * kills);
}
function authDe(eu) {
  let a = autoridade[eu.id];
  if (!a || typeof a !== 'object') {
    a = autoridade[eu.id] = { level: 1, xp: 0, kills: 0, bosses: 0, ouro: 0,
      ultimoSync: Date.now(), criadoEm: Date.now() };
  }
  a.level = clamp(Math.floor(+a.level) || 1, 1, 1000);
  a.xp = Math.max(0, Math.floor(+a.xp) || 0);
  a.kills = Math.max(0, Math.floor(+a.kills) || 0);
  a.bosses = Math.max(0, Math.floor(+a.bosses) || 0);
  a.ouro = clamp(Math.floor(+a.ouro) || 0, 0, 999999999);
  return a;
}
function authSemear(eu, salvo, ch) {
  const existia = !!autoridade[eu.id];
  const a = authDe(eu);
  if (!existia) {
    // migracao uma unica vez: nivel que o servidor ja conhecia (salvo)
    // ou Nv.1 p/ personagem novo; abates/chefões do ranking antigo;
    // ouro semeado com teto por nivel (nao e o valor declarado cru)
    const st = statsRank[eu.id] || {};
    a.level = clamp(Math.floor(+(salvo && salvo.level)) || 1, 1, 1000);
    a.kills = Math.max(0, Math.floor(+st.kills) || 0);
    a.bosses = Math.max(0, Math.floor(+st.bosses) || 0);
    const ouroDeclarado = clamp(Math.floor(+(ch && ch.gold)) || 0, 0, 999999999);
    a.ouro = Math.min(ouroDeclarado, 2000 + a.level * 1500);
    a.ultimoSync = Date.now() - 24 * 3600 * 1000; // 1a sincronizacao solo tem o credito do dia
  }
  authSincronizarNivel(eu, ch && ch.level);
  eu.level = a.level;
  return a;
}
function authSincronizarNivel(eu, nivelDeclarado) {
  // progresso solo entra com teto: +10 imediato e +30 por dia decorrido
  const a = authDe(eu);
  const declarado = clamp(Math.floor(+nivelDeclarado) || 0, 0, 1000);
  if (declarado <= a.level) { eu.level = a.level; return a.level; }
  const dias = Math.max(0, (Date.now() - (a.ultimoSync || Date.now())) / 86400000);
  const teto = a.level + 10 + Math.floor(dias * 30);
  const novo = Math.min(declarado, teto, 1000);
  if (novo > a.level) {
    a.level = novo; a.xp = 0; a.ultimoSync = Date.now();
    eu.level = a.level;
    registrarStats(eu, {});
    salvar();
  }
  return a.level;
}
function authGanharXp(eu, xp) {
  const a = authDe(eu);
  if (a.level >= 1000) return;
  a.xp += Math.max(0, Math.round(+xp) || 0);
  let subiu = false;
  while (a.level < 1000 && a.xp >= xpNeedSrv(a.level)) {
    a.xp -= xpNeedSrv(a.level); a.level++; subiu = true;
  }
  if (a.level >= 1000) a.xp = 0;
  eu.level = a.level;
  if (subiu) registrarStats(eu, {});
}
/* Conjuntos (mesmos bonus do cliente): servidor conta pecas validadas
   (setId so entra em item epico+ via mktValidarItem) e aplica a parte
   de dano/critico no dano autoritativo. Declarar bonus nao basta. */
const SET_BONUS_SRV = {
  vale:      { name: 'Conjunto do Vale Lúmen', two: { hpPct: .08, regen: .4 }, four: { dmg: .08, speed: .04 } },
  presa:     { name: 'Conjunto da Presa Gélida', two: { armor: .06, crit: .04 }, four: { critDmg: .25, cd: .08 } },
  caldeira:  { name: 'Conjunto da Caldeira', two: { dmg: .07, armor: .03 }, four: { skillDmg: .12, lifesteal: .02 } },
  santuario: { name: 'Conjunto do Santuário Roxo', two: { crit: .05, energy: .12 }, four: { ultDmg: .15, dmg: .06 } }
};
function authEquipamento(eu, ch) {
  // snapshot de equipamento validado item a item (mesma regra do
  // mercado); serve p/ dano/poder do servidor, nunca o valor cru
  eu.equipDmg = 0; eu.equipPower = 0; eu.equipHp = 0;
  eu.setBonus = {}; eu.setInfo = null;
  const lista = Array.isArray(ch && ch.equip) ? ch.equip.slice(0, 4) : (Array.isArray(ch) ? ch.slice(0, 4) : []);
  const slots = new Set(); const pecas = {};
  for (const bruto of lista) {
    const item = (typeof mktValidarItem === 'function') ? mktValidarItem(bruto, eu.level) : null;
    if (!item || slots.has(item.slot)) continue;
    slots.add(item.slot);
    eu.equipDmg += Math.min(0.6, item.stats.dmg || 0);
    eu.equipHp += Math.min(2500, item.stats.hp || 0);
    eu.equipPower += item.power;
    if (item.setId && SET_BONUS_SRV[item.setId]) pecas[item.setId] = (pecas[item.setId] || 0) + 1;
  }
  let melhor = null;
  for (const [id, n] of Object.entries(pecas)) {
    const def = SET_BONUS_SRV[id];
    if (n >= 2) for (const [k, v] of Object.entries(def.two)) eu.setBonus[k] = (eu.setBonus[k] || 0) + v;
    if (n >= 4) for (const [k, v] of Object.entries(def.four)) eu.setBonus[k] = (eu.setBonus[k] || 0) + v;
    if (!melhor || n > melhor.pieces) melhor = { id, name: def.name, pieces: n, tier: n >= 4 ? 4 : n >= 2 ? 2 : 0 };
  }
  if (melhor) eu.setInfo = { ...melhor, bonus: eu.setBonus };
  const forcaMax = 3 * Math.max(0, eu.level - 1) + 30;
  eu.forca = clamp(Math.floor(+(ch && ch.forca)) || 0, 0, forcaMax);
}
function registrarStats(eu, d) {
  // nivel/abates/chefões: SO do servidor (autoridade). Do cliente so
  // entram torre/masmorras/poder, com teto de plausibilidade por nivel.
  const atual = statsRank[eu.id] || {};
  const a = authDe(eu);
  const num = (v, max, padrao) => Number.isFinite(+v) ? clamp(Math.floor(+v), 0, max) : (padrao || 0);
  const poderServidor = a.level * 10 + (eu.equipPower || 0);
  statsRank[eu.id] = {
    name: eu.name, cls: eu.cls,
    level: a.level,
    kills: a.kills,
    bosses: a.bosses,
    tower: Math.max(atual.tower || 0, num(d.tower, 20 + a.level, atual.tower)),
    dungeons: Math.max(atual.dungeons || 0, num(d.dungeons, Math.max(50, a.kills), atual.dungeons)),
    power: Math.max(poderServidor, Math.min(num(d.power, 1000000, atual.power), poderServidor + a.level * 25 + 500)),
    updatedAt: Date.now()
  };
  if (eu.level >= 5 && eu.convidadoPor) conviteRecompensa(eu);
}
function rankingTop() {
  return Object.values(statsRank)
    .sort((a, b) => (b.level - a.level) || (b.power - a.power) || (b.kills - a.kills))
    .slice(0, 20)
    .map(s => ({ name: s.name, cls: s.cls, level: s.level, kills: s.kills, bosses: s.bosses, tower: s.tower, dungeons: s.dungeons, power: s.power }));
}
function codigoGrupoCriar(eu) {
  if (!eu.partyId) {
    eu.partyId = 'party-' + crypto.randomUUID().slice(0, 8);
    grupos.set(eu.partyId, new Set([eu]));
  }
  let codigo = '';
  const letras = 'ABCDEFGHJKMNPQRSTUVWXYZ23456789';
  do { codigo = Array.from({ length: 6 }, () => letras[Math.floor(Math.random() * letras.length)]).join(''); }
  while (codigosGrupo.has(codigo));
  codigosGrupo.set(codigo, { partyId: eu.partyId, donoId: eu.id, ate: Date.now() + 10 * 60 * 1000 });
  avisarGrupo(eu.partyId);
  enviar(eu.socket, 'party_code', { code: codigo, expiresMin: 10 });
}
function codigoGrupoEntrar(eu, d) {
  const codigoBruto = String(d.code || '').toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 8);
  if (codigoBruto.length === 8 && typeof linkGrupoEntrar === 'function' && linkGrupoEntrar(eu, codigoBruto)) return;
  const codigo = codigoBruto.slice(0, 6);
  const reg = codigosGrupo.get(codigo);
  if (!reg || reg.ate < Date.now()) return enviar(eu.socket, 'error', { message: 'Código de grupo inválido ou expirado.' });
  const grupo = grupos.get(reg.partyId);
  if (!grupo || !grupo.size) return enviar(eu.socket, 'error', { message: 'Esse grupo já acabou.' });
  if (grupo.size >= PARTY_MAX && !grupo.has(eu)) return enviar(eu.socket, 'error', { message: 'Grupo cheio (máx. ' + PARTY_MAX + ').' });
  sairDoGrupo(eu);
  eu.partyId = reg.partyId;
  grupo.add(eu);
  avisarGrupo(eu.partyId);
  broadcast('chat', { from: 'Reinos', channel: 'geral', text: eu.name + ' entrou num grupo pelo código.' }, eu.socket);
}


/* =====================================================================
   PRO COMPLETA (2026-12-21): lista online/ir ate amigo, arena PvP,
   masmorra em grupo sincronizada, chefe mundial semanal (sab 19h),
   guilda completa (mural/missao/ranking), ranking de temporada,
   convite de amigo, telemetria anonima agregada, nuvem versionada,
   reconexao suave (graca de 120s) e mecanicas de chefao no servidor.
   Tudo aditivo e compativel com clientes antigos.
   ===================================================================== */
let guildasExtra = {};    // nome -> {mural:[{from,text,at}], quest:{week,kills,goal}}
let temporada = {};       // season -> {charId:{name,level,kills,bosses,points}}
let convitesAmigo = {};   // codigo -> {donoId, donoNome, usados:[charId]}
let telemetria = {};      // kind:region -> contador (so agregados, sem id)
let nuvemVersoes = {};    // chave -> [{save,savedAt,level,cls}] (max 5)
let mercado = { anuncios: {}, carteiras: {}, seq: 0 }; // mercado entre jogadores (autoritativo)
let amigos = {};          // charId -> [{id,name,at}] lista de amigos persistente
let autoridade = {};      // charId -> {level,xp,kills,bosses,ouro,ultimoSync,criadoEm} (servidor decide)
try {
  const bruto2 = JSON.parse(fs.readFileSync(SAVE_FILE, 'utf8')) || {};
  if (bruto2.__v2) {
    guildasExtra = bruto2.guildasExtra || {};
    temporada = bruto2.temporada || {};
    convitesAmigo = bruto2.convitesAmigo || {};
    telemetria = bruto2.telemetria || {};
    nuvemVersoes = bruto2.nuvemVersoes || {};
    if (bruto2.mercado && typeof bruto2.mercado === 'object') mercado = {
      anuncios: bruto2.mercado.anuncios || {}, carteiras: bruto2.mercado.carteiras || {},
      seq: Math.floor(+bruto2.mercado.seq) || 0 };
    if (bruto2.amigos && typeof bruto2.amigos === 'object') amigos = bruto2.amigos;
    if (bruto2.autoridade && typeof bruto2.autoridade === 'object') autoridade = bruto2.autoridade;
  }
} catch {}
const _salvarProPrev = salvar;
salvar = function () {
  // mesmo arquivo, campos novos ao lado dos antigos (compativel)
  if (salvando) { salvarPendente = true; return; }
  salvando = true;
  const tmp = SAVE_FILE + '.tmp';
  fs.writeFile(tmp, JSON.stringify({ __v2: 1, chars: salvos, contas, nuvem, stats: statsRank,
    guildasExtra, temporada, convitesAmigo, telemetria, nuvemVersoes, mercado, amigos, autoridade }), (err) => {
    const fim = () => { salvando = false; if (salvarPendente) { salvarPendente = false; salvar(); } };
    if (!err) fs.rename(tmp, SAVE_FILE, fim); else fim();
  });
};
function seasonAtual() { const d = new Date(); return d.getFullYear() + '-' + String(d.getMonth() + 1).padStart(2, '0'); }
function semanaAtual() {
  const d = new Date(); const jan = new Date(d.getFullYear(), 0, 1);
  return d.getFullYear() + '-S' + Math.ceil((((d - jan) / 86400000) + jan.getDay() + 1) / 7);
}
function pontosTemporada(eu, kills, bosses) {
  const s = seasonAtual();
  if (!temporada[s]) temporada[s] = {};
  const reg = temporada[s][eu.id] || { name: eu.name, level: eu.level, kills: 0, bosses: 0, points: 0 };
  reg.name = eu.name; reg.level = Math.max(reg.level || 0, eu.level);
  reg.kills += kills || 0; reg.bosses += bosses || 0;
  reg.points += (kills || 0) * 1 + (bosses || 0) * 50;
  temporada[s][eu.id] = reg;
}
/* ---- Guilda estruturada (2026-12-23): nivel/XP, brasao, cargos,
   contribuicao por membro, missao semanal e bonus de dano por nivel.
   Mesmo esquema da casa: estado do servidor, sincronizado p/ todos. */
const GUILD_MAX_LEVEL = 30;
function guildaXpNeed(level) { return Math.round(200 * Math.pow(Math.max(1, level), 1.45)); }
function guildaBonusDano(nome) { const g = guildasExtra[nome]; return g ? Math.min(.10, Math.max(0, (g.level || 1) - 1) * .004) : 0; }
function emblemaValido(d, atual) {
  const base = atual || { icon: '🛡', color: '#ffd94d', bg: '#3b2a6b', shape: 'escudo' };
  if (!d || typeof d !== 'object') return base;
  const cor = v => /^#[0-9a-fA-F]{6}$/.test(String(v || '')) ? String(v).toLowerCase() : null;
  return {
    icon: cleanText(d.icon, 4) || base.icon,
    color: cor(d.color) || base.color,
    bg: cor(d.bg) || base.bg,
    shape: ['escudo', 'circulo', 'losango', 'estandarte'].includes(d.shape) ? d.shape : base.shape
  };
}
function guildaExtra(nome) {
  if (!guildasExtra[nome]) guildasExtra[nome] = { mural: [], quest: { week: semanaAtual(), kills: 0, goal: 300 } };
  const g = guildasExtra[nome];
  if (!Array.isArray(g.mural)) g.mural = [];
  if (!g.quest || g.quest.week !== semanaAtual()) g.quest = { week: semanaAtual(), kills: 0, goal: 300, rewarded: 0 };
  g.level = clamp(Math.floor(+g.level) || 1, 1, GUILD_MAX_LEVEL);
  g.xp = Math.max(0, Math.floor(+g.xp) || 0);
  g.totalXp = Math.max(g.totalXp || 0, g.xp);
  g.kills = Math.max(0, Math.floor(+g.kills) || 0);
  g.bosses = Math.max(0, Math.floor(+g.bosses) || 0);
  g.emblema = emblemaValido(g.emblema, null);
  g.motd = cleanText(g.motd, 120);
  if (!g.contrib || typeof g.contrib !== 'object') g.contrib = {};
  if (!g.createdAt) g.createdAt = Date.now();
  return g;
}
function guildaCargo(g, id) {
  if (g.founderId && g.founderId === id) return 'fundador';
  const c = g.contrib[id];
  return (c && c.role === 'oficial') ? 'oficial' : 'membro';
}
function guildaMembroTocar(eu) {
  if (!eu.guild) return null;
  const g = guildaExtra(eu.guild);
  const c = g.contrib[eu.id] || { xp: 0, kills: 0, bosses: 0, joinedAt: Date.now(), role: 'membro' };
  c.name = eu.name; c.level = eu.level; c.cls = eu.cls; c.title = eu.title || '';
  g.contrib[eu.id] = c;
  return g;
}
function estadoGuilda(nome) {
  const g = guildaExtra(nome);
  const online = new Map();
  for (const j of clientes.values()) if (j.id && j.guild === nome) online.set(j.id, j);
  const ids = new Set([...Object.keys(g.contrib), ...online.keys()]);
  for (const [id, s] of Object.entries(salvos)) if (s && s.guild === nome) ids.add(id);
  const members = [...ids].map(id => {
    const j = online.get(id), s = salvos[id] || {}, c = g.contrib[id] || {};
    return { id, name: (j && j.name) || s.name || c.name || 'Herói',
      level: (j && j.level) || s.level || c.level || 1, cls: (j && j.cls) || s.cls || c.cls || '',
      title: (j && j.title) || s.title || c.title || '', role: guildaCargo(g, id),
      online: !!j, contribXp: c.xp || 0, kills: c.kills || 0, bosses: c.bosses || 0, joinedAt: c.joinedAt || null };
  }).sort((a, b) => (b.online - a.online) || (b.contribXp - a.contribXp) || (b.level - a.level));
  return { name: nome, level: g.level, xp: g.xp, xpNext: g.level >= GUILD_MAX_LEVEL ? 0 : guildaXpNeed(g.level),
    totalXp: g.totalXp, kills: g.kills, bosses: g.bosses,
    emblema: g.emblema, emblem: g.emblema, motd: g.motd || '',
    founderId: g.founderId || null, founderName: g.founderName || '', createdAt: g.createdAt,
    quest: { week: g.quest.week, kills: g.quest.kills, goal: g.quest.goal, done: g.quest.kills >= g.quest.goal ? 1 : 0 },
    perks: { dmgBonus: +guildaBonusDano(nome).toFixed(3) },
    members };
}
function guildaGanharXp(nome, xp, eu) {
  const g = guildaExtra(nome);
  xp = Math.max(0, Math.round(xp) || 0); if (!xp) return;
  g.xp += xp; g.totalXp += xp;
  if (eu) { const c = g.contrib[eu.id]; if (c) c.xp += xp; }
  let subiu = false;
  while (g.level < GUILD_MAX_LEVEL && g.xp >= guildaXpNeed(g.level)) { g.xp -= guildaXpNeed(g.level); g.level++; subiu = true; }
  if (g.level >= GUILD_MAX_LEVEL) g.xp = 0;
  if (subiu) {
    for (const j of clientes.values()) if (j.id && j.guild === nome) {
      enviar(j.socket, 'event', { kind: 'guild_levelup', guild: nome, level: g.level });
      enviar(j.socket, 'chat', { from: 'Reinos', channel: 'guilda', text: '🏰 A guilda ' + nome + ' subiu p/ o nível ' + g.level + '! Bônus de dano +' + Math.round(guildaBonusDano(nome) * 100) + '%.' });
    }
    avisarGuilda(nome);
  }
}
function guildaRegistrarAbate(eu, e) {
  const g = guildaMembroTocar(eu); if (!g) return;
  const c = g.contrib[eu.id];
  g.quest.kills++; g.kills++; c.kills++;
  if (e.boss || e.mini) { g.bosses++; c.bosses++; }
  let xp = e.boss ? 80 : e.mini ? 30 : e.elite ? 6 : 2;
  if (g.quest.kills >= g.quest.goal && !g.quest.rewarded) { g.quest.rewarded = 1; xp += 500; }
  guildaGanharXp(eu.guild, xp, eu);
}
function tituloValido(v) {
  if (typeof v !== 'string') return '';
  return v.replace(/[<>&"'`]/g, '').replace(/\s+/g, ' ').trim().slice(0, 28);
}
function tituloSincronizar(eu, v) {
  if (typeof v !== 'string') return;
  const t = tituloValido(v);
  if (t === eu.title) return;
  eu.title = t;
  if (salvos[eu.id]) salvos[eu.id].title = t;
  if (eu.guild) guildaMembroTocar(eu);
  salvar();
}
/* ---- 18: lista online + ir ate o amigo ---- */
const CLS_NOMES = { guerreiro: 'Guerreiro', patrulheiro: 'Patrulheiro', ronin: 'Ronin do Véu', mago: 'Mago Arcano', necromante: 'Necromante', arcano: 'Cronomante', druida: 'Engenheiro', marionetes: 'Cronomante', paladino: 'Engenheiro', cronomante: 'Cronomante', engenheiro: 'Engenheiro', pirata: 'Pirata', berserker: 'Berserker', xama: 'Xamã', duelista: 'Duelista' };

/* Busca de amigo tolerante (2026-12-22): nome pode ter sido ajustado
   pelo servidor (Vitinho -> Vitinho2), digitado sem acento/espaco ou
   so o comeco. Exato primeiro; depois normalizado; depois prefixo
   unico. Erro diz quem esta online p/ nao parecer "server diferente". */
function normNome(v){return String(v||'').normalize('NFD').replace(/[\u0300-\u036f]/g,'').toLowerCase().replace(/[^a-z0-9]/g,'');}
function acharOnline(nome){
  const bruto=String(nome||'').trim(); if(!bruto) return null;
  const exato=porNome.get(bruto.toLowerCase()); if(exato) return exato;
  const alvo=normNome(bruto); if(alvo.length<3) return null;
  const js=jogadoresOnline();
  let m=js.filter(j=>normNome(j.name)===alvo);
  if(m.length===1) return m[0];
  m=js.filter(j=>normNome(j.name).replace(/[0-9]+$/,'')===alvo);
  if(m.length===1) return m[0];
  m=js.filter(j=>normNome(j.name).startsWith(alvo));
  return m.length===1?m[0]:null;
}
function erroNaoOnline(eu,tipo,extra){
  const nomes=jogadoresOnline().filter(j=>j!==eu).map(j=>j.name);
  enviar(eu.socket,tipo,Object.assign({},extra||{},{message:'Amigo não está online neste servidor agora.'+
    (nomes.length?' Online aqui: '+nomes.slice(0,8).join(', ')+'. Confira o nome exato e se ele tocou CONECTAR no ONLINE.':' Ninguém mais conectado aqui — ele precisa abrir o jogo e tocar CONECTAR no ONLINE.')}));
}
function listaOnline(eu) {
  const list = jogadoresOnline().map(j => ({
    name: j.name, cls: j.cls, clsName: CLS_NOMES[j.cls] || j.cls, level: j.level,
    guild: j.guild || '', guildLevel: j.guild ? guildaExtra(j.guild).level : 0,
    guildEmblem: j.guild ? guildaExtra(j.guild).emblema : null,
    title: j.title || '', setInfo: j.setInfo || null, status: j.status || 'online',
    regionName: ['Vale Lúmen', 'Picos Gélidos', 'Caldeira', 'Santuário Roxo', 'Bosque Umbral', 'Dunas de Ouro', 'Abismo Glacial', 'Céu Partido'][regiaoSrv(j.x, j.z)]
  }));
  enviar(eu.socket, 'online', { list });
}
function teleportAmigo(eu, d) {
  const agora = Date.now();
  if (agora - (eu.ultimoTeleport || 0) < 30000) return enviar(eu.socket, 'error', { message: 'Espere um pouco p/ ir até outro amigo (30s).' });
  const alvo = acharOnline(d.targetName);
  if (!alvo || alvo === eu) return erroNaoOnline(eu, 'error');
  if (eu.pvp || alvo.pvp) return enviar(eu.socket, 'error', { message: 'Não dá p/ teleportar durante duelo.' });
  eu.ultimoTeleport = agora; eu.ultimoSalto = agora;
  eu.x = clamp(alvo.x + 2.5, -WORLD, WORLD); eu.z = clamp(alvo.z + 2.5, -WORLD, WORLD);
  enviar(eu.socket, 'event', { kind: 'teleport', x: eu.x, z: eu.z, name: alvo.name });
  enviar(alvo.socket, 'chat', { from: 'Reinos', channel: 'geral', text: eu.name + ' chegou perto de você!' });
}
/* ---- 7: arena PvP amistosa ---- */
const ARENA = { x: -58, z: 108 }; /* arena fisica do cliente RVL_ARENA_POS */
function pvpConvidar(eu, d) {
  const agora = Date.now();
  if (agora - (eu.ultimoConvite || 0) < 3000) return enviar(eu.socket, 'error', { message: 'Espere 3s p/ convidar de novo.' });
  eu.ultimoConvite = agora;
  const alvo = acharOnline(d.targetName);
  if (!alvo || alvo === eu) return erroNaoOnline(eu, 'error');
  if (eu.pvp || alvo.pvp) return enviar(eu.socket, 'error', { message: 'Alguém já está em duelo.' });
  alvo.pvpConvite = { de: eu.id, ate: agora + INVITE_TTL_MS };
  enviar(alvo.socket, 'pvp', { kind: 'invite', from: eu.name });
}
function pvpAceitar(eu) {
  const conv = eu.pvpConvite; eu.pvpConvite = null;
  if (!conv || conv.ate < Date.now()) return enviar(eu.socket, 'error', { message: 'Convite de duelo expirado.' });
  let outro = null;
  for (const j of clientes.values()) if (j.id === conv.de) outro = j;
  if (!outro || outro.pvp || eu.pvp) return enviar(eu.socket, 'error', { message: 'Duelo não está mais disponível.' });
  const hpDuelo = 1000;
  eu.pvp = { oppId: outro.id, hp: hpDuelo, volta: { x: eu.x, z: eu.z } };
  outro.pvp = { oppId: eu.id, hp: hpDuelo, volta: { x: outro.x, z: outro.z } };
  const arenaPos = ARENA; /* duelo sempre na arena fisica */
  eu.x = arenaPos.x - 4; eu.z = arenaPos.z; outro.x = arenaPos.x + 4; outro.z = arenaPos.z;
  eu.ultimoSalto = outro.ultimoSalto = Date.now();
  enviar(eu.socket, 'pvp', { kind: 'start', oppName: outro.name, x: eu.x, z: eu.z, oppX: outro.x, oppZ: outro.z, hp: hpDuelo });
  enviar(outro.socket, 'pvp', { kind: 'start', oppName: eu.name, x: outro.x, z: outro.z, oppX: eu.x, oppZ: eu.z, hp: hpDuelo });
  pvpPulso(eu, outro);
  broadcast('chat', { from: 'Reinos', channel: 'geral', text: '⚔ Duelo amistoso: ' + eu.name + ' × ' + outro.name + '!' });
}
function pvpPulso(eu, outro) {
  // a cada 500ms manda HP + posicao atual do oponente: sem isso o cliente
  // usa a posicao do start p/ decidir se o golpe alcanca e nunca acerta
  const tick = () => {
    if (!eu.pvp || !outro.pvp || eu.pvp.oppId !== outro.id) return;
    enviar(eu.socket, 'pvp', { kind: 'hp', myHp: Math.max(0, eu.pvp.hp), oppHp: Math.max(0, outro.pvp.hp), oppX: outro.x, oppZ: outro.z });
    enviar(outro.socket, 'pvp', { kind: 'hp', myHp: Math.max(0, outro.pvp.hp), oppHp: Math.max(0, eu.pvp.hp), oppX: eu.x, oppZ: eu.z });
    eu.pvp.pulso = setTimeout(tick, 500);
  };
  eu.pvp.pulso = setTimeout(tick, 500);
}
function pvpEncerrar(eu, vencedor) {
  const eraRanked = !!(eu.pvp && eu.pvp.ranked);
  let outro = null;
  for (const j of clientes.values()) if (eu.pvp && j.id === eu.pvp.oppId) outro = j;
  const voltaEu = eu.pvp && eu.pvp.volta, voltaOutro = outro && outro.pvp && outro.pvp.volta;
  if (eu.pvp && eu.pvp.pulso) clearTimeout(eu.pvp.pulso);
  if (outro && outro.pvp && outro.pvp.pulso) clearTimeout(outro.pvp.pulso);
  eu.pvp = null; if (outro) outro.pvp = null;
  if (voltaEu) { eu.x = voltaEu.x; eu.z = voltaEu.z; eu.ultimoSalto = Date.now(); }
  if (outro && voltaOutro) { outro.x = voltaOutro.x; outro.z = voltaOutro.z; outro.ultimoSalto = Date.now(); }
  let ratings = null;
  if (eraRanked && outro && vencedor && typeof pvpRankedAplicar === 'function')
    ratings = pvpRankedAplicar(vencedor, vencedor === eu ? outro : eu);
  enviar(eu.socket, 'pvp', { kind: 'end', won: vencedor === eu ? 1 : 0, ranked: eraRanked ? 1 : 0,
    rating: ratings ? (vencedor === eu ? ratings.vencedor : ratings.perdedor) : undefined,
    oppRating: ratings ? (vencedor === eu ? ratings.perdedorAntes : ratings.vencedorAntes) : undefined });
  if (outro) enviar(outro.socket, 'pvp', { kind: 'end', won: vencedor === outro ? 1 : 0, ranked: eraRanked ? 1 : 0,
    rating: ratings ? (vencedor === outro ? ratings.vencedor : ratings.perdedor) : undefined,
    oppRating: ratings ? (vencedor === outro ? ratings.perdedorAntes : ratings.vencedorAntes) : undefined });
  if (vencedor) broadcast('chat', { from: 'Reinos', channel: 'geral', text: '🏆 ' + vencedor.name + ' venceu o duelo amistoso!' });
}
function pvpAcertar(eu, d) {
  if (!eu.pvp) return;
  const agora = Date.now();
  if (agora - (eu.ultimoHit || 0) < 120) return;
  eu.ultimoHit = agora;
  let outro = null;
  for (const j of clientes.values()) if (j.id === eu.pvp.oppId) outro = j;
  if (!outro || !outro.pvp) { pvpEncerrar(eu, eu); return; }
  if (Math.hypot(outro.x - eu.x, outro.z - eu.z) > 14) return;
  // HP igualado: dano rolado no servidor, normalizado p/ a arena
  const bruto = danoServidor(eu, d);
  if (bruto <= 0) return;
  const dmg = clamp(Math.round(bruto / Math.max(1, Math.pow(1.03, Math.min(eu.level, 100) - 1)) * 2.2), 1, 220);
  outro.pvp.hp -= dmg;
  enviar(eu.socket, 'pvp', { kind: 'hp', myHp: Math.max(0, eu.pvp.hp), oppHp: Math.max(0, outro.pvp.hp), oppX: outro.x, oppZ: outro.z });
  enviar(outro.socket, 'pvp', { kind: 'hp', myHp: Math.max(0, outro.pvp.hp), oppHp: Math.max(0, eu.pvp.hp), oppX: eu.x, oppZ: eu.z });
  if (outro.pvp.hp <= 0) pvpEncerrar(eu, eu);
}
/* ---- 5: masmorra em grupo sincronizada ---- */
/* 32 locais (4 por regiao/bioma) — mesmos ids, coords, tipo, nivel
   recomendado e salas do cliente (POI_DEFS). Seletor de masmorra em
   grupo so aceita masmorra/caverna (20); ruina/segredo sao reconhecidos
   mas recusados com mensagem clara, nunca caem numa masmorra errada. */
const POIS_SRV = {
  'vale-ruinas': { name: 'Ruínas do Primeiro Moinho', x: 104, z: 164, region: 0, type: 'ruina', level: 11, rooms: 3 },
  'vale-caverna': { name: 'Caverna do Eco Verde', x: -104, z: 156, region: 0, type: 'caverna', level: 43, rooms: 4 },
  'vale-segredo': { name: 'Clareira das Vaga-lumes', x: -52, z: 204, region: 0, type: 'segredo', level: 75, rooms: 5 },
  'vale-toca-goblin': { name: 'Toca do Rei Goblin', x: -56, z: 264, region: 0, type: 'masmorra', level: 106, rooms: 6 },
  'picos-tumba-mamute': { name: 'Tumba do Mamute', x: -132, z: -56, region: 1, type: 'masmorra', level: 118, rooms: 3 },
  'picos-caverna': { name: 'Caverna da Presa Antiga', x: -244, z: 58, region: 1, type: 'caverna', level: 177, rooms: 4 },
  'picos-ruinas': { name: 'Ruínas do Farol Congelado', x: -132, z: 96, region: 1, type: 'ruina', level: 236, rooms: 5 },
  'picos-masmorra': { name: 'Masmorra do Rei Viking', x: -208, z: -76, region: 1, type: 'masmorra', level: 294, rooms: 6 },
  'caldeira-masmorra': { name: 'Forja Subterrânea', x: 248, z: 64, region: 2, type: 'masmorra', level: 306, rooms: 3 },
  'caldeira-ruinas': { name: 'Templo das Cinzas', x: 168, z: 116, region: 2, type: 'ruina', level: 392, rooms: 4 },
  'caldeira-caverna': { name: 'Caverna do Rio de Lava', x: 140, z: -112, region: 2, type: 'caverna', level: 478, rooms: 5 },
  'caldeira-hidra': { name: 'Câmara da Hidra', x: 136, z: 64, region: 2, type: 'masmorra', level: 562, rooms: 6 },
  'santuario-cripta': { name: 'Cripta dos Cultistas', x: -108, z: -132, region: 3, type: 'masmorra', level: 586, rooms: 3 },
  'santuario-ruinas': { name: 'Ruínas do Observatório Roxo', x: 88, z: -244, region: 3, type: 'ruina', level: 708, rooms: 4 },
  'santuario-segredo': { name: 'Jardim de Cristal Roxo', x: 44, z: -196, region: 3, type: 'segredo', level: 829, rooms: 5 },
  'santuario-biblioteca': { name: 'Biblioteca do Lich', x: -36, z: -92, region: 3, type: 'masmorra', level: 946, rooms: 6 },
  'umbral-bruxa': { name: 'Cabana da Bruxa Mãe', x: -272, z: 180, region: 4, type: 'masmorra', level: 172, rooms: 3 },
  'umbral-caverna': { name: 'Caverna dos Vaga-lumes', x: -336, z: 208, region: 4, type: 'caverna', level: 244, rooms: 4 },
  'umbral-segredo': { name: 'Clareira do Ancião', x: -208, z: 332, region: 4, type: 'segredo', level: 317, rooms: 5 },
  'umbral-raiz': { name: 'Raiz Profunda', x: -320, z: 320, region: 4, type: 'caverna', level: 388, rooms: 6 },
  'dunas-esfinge': { name: 'Tumba da Esfinge', x: 272, z: 180, region: 5, type: 'masmorra', level: 404, rooms: 3 },
  'dunas-masmorra': { name: 'Pirâmide do Rei Escorpião', x: 336, z: 208, region: 5, type: 'masmorra', level: 485, rooms: 4 },
  'dunas-templo-sol': { name: 'Templo do Sol Partido', x: 320, z: 320, region: 5, type: 'ruina', level: 566, rooms: 5 },
  'dunas-ruinas': { name: 'Oásis Petrificado', x: 240, z: 332, region: 5, type: 'ruina', level: 644, rooms: 6 },
  'abismo-cripta': { name: 'Cripta Glacial', x: -268, z: -180, region: 6, type: 'masmorra', level: 642, rooms: 3 },
  'abismo-caverna': { name: 'Garganta do Leviatã', x: -336, z: -240, region: 6, type: 'caverna', level: 718, rooms: 4 },
  'abismo-yeti': { name: 'Fenda do Yeti Rei', x: -320, z: -320, region: 6, type: 'caverna', level: 794, rooms: 5 },
  'abismo-ruinas': { name: 'Navio Congelado', x: -208, z: -332, region: 6, type: 'ruina', level: 866, rooms: 6 },
  'ceu-mirante': { name: 'Mirante das Nuvens', x: 272, z: -180, region: 7, type: 'segredo', level: 834, rooms: 3 },
  'ceu-masmorra': { name: 'Catedral do Céu Partido', x: 336, z: -208, region: 7, type: 'masmorra', level: 883, rooms: 4 },
  'ceu-ninho-drake': { name: 'Ninho do Drake Celeste', x: 320, z: -320, region: 7, type: 'masmorra', level: 932, rooms: 5 },
  'ceu-segredo': { name: 'Jardim das Nuvens', x: 240, z: -332, region: 7, type: 'segredo', level: 978, rooms: 6 }
};
/* 8 torres de desafio (1/regiao) — mesmos ids/coords/nivel/andares do
   cliente (RVL_TOWERS). A corrida da torre e local do cliente; o servidor
   reconhece as torres p/ nao spawnar mob dentro e validar registros. */
const TORRES_SRV = {
  'vale': { name: 'Torre do Vale', region: 0, floors: 5, level: 10, x: 32, z: 256 },
  'presa': { name: 'Torre da Presa', region: 1, floors: 6, level: 140, x: -264, z: -28 },
  'caldeira': { name: 'Torre da Caldeira', region: 2, floors: 8, level: 340, x: 272, z: -8 },
  'santuario': { name: 'Torre do Santuário', region: 3, floors: 10, level: 630, x: -84, z: -244 },
  'umbral': { name: 'Torre Umbral', region: 4, floors: 7, level: 200, x: -232, z: 116 },
  'dunas': { name: 'Torre das Dunas', region: 5, floors: 9, level: 440, x: 232, z: 116 },
  'abismo': { name: 'Torre do Abismo', region: 6, floors: 11, level: 680, x: -248, z: -104 },
  'ceu': { name: 'Torre do Céu Partido', region: 7, floors: 12, level: 860, x: 232, z: -116 }
};
/* areas fechadas: arena de duelo, casa da guilda, campo de treino,
   torres e POIs — mob do mundo aberto nao spawna dentro */
const ESTRUTURAS_SRV = [
  { x: -58, z: 108, r: 23 }, { x: -30, z: 104, r: 15 }, { x: 64, z: 292, r: 16 },
  ...LOTES_CASA.map(l => ({ x: l.x, z: l.z, r: 13 })),          // casa de cada jogador
  ...Object.values(TORRES_SRV).map(t => ({ x: t.x, z: t.z, r: 15 })),
  ...Object.values(POIS_SRV).map(t => ({ x: t.x, z: t.z, r: 16 }))
];
function estruturaSrv(x, z) {
  for (const c of ESTRUTURAS_SRV) if (Math.hypot(x - c.x, z - c.z) < c.r) return c;
  return null;
}
function dentroEstruturaSrv(x, z) { return !!estruturaSrv(x, z); }
/* INSTANCIA SEGURA (2026-12-23): raid/masmorra/torre em grupo manda
   TODOS p/ a estrutura certa do cliente (coords sincronizadas), limpa
   mob do mundo aberto ao redor e marca j.instancia — mob de fora nao
   agride/acerta, e quem esta dentro so acerta mob da instancia. */
function instanciaEntrar(membros, info) {
  for (const e of [...inimigos.values()])
    if (!e.inst && !e.boss && !e.mini && Math.hypot(e.x - info.x, e.z - info.z) < 34) inimigos.delete(e.id);
  membros.forEach((j, i) => {
    j.instancia = { kind: info.kind, id: info.id, x: info.x, z: info.z, desde: Date.now() };
    j.x = info.x + (i - (membros.length - 1) / 2) * 2.5;
    j.z = info.z + (info.entradaDz != null ? info.entradaDz : 10);
    j.ultimoSalto = Date.now();
    if (j.hp <= 0) j.hp = Math.round(j.maxHp * 0.5);
  });
}
function instanciaSair(j) { if (j) j.instancia = null; }
const masmorras = new Map(); // partyId -> {poi,wave,total,membros:Set<id>,downed:{}}
function dungeonOnda(partyId) {
  const inst = masmorras.get(partyId); if (!inst) return;
  const zn = ZONAS_SRV[inst.poi.region];
  const membros = [...(grupos.get(partyId) || [])];
  const nivelMedio = membros.length ? clamp(Math.round(membros.reduce((a, j) => a + j.level, 0) / membros.length), 1, 1000) : zn.lvlMin;
  const nivelOnda = clamp(Math.round((nivelMedio + (inst.poi.level || nivelMedio)) / 2), 1, 1000); // nivel do local pesa, igual ao solo
  const qtd = 3 + inst.wave + membros.length;
  for (let i = 0; i < qtd; i++) {
    const a = i / qtd * Math.PI * 2;
    const type = zn.enemies[Math.floor(Math.random() * zn.enemies.length)];
    const raioOnda = 7 + (i % 3); /* 7..9 do centro: dentro do muro (12,9) do cliente */
    const e = criarInimigo(type, inst.poi.x + Math.sin(a) * raioOnda, inst.poi.z + Math.cos(a) * raioOnda,
      { region: inst.poi.region, level: clamp(nivelOnda + inst.wave, 1, 1000), elite: inst.wave === inst.total && i === 0 });
    e.inst = partyId; e.instHome = { x: inst.poi.x, z: inst.poi.z, r: 11.5 };
    e.homeX = inst.poi.x; e.homeZ = inst.poi.z;
    e.aggro = false; e.aggroEm = Date.now() + 2500; /* graca: nao nasce batendo */
    if (inst.wave === inst.total && i === 0) { e.name = 'GUARDIÃO DA MASMORRA'; e.hp = e.maxHp = Math.round(e.maxHp * (2 + membros.length)); }
  }
  for (const j of membros) enviar(j.socket, 'dungeon', { kind: 'wave', wave: inst.wave, total: inst.total });
}
function dungeonIniciar(eu, d) {
  if (!eu.partyId || !(grupos.get(eu.partyId) || new Set()).size)
    return enviar(eu.socket, 'error', { message: 'Forme um grupo primeiro (código de grupo ou convite).' });
  if (masmorras.has(eu.partyId)) { /* rejoin: teleporte falhou/clicou de novo -> manda todos de novo, sem erro */
    const inst0 = masmorras.get(eu.partyId), membros0 = [...grupos.get(eu.partyId)];
    instanciaEntrar(membros0, { kind: 'masmorra', id: inst0.poiId, x: inst0.poi.x, z: inst0.poi.z, entradaDz: 8.5 });
    membros0.forEach(j => enviar(j.socket, 'dungeon', { kind: 'start', name: inst0.poi.name, poiId: inst0.poiId,
      level: inst0.poi.level, total: inst0.total, wave: inst0.wave, rejoin: 1,
      x: inst0.poi.x, z: inst0.poi.z, entrance: { x: j.x, z: j.z },
      arena: { x: inst0.poi.x, z: inst0.poi.z, r: 12.9, name: inst0.poi.name } }));
    return;
  }
  const poiId = String(d.poiId || '');
  const poi = POIS_SRV[poiId];
  if (!poi) return enviar(eu.socket, 'error', { message: 'Masmorra desconhecida. Atualize o jogo e tente de novo.' });
  if (poi.type !== 'masmorra' && poi.type !== 'caverna')
    return enviar(eu.socket, 'error', { message: poi.name + ' não é masmorra em grupo (é ' + poi.type + '). Escolha uma masmorra ou caverna.' });
  const membros = [...grupos.get(eu.partyId)];
  const total = poi.rooms || 4;
  masmorras.set(eu.partyId, { poi, poiId, wave: 1, total, downed: {} });
  instanciaEntrar(membros, { kind: 'masmorra', id: poiId, x: poi.x, z: poi.z, entradaDz: 8.5 });
  membros.forEach(j => {
    /* x/z = CENTRO da arena (cliente monta arena/confinamento em x/z);
       posicao de entrada vai em entrance — antes z+10 deslocava a arena
       e a onda nascia fora dela (2026-12-23, Eduardo) */
    enviar(j.socket, 'dungeon', { kind: 'start', name: poi.name, poiId, level: poi.level, total, wave: 1,
      x: poi.x, z: poi.z, entrance: { x: j.x, z: j.z },
      arena: { x: poi.x, z: poi.z, r: 12.9, name: poi.name } });
  });
  dungeonOnda(eu.partyId);
  broadcast('chat', { from: 'Reinos', channel: 'geral', text: '🏰 Grupo de ' + eu.name + ' entrou em ' + poi.name + '!' }, eu.socket);
}
function dungeonTick() {
  for (const [partyId, inst] of [...masmorras]) {
    const membros = [...(grupos.get(partyId) || [])];
    if (!membros.length) {
      for (const e of [...inimigos.values()]) if (e.inst === partyId) inimigos.delete(e.id);
      masmorras.delete(partyId); continue;
    }
    // caidos: hp<=0 vira downed por 30s; todos caidos = falha
    let vivos = 0;
    for (const j of membros) {
      if (j.hp > 0) { vivos++; delete inst.downed[j.id]; }
      else if (!inst.downed[j.id]) {
        inst.downed[j.id] = Date.now() + 30000;
        for (const m of membros) enviar(m.socket, 'dungeon', { kind: 'downed', name: j.name });
      } else if (Date.now() > inst.downed[j.id]) {
        j.hp = Math.round(j.maxHp * 0.3); delete inst.downed[j.id]; vivos++;
        enviar(j.socket, 'dungeon', { kind: 'revived', name: j.name, self: 1 });
      }
    }
    if (!vivos) {
      for (const e of [...inimigos.values()]) if (e.inst === partyId) inimigos.delete(e.id);
      for (const m of membros) { instanciaSair(m); enviar(m.socket, 'dungeon', { kind: 'fail', message: 'O grupo inteiro caiu.' }); }
      masmorras.delete(partyId); continue;
    }
    let restantes = 0;
    for (const e of inimigos.values()) if (e.inst === partyId) restantes++;
    if (restantes === 0) {
      if (inst.wave >= inst.total) {
        for (const m of membros) {
          const premio = 300 + Math.round(((inst.poi.level || m.level) + m.level) / 2) * 20;
          const am = authDe(m); am.ouro = clamp(am.ouro + premio, 0, 999999999);
          instanciaSair(m);
          enviar(m.socket, 'dungeon', { kind: 'complete', gold: premio, gems: 8 });
        }
        salvar();
        masmorras.delete(partyId);
      } else { inst.wave++; dungeonOnda(partyId); }
    }
  }
}
/* TORRE EM GRUPO (2026-12-23): antes nao havia mensagem de torre no
   servidor — grupo apertava e caia no nada. Agora todos vao p/ a
   porta da torre certa, instancia segura, mob de fora nao ataca. */
function encerrarMasmorraGrupo(partyId) {
  if (!partyId || !masmorras.has(partyId)) return;
  for (const e of [...inimigos.values()]) if (e.inst === partyId && !e.raidId) inimigos.delete(e.id);
  masmorras.delete(partyId);
}
function torreIniciar(eu, d) {
  const torreId = String(d.towerId || d.torreId || d.id || '');
  const torre = TORRES_SRV[torreId];
  if (!torre) return enviar(eu.socket, 'error', { message: 'Torre desconhecida. Atualize o jogo e tente de novo.' });
  const membros = eu.partyId ? [...(grupos.get(eu.partyId) || [])].filter(j => j.id) : [eu];
  encerrarMasmorraGrupo(eu.partyId);
  instanciaEntrar(membros, { kind: 'torre', id: torreId, x: torre.x, z: torre.z, entradaDz: 8.5 });
  membros.forEach(j => enviar(j.socket, 'tower', { kind: 'start', towerId: torreId, name: torre.name,
    level: torre.level, floors: torre.floors, x: torre.x, z: torre.z, entrance: { x: j.x, z: j.z },
    arena: { x: torre.x, z: torre.z, r: 12.9, name: torre.name } }));
  broadcast('chat', { from: 'Reinos', channel: 'geral', text: '🏯 Grupo de ' + eu.name + ' entrou em ' + torre.name + '!' }, eu.socket);
}
function dungeonReviver(eu) {
  const inst = eu.partyId && masmorras.get(eu.partyId);
  if (!inst) return enviar(eu.socket, 'error', { message: 'Nenhuma masmorra em grupo ativa.' });
  for (const j of grupos.get(eu.partyId) || []) {
    if (j !== eu && inst.downed[j.id] && Math.hypot(j.x - eu.x, j.z - eu.z) < 7) {
      j.hp = Math.round(j.maxHp * 0.5); delete inst.downed[j.id];
      for (const m of grupos.get(eu.partyId)) enviar(m.socket, 'dungeon', { kind: 'revived', name: j.name, self: m === j ? 1 : 0 });
      return;
    }
  }
  enviar(eu.socket, 'error', { message: 'Nenhum aliado caído perto de você.' });
}
/* ---- 6: chefe mundial semanal (sabado 19h) ---- */
let chefeSemanal = null, chefeSemanalSemana = '';
function proximoSabado19() {
  const agora = new Date(); const alvo = new Date(agora);
  alvo.setHours(19, 0, 0, 0);
  let dias = (6 - agora.getDay() + 7) % 7;
  if (dias === 0 && agora >= alvo) dias = 7;
  alvo.setDate(alvo.getDate() + dias);
  return alvo.getTime();
}
function chefeSemanalTick() {
  const agora = new Date();
  const ativo = agora.getDay() === 6 && agora.getHours() === 19;
  if (ativo && chefeSemanalSemana !== semanaAtual()) {
    chefeSemanalSemana = semanaAtual();
    const js = jogadoresOnline();
    const nivel = js.length ? clamp(Math.round(js.reduce((a, j) => a + j.level, 0) / js.length) + 5, 15, 1000) : 30;
    chefeSemanal = criarInimigo(nivel >= 45 ? 'golem' : 'orc', 0, 104,
      { region: 0, level: nivel, elite: true, evento: true, name: '👑 CHEFE MUNDIAL SEMANAL' });
    chefeSemanal.hp = chefeSemanal.maxHp = Math.round(chefeSemanal.maxHp * (6 + js.length * 2));
    chefeSemanal.semanal = true; chefeSemanal.participantes = new Set();
    broadcast('weekly_boss', { active: 1, nextAt: proximoSabado19() });
    broadcast('chat', { from: 'Reinos', channel: 'geral', text: '👑 CHEFE MUNDIAL SEMANAL surgiu ao sul da vila! Todos juntos!' });
  }
  if (!ativo && chefeSemanal) { inimigos.delete(chefeSemanal.id); chefeSemanal = null; }
}
/* ---- 19/20: guilda completa + temporada ---- */
function guildInfoEnviar(eu) {
  if (!eu.guild) return enviar(eu.socket, 'guild_info', { name: null, level: 0, xp: 0, xpNext: 0, emblema: null, emblem: null, motd: '', members: [], mural: [], quest: { kills: 0, goal: 300, done: 0 }, ranking: [] });
  guildaMembroTocar(eu);
  const g = guildaExtra(eu.guild);
  const st = estadoGuilda(eu.guild);
  const ranking = st.members.map(m => { const sr = statsRank[m.id] || {};
    return { ...m, power: sr.power || 0 }; }).sort((a, b) => (b.contribXp - a.contribXp) || (b.power - a.power));
  enviar(eu.socket, 'guild_info', { ...st, mural: g.mural.slice(-12), ranking: ranking.slice(0, 15) });
}
function guildaMotd(eu, d) {
  if (!eu.guild) return enviar(eu.socket, 'error', { message: 'Você não está em uma guilda.' });
  const g = guildaExtra(eu.guild);
  if (!['fundador', 'oficial'].includes(guildaCargo(g, eu.id)))
    return enviar(eu.socket, 'error', { message: 'Só fundador/oficial muda o recado da guilda.' });
  g.motd = cleanText(d.motd != null ? d.motd : d.text, 120);
  salvar(); avisarGuilda(eu.guild);
}
function guildaCargoMudar(eu, d) {
  if (!eu.guild) return enviar(eu.socket, 'error', { message: 'Você não está em uma guilda.' });
  const g = guildaExtra(eu.guild);
  if (guildaCargo(g, eu.id) !== 'fundador')
    return enviar(eu.socket, 'error', { message: 'Só o fundador muda cargos da guilda.' });
  const alvo = acharOnline(d.targetName);
  const alvoId = alvo && alvo.guild === eu.guild ? alvo.id
    : Object.keys(g.contrib).find(id => (g.contrib[id].name || '').toLowerCase() === String(d.targetName || '').toLowerCase());
  if (!alvoId || alvoId === eu.id) return enviar(eu.socket, 'error', { message: 'Membro não encontrado na guilda.' });
  const role = d.role === 'oficial' ? 'oficial' : 'membro';
  if (!g.contrib[alvoId]) g.contrib[alvoId] = { xp: 0, kills: 0, bosses: 0, joinedAt: Date.now() };
  g.contrib[alvoId].role = role;
  salvar(); avisarGuilda(eu.guild);
}
function guildMuralPostar(eu, d) {
  if (!eu.guild) return enviar(eu.socket, 'error', { message: 'Você não está em uma guilda.' });
  const agora = Date.now();
  if (agora - (eu.ultimoMural || 0) < 5000) return;
  eu.ultimoMural = agora;
  const bruto = cleanText(d.text, 120);
  if (!bruto) return;
  const text = moderarChat(bruto);
  if (text === null) return enviar(eu.socket, 'error', { message: 'Links e telefones não passam no mural.' });
  const g = guildaExtra(eu.guild);
  g.mural.push({ from: eu.name, text, at: agora });
  if (g.mural.length > 40) g.mural = g.mural.slice(-40);
  salvar();
  for (const j of clientes.values()) if (j.id && j.guild === eu.guild) guildInfoEnviar(j);
}
function seasonEnviar(eu) {
  const s = seasonAtual();
  const regs = temporada[s] || {};
  const list = Object.values(regs).sort((a, b) => b.points - a.points).slice(0, 20);
  const fim = new Date(); fim.setMonth(fim.getMonth() + 1, 1); fim.setHours(0, 0, 0, 0);
  enviar(eu.socket, 'season', { season: s, endsInDays: Math.max(1, Math.ceil((fim - Date.now()) / 86400000)), list });
}
/* ---- 27: convite de amigo ---- */
function conviteAmigo(eu, d) {
  const codigo = String(d.code || '').toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 6);
  if (codigo.length < 6) return enviar(eu.socket, 'invite_info', { ok: 0, message: 'Código inválido.' });
  // registra o codigo do proprio jogador quando ele manda o dele via stats? fluxo:
  // quem convida registra ao conectar (hello com inviteCode); aqui valida o uso.
  const reg = convitesAmigo[codigo];
  if (!reg) return enviar(eu.socket, 'invite_info', { ok: 0, message: 'Código não encontrado. Peça pro amigo conectar uma vez p/ registrar.' });
  if (reg.donoId === eu.id) return enviar(eu.socket, 'invite_info', { ok: 0, message: 'Esse é o seu próprio código.' });
  if (reg.usados.includes(eu.id)) return enviar(eu.socket, 'invite_info', { ok: 0, message: 'Você já usou um convite.' });
  if (Object.values(convitesAmigo).some(r => r.usados.includes(eu.id)))
    return enviar(eu.socket, 'invite_info', { ok: 0, message: 'Você já entrou por um convite.' });
  reg.usados.push(eu.id);
  eu.convidadoPor = codigo;
  salvar();
  enviar(eu.socket, 'invite_info', { ok: 1, code: codigo, message: 'Convite de ' + reg.donoNome + ' aceito! Chegue ao nível 5 p/ os dois ganharem.' });
  if (eu.level >= 5) conviteRecompensa(eu);
}
function conviteRecompensa(eu) {
  const codigo = eu.convidadoPor;
  if (!codigo || eu.convitePago) return;
  const reg = convitesAmigo[codigo]; if (!reg) return;
  eu.convitePago = true;
  enviar(eu.socket, 'event', { kind: 'invite_reward' });
  for (const j of clientes.values()) if (j.id === reg.donoId) enviar(j.socket, 'event', { kind: 'invite_reward' });
  salvar();
}
/* ---- 30: telemetria anonima agregada ---- */
function telemetriaRegistrar(eu, d) {
  const kind = ['morte', 'chefao', 'masmorra'].includes(d.kind) ? d.kind : null;
  if (!kind) return;
  const chave = kind + ':' + clamp(Math.floor(+d.region) || 0, 0, 7);
  telemetria[chave] = (telemetria[chave] || 0) + 1;
}
/* ---- 31: nuvem versionada ---- */
function nuvemVersoesEnviar(eu) {
  const lista = (nuvemVersoes[chaveNuvem(eu)] || []).map(v => ({ savedAt: v.savedAt, level: v.level, cls: v.cls }));
  enviar(eu.socket, 'cloud_versions', { list: lista });
}
function nuvemRestaurar(eu, d) {
  const lista = nuvemVersoes[chaveNuvem(eu)] || [];
  const v = lista[clamp(Math.floor(+d.index) || 0, 0, lista.length - 1)];
  if (!v) return enviar(eu.socket, 'error', { message: 'Versão não encontrada.' });
  enviar(eu.socket, 'cloud_save', { save: v.save, savedAt: v.savedAt, level: v.level, cls: v.cls });
}
/* ---- 22: reconexao suave (graca) ---- */
const sessoesGraca = new Map(); // characterId -> {partyId, guild, x, z, ate}
setInterval(() => { dungeonTick(); chefeSemanalTick(); }, 1000);


/* =====================================================================
   MERCADO ENTRE JOGADORES (2026-12-22) — servidor autoritativo.
   O servidor guarda anuncios, carteira de ouro do mercado e entregas.
   Compra/venda/cancelamento sao atomicos (Node 1 thread: conferir e
   gravar no mesmo passo) e idempotentes por opId (repetir a mesma
   operacao nao duplica item nem ouro). Item sai do anuncio e vira
   ENTREGA do comprador; so some do servidor quando o cliente confirma
   que guardou na mochila (claim -> confirm). Taxa de 5% queimada.
   Limite honesto: o loot solo nasce no cliente, entao o servidor valida
   plausibilidade (slot/raridade/stats/poder x ilvl/preco), mas nao tem
   como provar a origem de um item plausivel — igual ao save local hoje.
   ===================================================================== */
const MKT_TAXA = 0.05, MKT_MAX_ANUNCIOS = 8, MKT_EXPIRA_MS = 7 * 24 * 3600 * 1000;
const MKT_SLOTS = ['arma', 'armadura', 'botas', 'amuleto'];
const MKT_STAT_CAPS = { dmg: 3, hp: 5000, speed: 1, crit: 1, armor: .9, regen: 50, cd: .9,
  lifesteal: .5, hpPct: 1, critDmg: 3, energy: 2, skillDmg: 2, ultDmg: 2 };
const MKT_SETS = ['vale', 'presa', 'caldeira', 'santuario'];
const MKT_UNIQUES = { lamina_amanhecer: 'arma', presa_rainha: 'arma', egide_groth: 'armadura',
  manto_forja: 'armadura', passos_vento: 'botas', grevas_nevasca: 'botas',
  coracao_guardiao: 'amuleto', olho_vazio: 'amuleto', machado_groth: 'arma',
  uivo_presa: 'amuleto', couraca_forja: 'armadura', lamina_cristal: 'arma' };
function mktCarteira(charId) {
  if (!mercado.carteiras[charId])
    mercado.carteiras[charId] = { ouro: 0, entregas: [], ops: {} };
  const c = mercado.carteiras[charId];
  if (!Array.isArray(c.entregas)) c.entregas = [];
  if (!c.ops || typeof c.ops !== 'object') c.ops = {};
  c.ouro = clamp(Math.floor(+c.ouro) || 0, 0, 999999999);
  return c;
}
function mktPoder(stats) {
  return Math.round((stats.dmg || 0) * 420 + (stats.hp || 0) * 1.15 + (stats.speed || 0) * 520 +
    (stats.crit || 0) * 430 + (stats.armor || 0) * 460 + (stats.regen || 0) * 16 +
    (stats.cd || 0) * 300 + (stats.lifesteal || 0) * 900 + (stats.hpPct || 0) * 380 +
    (stats.critDmg || 0) * 160 + (stats.energy || 0) * 180 + (stats.skillDmg || 0) * 260 +
    (stats.ultDmg || 0) * 260);
}
function mktValidarItem(bruto, nivelVendedor) {
  if (!bruto || typeof bruto !== 'object' || Array.isArray(bruto)) return null;
  if (!MKT_SLOTS.includes(bruto.slot)) return null;
  const rarity = clamp(Math.floor(+bruto.rarity) || 0, 0, 4);
  const ilvl = clamp(Math.floor(+bruto.ilvl) || 1, 1, 1000);
  // item muito acima do nivel de quem anuncia: nao passa (anti-fabricacao grosseira)
  if (ilvl > 200 + (nivelVendedor || 1) * 3) return null;
  const stats = {};
  for (const k of Object.keys(MKT_STAT_CAPS)) {
    const v = +((bruto.stats || {})[k]);
    if (Number.isFinite(v) && v > 0) stats[k] = Math.min(v, MKT_STAT_CAPS[k]);
  }
  if (!Object.keys(stats).length) return null;
  const power = mktPoder(stats);
  // teto de poder plausivel p/ o ilvl/raridade (item fabricado no maximo nao passa)
  const tetoPoder = 900 + ilvl * 14 * (1 + rarity * .35);
  if (power > tetoPoder) return null;
  const item = { slot: bruto.slot, rarity, ilvl, stats, power,
    name: cleanText(bruto.name, 56) || bruto.slot,
    forge: clamp(Math.floor(+bruto.forge) || 0, 0, 10) };
  if (MKT_SETS.includes(bruto.setId) && rarity >= 2) item.setId = bruto.setId;
  if (MKT_UNIQUES[bruto.unique] === bruto.slot && rarity >= 3) item.unique = bruto.unique;
  if (Array.isArray(bruto.affixes))
    item.affixes = bruto.affixes.slice(0, 4).map(a => cleanText(a, 28)).filter(Boolean);
  const enc = bruto.enchant;
  if (enc && typeof enc === 'object' && MKT_STAT_CAPS[enc.key] !== undefined) {
    const val = clamp(+enc.value || 0, 0, MKT_STAT_CAPS[enc.key]);
    if (val > 0) item.enchant = { key: enc.key, value: val,
      level: clamp(Math.floor(+enc.level) || 1, 1, 5) };
  }
  item.value = Math.round(14 + power * .55 + rarity * 26 + (item.unique ? 160 : 0) + (item.setId ? 40 : 0));
  return item;
}
function mktPrecoOk(item, preco) {
  const min = Math.max(10, Math.floor(item.value * .25));
  const max = Math.min(5000000, Math.max(2000, item.value * 15));
  return Number.isFinite(preco) && preco >= min && preco <= max;
}
function mktExpirar() {
  const agora = Date.now(); let mudou = false;
  for (const [id, a] of Object.entries(mercado.anuncios)) {
    if (a.expiraEm && a.expiraEm < agora) {
      delete mercado.anuncios[id];
      const cart = mktCarteira(a.vendedorId);
      cart.entregas.push({ id: 'ent-' + (++mercado.seq), kind: 'expirado',
        item: a.item, from: 'Mercado', at: agora, status: 'pendente' });
      mudou = true;
    }
  }
  if (mudou) { salvar(); broadcast('market_update', {}); }
}
setInterval(mktExpirar, 60000);
function mktEstado(eu, extra) {
  mktExpirar();
  const cart = mktCarteira(eu.id);
  const anuncios = Object.values(mercado.anuncios)
    .sort((a, b) => b.at - a.at).slice(0, 80)
    .map(a => ({ id: a.id, seller: a.vendedorNome, sellerLevel: a.vendedorNivel,
      price: a.preco, at: a.at, mine: a.vendedorId === eu.id ? 1 : 0, item: a.item }));
  const medias = {};
  for (const a of Object.values(mercado.anuncios)) {
    const r = clamp(Math.floor(+a.item.rarity) || 0, 0, 4);
    if (!medias[r]) medias[r] = { rarity: r, n: 0, sum: 0, min: a.preco, max: a.preco };
    medias[r].n++; medias[r].sum += a.preco;
    medias[r].min = Math.min(medias[r].min, a.preco); medias[r].max = Math.max(medias[r].max, a.preco);
  }
  const averages = Object.values(medias).map(m => ({ rarity: m.rarity, n: m.n,
    avg: Math.round(m.sum / m.n), min: m.min, max: m.max })).sort((a, b) => a.rarity - b.rarity);
  return Object.assign({ wallet: cart.ouro, serverGold: authDe(eu).ouro, taxa: MKT_TAXA, listings: anuncios, averages,
    deliveries: cart.entregas.map(e => ({ id: e.id, kind: e.kind, from: e.from,
      at: e.at, item: e.item })) }, extra || {});
}
function mktEnviarEstado(eu, extra) { enviar(eu.socket, 'market_state', mktEstado(eu, extra)); }
function mktOpId(d) {
  return typeof d.opId === 'string' && /^[a-zA-Z0-9-]{6,64}$/.test(d.opId) ? d.opId : null;
}
function mktGravarOp(cart, opId, resultado) {
  if (!opId) return;
  cart.ops[opId] = Object.assign({ at: Date.now() }, resultado);
  const chaves = Object.keys(cart.ops);
  if (chaves.length > 60) chaves.sort((a, b) => cart.ops[a].at - cart.ops[b].at)
    .slice(0, chaves.length - 60).forEach(k => delete cart.ops[k]);
}
function mktRate(eu) {
  const agora = Date.now();
  if (agora - (eu.ultimoMercado || 0) < 350) return false;
  eu.ultimoMercado = agora; return true;
}
function mercadoTratar(eu, tipo, d) {
  const cart = mktCarteira(eu.id);
  if (tipo === 'market_list' || tipo === 'market_sync') {
    const pedidos = Array.isArray(d.opIds) ? d.opIds.slice(0, 10) : [];
    const opResults = {};
    pedidos.forEach(id => { if (typeof id === 'string' && cart.ops[id]) opResults[id] = cart.ops[id]; });
    mktEnviarEstado(eu, { opResults });
    return;
  }
  // claim/confirm nao entram no rate-limit (recolher entrega nunca trava)
  if (!['market_claim', 'market_confirm'].includes(tipo) && !mktRate(eu))
    return enviar(eu.socket, 'error', { message: 'Mercado: espere um instante e tente de novo.' });
  const opId = mktOpId(d);
  if (opId && cart.ops[opId]) { // repeticao da mesma operacao: devolve o resultado, nao refaz
    mktEnviarEstado(eu, { opResults: { [opId]: cart.ops[opId] } });
    return;
  }
  const falhar = (msg) => {
    if (opId) mktGravarOp(cart, opId, { ok: 0, kind: tipo, message: msg });
    salvar();
    mktEnviarEstado(eu, opId ? { opResults: { [opId]: cart.ops[opId] } } : {});
    enviar(eu.socket, 'error', { message: msg });
  };
  if (tipo === 'market_deposit' || tipo === 'market_withdraw') {
    const valor = Math.floor(+d.amount);
    if (!Number.isFinite(valor) || valor < 1 || valor > 10000000)
      return falhar('Mercado: valor inválido (1 a 10.000.000 de ouro).');
    if (tipo === 'market_deposit') {
      // deposito sai do ouro que o SERVIDOR viu voce ganhar online
      const a = authDe(eu);
      if (valor > a.ouro)
        return falhar('Mercado: depósito recusado — seu saldo de ouro do servidor é ' + a.ouro +
          ' (ouro ganho online). Cace monstros online p/ aumentar.');
      if (cart.ouro + valor > 999999999) return falhar('Mercado: carteira cheia.');
      a.ouro -= valor;
      cart.ouro += valor;
    } else {
      if (cart.ouro < valor) return falhar('Mercado: carteira sem ouro suficiente (' + cart.ouro + ').');
      cart.ouro -= valor;
      const a = authDe(eu);
      a.ouro = clamp(a.ouro + valor, 0, 999999999);
    }
    if (opId) mktGravarOp(cart, opId, { ok: 1, kind: tipo, amount: valor });
    salvar(); mktEnviarEstado(eu, opId ? { opResults: { [opId]: cart.ops[opId] } } : {});
    return;
  }
  if (tipo === 'market_create') {
    const meus = Object.values(mercado.anuncios).filter(a => a.vendedorId === eu.id).length;
    if (meus >= MKT_MAX_ANUNCIOS) return falhar('Mercado: máximo de ' + MKT_MAX_ANUNCIOS + ' anúncios ativos. Cancele um antes.');
    const item = mktValidarItem(d.item, eu.level);
    if (!item) return falhar('Mercado: item recusado na validação do servidor.');
    const preco = Math.floor(+d.price);
    if (!mktPrecoOk(item, preco))
      return falhar('Mercado: preço fora da faixa aceita p/ esse item (valor de referência ' + item.value + ' ouro).');
    const id = 'an-' + (++mercado.seq) + '-' + crypto.randomUUID().slice(0, 8);
    mercado.anuncios[id] = { id, vendedorId: eu.id, vendedorNome: eu.name,
      vendedorNivel: eu.level, item, preco, at: Date.now(), expiraEm: Date.now() + MKT_EXPIRA_MS };
    if (opId) mktGravarOp(cart, opId, { ok: 1, kind: tipo, listingId: id, amount: preco });
    salvar(); mktEnviarEstado(eu, opId ? { opResults: { [opId]: cart.ops[opId] } } : {});
    broadcast('market_update', {}, eu.socket);
    return;
  }
  if (tipo === 'market_cancel') {
    const a = mercado.anuncios[String(d.listingId || '')];
    if (!a) return falhar('Mercado: anúncio não existe mais.');
    if (a.vendedorId !== eu.id) return falhar('Mercado: esse anúncio não é seu.');
    if (cart.entregas.length >= 24) return falhar('Mercado: recolha suas entregas antes de cancelar.');
    delete mercado.anuncios[a.id];
    cart.entregas.push({ id: 'ent-' + (++mercado.seq), kind: 'cancelamento',
      item: a.item, from: 'Mercado', at: Date.now(), status: 'pendente' });
    if (opId) mktGravarOp(cart, opId, { ok: 1, kind: tipo, listingId: a.id });
    salvar(); mktEnviarEstado(eu, opId ? { opResults: { [opId]: cart.ops[opId] } } : {});
    broadcast('market_update', {}, eu.socket);
    return;
  }
  if (tipo === 'market_buy') {
    const a = mercado.anuncios[String(d.listingId || '')];
    if (!a) return falhar('Mercado: esse item já foi vendido ou retirado.');
    if (a.vendedorId === eu.id) return falhar('Mercado: você não pode comprar o próprio anúncio.');
    if (cart.ouro < a.preco)
      return falhar('Mercado: deposite ouro na carteira antes (você tem ' + cart.ouro + ', custa ' + a.preco + ').');
    if (cart.entregas.length >= 24) return falhar('Mercado: recolha suas entregas antes de comprar.');
    // atomico: sai do anuncio, debita comprador, credita vendedor (menos taxa), vira entrega
    delete mercado.anuncios[a.id];
    cart.ouro -= a.preco;
    const cartVendedor = mktCarteira(a.vendedorId);
    const liquido = Math.floor(a.preco * (1 - MKT_TAXA));
    cartVendedor.ouro = clamp(cartVendedor.ouro + liquido, 0, 999999999);
    cart.entregas.push({ id: 'ent-' + (++mercado.seq), kind: 'compra',
      item: a.item, from: a.vendedorNome, at: Date.now(), status: 'pendente' });
    if (opId) mktGravarOp(cart, opId, { ok: 1, kind: tipo, listingId: a.id, amount: a.preco });
    salvar(); mktEnviarEstado(eu, opId ? { opResults: { [opId]: cart.ops[opId] } } : {});
    for (const j of clientes.values())
      if (j.id === a.vendedorId) {
        enviar(j.socket, 'chat', { from: 'Mercado', channel: 'geral',
          text: '🏪 Seu item "' + a.item.name + '" vendeu por ' + a.preco + ' ouro (líquido ' + liquido + ' na carteira).' });
        mktEnviarEstado(j);
      }
    broadcast('market_update', {}, eu.socket);
    return;
  }
  if (tipo === 'market_claim') {
    const ent = cart.entregas.find(e => e.id === String(d.deliveryId || ''));
    if (!ent) return enviar(eu.socket, 'error', { message: 'Mercado: entrega não encontrada.' });
    ent.status = 'entregando'; salvar();
    enviar(eu.socket, 'market_delivery', { delivery: { id: ent.id, kind: ent.kind,
      from: ent.from, item: ent.item } });
    return;
  }
  if (tipo === 'market_confirm') {
    const antes = cart.entregas.length;
    cart.entregas = cart.entregas.filter(e => e.id !== String(d.deliveryId || ''));
    if (cart.entregas.length !== antes) salvar();
    mktEnviarEstado(eu);
    return;
  }
}


/* =====================================================================
   AMIGOS + CONVITE POR LINK (2026-12-22)
   Amizade e mutua e persistente (charId). Link de grupo: codigo de 8
   letras valido por 24h; o grupo sobrevive vazio enquanto o link vale
   e o dono volta p/ ele ao reconectar. Quem abre o link entra direto.
   ===================================================================== */
const linksGrupo = new Map(); // codigo -> {partyId, donoId, ate}
function amigoLista(eu) {
  const lista = (amigos[eu.id] || []).map(a => {
    const online = [...clientes.values()].find(j => j.id === a.id);
    const salvo = salvos[a.id] || {};
    return { id: a.id, name: online ? online.name : (a.name || salvo.name || '?'),
      level: online ? online.level : (salvo.level || 1),
      cls: online ? online.cls : (salvo.cls || 'guerreiro'),
      guild: online ? (online.guild || '') : (salvo.guild || ''),
      online: online ? 1 : 0, status: online ? (online.status || 'online') : 'ausente',
      regionName: online ? ['Vale Lúmen', 'Picos Gélidos', 'Caldeira', 'Santuário Roxo',
        'Bosque Umbral', 'Dunas de Ouro', 'Abismo Glacial', 'Céu Partido'][regiaoSrv(online.x, online.z)] : '' };
  }).sort((a, b) => (b.online - a.online) || (b.level - a.level));
  enviar(eu.socket, 'friends', { list: lista });
}
function acharCharPorNome(nome) {
  const chave = String(nome || '').toLowerCase();
  const online = porNome.get(chave);
  if (online) return { id: online.id, name: online.name };
  for (const [id, s] of Object.entries(salvos))
    if (s && typeof s.name === 'string' && s.name.toLowerCase() === chave)
      return { id, name: s.name };
  return null;
}
function amigoAdicionar(eu, d) {
  const alvo = acharCharPorNome(cleanName(d.targetName) || '');
  if (!alvo) return enviar(eu.socket, 'error',
    { message: 'Amigo não encontrado. Ele precisa ter entrado online ao menos uma vez com esse nome.' });
  if (alvo.id === eu.id) return enviar(eu.socket, 'error', { message: 'Você já é seu melhor amigo 😄' });
  if (!amigos[eu.id]) amigos[eu.id] = [];
  if (!amigos[alvo.id]) amigos[alvo.id] = [];
  if (amigos[eu.id].some(a => a.id === alvo.id))
    return enviar(eu.socket, 'error', { message: alvo.name + ' já está na sua lista de amigos.' });
  if (amigos[eu.id].length >= 60 || amigos[alvo.id].length >= 60)
    return enviar(eu.socket, 'error', { message: 'Lista de amigos cheia (máx. 60).' });
  amigos[eu.id].push({ id: alvo.id, name: alvo.name, at: Date.now() });
  amigos[alvo.id].push({ id: eu.id, name: eu.name, at: Date.now() });
  salvar();
  enviar(eu.socket, 'chat', { from: 'Reinos', channel: 'geral',
    text: '👥 ' + alvo.name + ' agora é seu amigo nos Reinos!' });
  amigoLista(eu);
  for (const j of clientes.values()) if (j.id === alvo.id) {
    enviar(j.socket, 'chat', { from: 'Reinos', channel: 'geral',
      text: '👥 ' + eu.name + ' adicionou você como amigo!' });
    amigoLista(j);
  }
}
function amigoRemover(eu, d) {
  const alvo = acharCharPorNome(cleanName(d.targetName) || '');
  if (!alvo) return enviar(eu.socket, 'error', { message: 'Amigo não encontrado.' });
  amigos[eu.id] = (amigos[eu.id] || []).filter(a => a.id !== alvo.id);
  amigos[alvo.id] = (amigos[alvo.id] || []).filter(a => a.id !== eu.id);
  salvar();
  amigoLista(eu);
  for (const j of clientes.values()) if (j.id === alvo.id) amigoLista(j);
}
function linkGrupoCriar(eu) {
  if (!eu.partyId) {
    eu.partyId = 'party-' + crypto.randomUUID().slice(0, 8);
    grupos.set(eu.partyId, new Set([eu]));
  }
  // reaproveita link valido do mesmo grupo
  for (const [codigo, reg] of linksGrupo)
    if (reg.partyId === eu.partyId && reg.ate > Date.now())
      return enviar(eu.socket, 'party_link', { code: codigo, expiresH: 24 });
  let codigo = '';
  const letras = 'ABCDEFGHJKMNPQRSTUVWXYZ23456789';
  do { codigo = Array.from({ length: 8 }, () => letras[Math.floor(Math.random() * letras.length)]).join(''); }
  while (linksGrupo.has(codigo) || codigosGrupo.has(codigo));
  linksGrupo.set(codigo, { partyId: eu.partyId, donoId: eu.id, ate: Date.now() + 24 * 3600 * 1000 });
  avisarGrupo(eu.partyId);
  enviar(eu.socket, 'party_link', { code: codigo, expiresH: 24 });
}
function linkGrupoEntrar(eu, codigo) {
  const reg = linksGrupo.get(codigo);
  if (!reg || reg.ate < Date.now()) return false;
  let grupo = grupos.get(reg.partyId);
  if (!grupo) { grupo = new Set(); grupos.set(reg.partyId, grupo); }
  if (grupo.size >= PARTY_MAX && !grupo.has(eu)) {
    enviar(eu.socket, 'error', { message: 'Grupo do link cheio (máx. ' + PARTY_MAX + ').' });
    return true;
  }
  sairDoGrupo(eu);
  eu.partyId = reg.partyId;
  grupo.add(eu);
  avisarGrupo(eu.partyId);
  broadcast('chat', { from: 'Reinos', channel: 'geral',
    text: eu.name + ' entrou no grupo pelo link de convite.' }, eu.socket);
  enviar(eu.socket, 'chat', { from: 'Reinos', channel: 'geral',
    text: '👥 Você entrou no grupo do link! A vida dos aliados aparece na tela.' });
  return true;
}
setInterval(() => { // limpa links vencidos e grupos vazios sem link
  const agora = Date.now();
  for (const [codigo, reg] of linksGrupo) if (reg.ate < agora) linksGrupo.delete(codigo);
  for (const [pid, g] of grupos)
    if (!g.size && ![...linksGrupo.values()].some(r => r.partyId === pid && r.ate > agora))
      grupos.delete(pid);
}, 60000);



/* =====================================================================
   VOZ NO GRUPO (2026-12-22) — sinalizacao WebRTC pelo servidor.
   O servidor NAO carrega audio: so repassa oferta/resposta/ICE entre
   membros do MESMO grupo (privacidade: fora do grupo nao sinaliza).
   Audio vai direto entre os aparelhos (STUN publico no cliente).
   Limite honesto: algumas redes (NAT rigido) pedem servidor TURN,
   que costuma ser pago — nada foi ativado; nesses casos a voz pode
   nao conectar e o chat/grupo seguem normais.
   ===================================================================== */
function vozSinalizar(eu, d) {
  const kind = ['join', 'leave', 'offer', 'answer', 'ice', 'ping'].includes(d.kind) ? d.kind : null;
  if (!kind) return;
  if (!eu.partyId) return enviar(eu.socket, 'error',
    { message: 'Voz é só dentro do grupo: forme um grupo antes (convite ou link).' });
  const agora = Date.now();
  /* anti-flood SO p/ ICE (candidato vem em rajada e estourava o teto
     de 90/min, derrubando join/offer da 2a tentativa = "so conectando").
     join/leave/offer/answer nunca sao descartados por flood. */
  if (kind === 'ice') {
    eu.vozJanela = (eu.vozJanela || []).filter(t => agora - t < 60000);
    if (eu.vozJanela.length >= 400) return;
    eu.vozJanela.push(agora);
  }
  const grupo = grupos.get(eu.partyId) || new Set();
  if (kind === 'ping') { /* cliente confere se a sinalizacao vive e quem esta na voz */
    enviar(eu.socket, 'voice_signal', { kind: 'pong', fromId: eu.id,
      peers: [...grupo].filter(j => j !== eu && j.vozOn).map(j => ({ id: j.id, name: j.name, epoch: j.vozEpoch || 0 })) });
    return;
  }
  if (kind === 'join' || kind === 'leave') {
    const rejoin = kind === 'join' && eu.vozOn; /* 2a vez: forca renegociar do zero */
    eu.vozOn = kind === 'join';
    if (kind === 'join') eu.vozEpoch = (eu.vozEpoch || 0) + 1;
    const peers = [...grupo].filter(j => j !== eu && j.vozOn)
      .map(j => ({ id: j.id, name: j.name, epoch: j.vozEpoch || 0 }));
    if (kind === 'join') {
      /* fecha peer velho/morto no cliente antes de recriar (peer-leave
         -> voice_peers): sem isso ensurePeer devolve RTC morto e fica
         "conectando..." pra sempre */
      for (const p of peers) enviar(eu.socket, 'voice_signal',
        { kind: 'peer-leave', fromId: p.id, fromName: p.name, epoch: p.epoch });
      enviar(eu.socket, 'voice_peers', { peers, epoch: eu.vozEpoch, rejoin: rejoin ? 1 : 0 });
    }
    for (const j of grupo) if (j !== eu) {
      if (rejoin) enviar(j.socket, 'voice_signal', { kind: 'peer-leave', fromId: eu.id, fromName: eu.name, epoch: eu.vozEpoch });
      enviar(j.socket, 'voice_signal', { kind: kind === 'join' ? 'peer-join' : 'peer-leave',
        fromId: eu.id, fromName: eu.name, epoch: eu.vozEpoch || 0 });
    }
    return;
  }
  const alvo = [...grupo].find(j => j.id === String(d.toId || ''));
  if (!alvo || alvo === eu) return; // so dentro do grupo
  if (!alvo.vozOn) { /* alvo saiu da voz: avisa p/ fechar o peer em vez de esperar */
    enviar(eu.socket, 'voice_signal', { kind: 'peer-leave', fromId: alvo.id, fromName: alvo.name });
    return;
  }
  const msg = { kind, fromId: eu.id, fromName: eu.name };
  if (kind === 'offer' || kind === 'answer') {
    if (typeof d.sdp !== 'string' || d.sdp.length > 14000) return;
    msg.sdp = d.sdp;
  } else if (kind === 'ice') {
    if (typeof d.candidate !== 'string' || d.candidate.length > 2400) return;
    msg.candidate = d.candidate;
  }
  enviar(alvo.socket, 'voice_signal', msg);
}
function vozDesligar(eu) {
  if (!eu.vozOn) return;
  eu.vozOn = false;
  if (eu.partyId) for (const j of grupos.get(eu.partyId) || [])
    if (j !== eu) enviar(j.socket, 'voice_signal',
      { kind: 'peer-leave', fromId: eu.id, fromName: eu.name });
}


/* =====================================================================
   PROTOCOLOS NOVOS (2026-12-22, ordem do Eduardo: "atualiza o servidor")
   raid4 sincronizada, PvP ranqueado, recuperacao de senha por codigo,
   offline_sync, correio, bau de guilda c/ desafio, troca direta,
   espectador, visita a casa, arena fisica, presence, emblema.
   Tudo autoritativo no ouro do servidor (authDe().ouro): quem envia
   e debitado aqui; quem recebe e creditado aqui, uma unica vez.
   Persistencia no mesmo jogadores.json (campo extras2026).
   Limite honesto: disco do Render free e efemero — redeploy/reinicio
   pode zerar o arquivo; sem servico de e-mail configurado, o codigo
   de recuperacao NAO e enviado por e-mail (nada e fingido).
   ===================================================================== */
let extras2026 = { correio: { seq: 0, cartas: {} }, bauGuilda: {}, pvpRank: {} };
try {
  const bruto3 = JSON.parse(fs.readFileSync(SAVE_FILE, 'utf8')) || {};
  if (bruto3.extras2026 && typeof bruto3.extras2026 === 'object') {
    if (bruto3.extras2026.correio) extras2026.correio = {
      seq: Math.floor(+bruto3.extras2026.correio.seq) || 0,
      cartas: bruto3.extras2026.correio.cartas || {} };
    if (bruto3.extras2026.bauGuilda) extras2026.bauGuilda = bruto3.extras2026.bauGuilda;
    if (bruto3.extras2026.pvpRank) extras2026.pvpRank = bruto3.extras2026.pvpRank;
  }
} catch {}
salvar = function () {
  if (salvando) { salvarPendente = true; return; }
  salvando = true;
  const tmp = SAVE_FILE + '.tmp';
  fs.writeFile(tmp, JSON.stringify({ __v2: 1, chars: salvos, contas, nuvem, stats: statsRank,
    guildasExtra, temporada, convitesAmigo, telemetria, nuvemVersoes, mercado, amigos,
    autoridade, extras2026 }), (err) => {
    const fim = () => { salvando = false; if (salvarPendente) { salvarPendente = false; salvar(); } };
    if (!err) fs.rename(tmp, SAVE_FILE, fim); else fim();
  });
};
function onlinePorId(id) {
  for (const j of clientes.values()) if (j.id === id) return j;
  return null;
}
function debitarOuroServidor(eu, valor) {
  const a = authDe(eu);
  if (valor > a.ouro) return false;
  a.ouro -= valor;
  return true;
}
function creditarOuroServidor(charId, valor) {
  const fake = { id: charId };
  const a = authDe(fake);
  a.ouro = clamp(a.ouro + valor, 0, 999999999);
  const on = onlinePorId(charId);
  if (on) mktEnviarEstado(on);
  return a.ouro;
}

/* ---- presence / status ---- */
function presencaTratar(eu, d) {
  const st = ['online', 'ocupado', 'ausente'].includes(d.status) ? d.status : 'online';
  if (eu.status === st) return;
  eu.status = st;
  broadcast('presence', { name: eu.name, status: st }, eu.socket);
}

/* ---- recuperacao de senha por codigo (e-mail opcional) ---- */
const tentativasRecuperacao = new Map();
function recuperacaoSetup(eu, d) {
  if (!eu.contaUser)
    return enviar(eu.socket, 'account_recovery', { kind: 'setup', ok: 0,
      message: 'Entre ou crie sua conta primeiro — o código é da conta logada.' });
  const conta = contas[eu.contaUser];
  if (!conta) return enviar(eu.socket, 'account_recovery', { kind: 'setup', ok: 0, message: 'Conta não encontrada.' });
  const email = cleanText(d.email, 80).toLowerCase();
  if (email) {
    if (!/^[^@\s]+@[^@\s]+\.[^@\s]+$/.test(email))
      return enviar(eu.socket, 'account_recovery', { kind: 'setup', ok: 0, message: 'E-mail inválido.' });
    conta.email = email;
  }
  const letras = 'ABCDEFGHJKMNPQRSTUVWXYZ23456789';
  const bloco = () => Array.from({ length: 4 }, () => letras[crypto.randomInt(letras.length)]).join('');
  const code = bloco() + '-' + bloco() + '-' + bloco();
  conta.recoveryHash = hashToken(code.replace(/-/g, ''));
  conta.recoveryAt = Date.now();
  conta.recoveryTentativas = 0;
  salvar();
  enviar(eu.socket, 'account_recovery', { kind: 'setup', ok: 1, code,
    message: 'Guarde o código fora do jogo. Gerar outro invalida este.' });
}
function recuperacaoRequest(eu, d) {
  const user = normalizarUsuario(d.user);
  const email = cleanText(d.email, 80).toLowerCase();
  const conta = contas[user];
  // Sem servico de e-mail configurado no servidor: nao finge envio.
  if (!process.env.RECOVERY_EMAIL_WEBHOOK) {
    return enviar(eu.socket, 'account_recovery', { kind: 'request', ok: 0,
      message: 'Envio por e-mail não está configurado no servidor (grátis). Use o código de recuperação que você guardou.' });
  }
  if (!conta || !conta.email || conta.email !== email || !conta.recoveryHash) {
    // resposta generica: nao revela se conta/e-mail existem
    return enviar(eu.socket, 'account_recovery', { kind: 'request', ok: 1,
      message: 'Se o e-mail confere com a conta, o código foi enviado.' });
  }
  enviar(eu.socket, 'account_recovery', { kind: 'request', ok: 0,
    message: 'Use o código de recuperação guardado.' });
}
function recuperacaoReset(eu, d) {
  const user = normalizarUsuario(d.user);
  const code = String(d.code || '').toUpperCase().replace(/[^A-Z0-9]/g, '');
  const newPass = String(d.newPass || '');
  const chave = eu.ip + ':' + user, agora = Date.now();
  const tent = (tentativasRecuperacao.get(chave) || []).filter(t => agora - t < 10 * 60 * 1000);
  if (tent.length >= 8)
    return enviar(eu.socket, 'account_recovery', { kind: 'reset', ok: 0, message: 'Muitas tentativas. Espere 10 minutos.' });
  const conta = contas[user];
  if (newPass.length < 6 || newPass.length > 72)
    return enviar(eu.socket, 'account_recovery', { kind: 'reset', ok: 0, message: 'A nova senha precisa de 6 a 72 caracteres.' });
  let ok = false;
  if (conta && conta.recoveryHash && code.length >= 8) {
    const a = Buffer.from(conta.recoveryHash), b = Buffer.from(hashToken(code));
    ok = a.length === b.length && crypto.timingSafeEqual(a, b);
  }
  if (!ok) {
    tent.push(agora); tentativasRecuperacao.set(chave, tent);
    return enviar(eu.socket, 'account_recovery', { kind: 'reset', ok: 0, message: 'Usuário ou código não conferem.' });
  }
  tentativasRecuperacao.delete(chave);
  conta.salt = crypto.randomBytes(16).toString('hex');
  conta.hash = hashSenha(newPass, conta.salt);
  conta.recoveryHash = null;         // codigo usado nao vale mais
  conta.sessionHash = null; conta.sessionExp = 0;
  salvar();
  enviar(eu.socket, 'account_recovery', { kind: 'reset', ok: 1,
    message: 'Senha redefinida! Entre com a nova senha.' });
}

/* ---- PvP ranqueado ---- */
const filaRanked = []; // jogadores aguardando
function pvpRankDe(eu, ratingDeclarado) {
  let r = extras2026.pvpRank[eu.id];
  if (!r || typeof r !== 'object') {
    r = extras2026.pvpRank[eu.id] = {
      name: eu.name,
      rating: clamp(Math.floor(+ratingDeclarado) || 1000, 800, 1200), // semente com teto
      wins: 0, losses: 0, at: Date.now() };
  }
  r.name = eu.name;
  r.rating = clamp(Math.floor(+r.rating) || 1000, 100, 5000);
  r.wins = Math.max(0, Math.floor(+r.wins) || 0);
  r.losses = Math.max(0, Math.floor(+r.losses) || 0);
  return r;
}
function pvpRankedQueue(eu, d) {
  if (eu.pvp) return enviar(eu.socket, 'pvp_ranked', { kind: 'error', message: 'Termine o duelo atual antes da fila ranqueada.' });
  const r = pvpRankDe(eu, d.rating);
  if (!filaRanked.includes(eu)) filaRanked.push(eu);
  // pareia com o rating mais proximo da fila
  let melhor = null, melhorDif = 1e9;
  for (const outro of filaRanked) {
    if (outro === eu || outro.pvp) continue;
    const dif = Math.abs(pvpRankDe(outro).rating - r.rating);
    if (dif < melhorDif) { melhorDif = dif; melhor = outro; }
  }
  if (!melhor) {
    return enviar(eu.socket, 'pvp_ranked', { kind: 'queue', rating: r.rating,
      message: 'Na fila ranqueada… procurando oponente do seu nível.' });
  }
  filaRanked.splice(filaRanked.indexOf(eu), 1);
  filaRanked.splice(filaRanked.indexOf(melhor), 1);
  const hpDuelo = 1000;
  eu.pvp = { oppId: melhor.id, hp: hpDuelo, volta: { x: eu.x, z: eu.z }, ranked: true };
  melhor.pvp = { oppId: eu.id, hp: hpDuelo, volta: { x: melhor.x, z: melhor.z }, ranked: true };
  eu.x = ARENA.x - 4; eu.z = ARENA.z; melhor.x = ARENA.x + 4; melhor.z = ARENA.z;
  eu.ultimoSalto = melhor.ultimoSalto = Date.now();
  enviar(eu.socket, 'pvp_ranked', { kind: 'match', oppName: melhor.name, oppRating: pvpRankDe(melhor).rating, rating: r.rating });
  enviar(melhor.socket, 'pvp_ranked', { kind: 'match', oppName: eu.name, oppRating: r.rating, rating: pvpRankDe(melhor).rating });
  enviar(eu.socket, 'pvp', { kind: 'start', oppName: melhor.name, x: eu.x, z: eu.z, oppX: melhor.x, oppZ: melhor.z, hp: hpDuelo, ranked: 1 });
  enviar(melhor.socket, 'pvp', { kind: 'start', oppName: eu.name, x: melhor.x, z: melhor.z, oppX: eu.x, oppZ: eu.z, hp: hpDuelo, ranked: 1 });
  pvpPulso(eu, melhor);
  broadcast('chat', { from: 'Reinos', channel: 'geral',
    text: '🏆 Partida ranqueada: ' + eu.name + ' × ' + melhor.name + '!' });
}
function pvpRankedCancel(eu) {
  const i = filaRanked.indexOf(eu);
  if (i >= 0) filaRanked.splice(i, 1);
  enviar(eu.socket, 'pvp_ranked', { kind: 'cancelled', message: 'Você saiu da fila ranqueada.' });
}
function pvpRankedAplicar(vencedor, perdedor) {
  const rv = pvpRankDe(vencedor), rp = pvpRankDe(perdedor);
  const antesV = rv.rating, antesP = rp.rating;
  const esperadoV = 1 / (1 + Math.pow(10, (antesP - antesV) / 400));
  rv.rating = clamp(Math.round(antesV + 32 * (1 - esperadoV)), 100, 5000);
  rp.rating = clamp(Math.round(antesP - 32 * (1 - esperadoV)), 100, 5000);
  rv.wins++; rp.losses++; rv.at = rp.at = Date.now();
  salvar();
  return { vencedor: rv.rating, perdedor: rp.rating, vencedorAntes: antesV, perdedorAntes: antesP };
}
function pvpRankingEnviar(eu) {
  const list = Object.values(extras2026.pvpRank)
    .sort((a, b) => b.rating - a.rating).slice(0, 20)
    .map(r => ({ name: r.name, rating: r.rating, wins: r.wins, losses: r.losses }));
  enviar(eu.socket, 'pvp_ranked', { kind: 'ranking', list });
}

/* ---- raid sincronizada de 4 ---- */
const raids4 = new Map();   // raidId -> {id,partyId,membros:[ids],bossId,downed:{},rewardId,criadaEm}
const filaRaid4 = [];       // solos aguardando grupo
function raid4Membros(raid) {
  return raid.membros.map(id => onlinePorId(id)).filter(Boolean);
}
function raid4Estado(raid, kind) {
  const boss = inimigos.get(raid.bossId);
  return { kind: kind || 'state', raidId: raid.id, bossName: raid.bossName,
    hp: boss ? Math.max(0, Math.ceil(boss.hp)) : 0, maxHp: boss ? boss.maxHp : raid.maxHp,
    members: raid4Membros(raid).map(j => ({ name: j.name, level: j.level, hp: Math.max(0, Math.ceil(j.hp)), maxHp: j.maxHp })) };
}
function raid4Iniciar(membros) {
  membros = membros.slice(0, 4);
  const lider = membros[0];
  // todos no mesmo grupo (instancia compartilhada de verdade)
  if (!lider.partyId) {
    lider.partyId = 'party-' + crypto.randomUUID().slice(0, 8);
    grupos.set(lider.partyId, new Set());
  }
  const grupo = grupos.get(lider.partyId);
  for (const j of membros) {
    if (j.partyId && j.partyId !== lider.partyId) sairDoGrupo(j);
    j.partyId = lider.partyId;
    grupo.add(j);
  }
  avisarGrupo(lider.partyId);
  const nivelMedio = clamp(Math.round(membros.reduce((a, j) => a + j.level, 0) / membros.length), 1, 1000);
  const raidId = 'raid4-' + crypto.randomUUID().slice(0, 8);
  const ARENA_RAID = { x: -56, z: 264, name: 'Toca do Rei Goblin' }; /* estrutura real, nao o nada */
  const boss = criarInimigo(nivelMedio >= 60 ? 'golem' : 'treant', ARENA_RAID.x, ARENA_RAID.z - 6,
    { region: 0, level: clamp(nivelMedio + 5, 1, 1000), elite: true, name: '👥 CHEFÃO DA RAID DE 4' });
  boss.hp = boss.maxHp = Math.round(boss.maxHp * (2 + membros.length * 1.5));
  boss.inst = lider.partyId;
  boss.instHome = { x: ARENA_RAID.x, z: ARENA_RAID.z, r: 11.5 };
  boss.homeX = ARENA_RAID.x; boss.homeZ = ARENA_RAID.z;
  boss.raidId = raidId;
  boss.aggro = false; boss.aggroEm = Date.now() + 3000; /* graca de entrada */
  const raid = { id: raidId, partyId: lider.partyId, membros: membros.map(j => j.id),
    bossId: boss.id, bossName: boss.name, maxHp: boss.maxHp, downed: {},
    rewardId: 'premio-' + raidId, criadaEm: Date.now(), concluida: false };
  raids4.set(raidId, raid);
  encerrarMasmorraGrupo(lider.partyId);
  instanciaEntrar(membros, { kind: 'raid', id: raidId, x: ARENA_RAID.x, z: ARENA_RAID.z, entradaDz: 8.5 });
  membros.forEach(j => {
    j.raid4Id = raidId;
    enviar(j.socket, 'raid4', Object.assign(raid4Estado(raid, 'start'),
      { x: ARENA_RAID.x, z: ARENA_RAID.z, entrance: { x: j.x, z: j.z },
        arena: { x: ARENA_RAID.x, z: ARENA_RAID.z, r: 12.9, name: ARENA_RAID.name } }));
  });
  broadcast('chat', { from: 'Reinos', channel: 'geral',
    text: '👥 Raid de 4 começou: ' + membros.map(j => j.name).join(', ') + '!' });
  return raid;
}
function raid4Start(eu, d) {
  if (eu.raid4Id && raids4.has(eu.raid4Id))
    return enviar(eu.socket, 'raid4', raid4Estado(raids4.get(eu.raid4Id), 'state'));
  if (eu.pvp) return enviar(eu.socket, 'raid4', { kind: 'error', message: 'Termine o duelo antes da raid.' });
  const grupo = eu.partyId ? [...(grupos.get(eu.partyId) || [])].filter(j => j.id) : [];
  if (grupo.length >= 2) return raid4Iniciar(grupo);
  if (!filaRaid4.includes(eu)) filaRaid4.push(eu);
  const prontos = filaRaid4.filter(j => j.id && !j.raid4Id);
  if (prontos.length >= 2) {
    const membros = prontos.slice(0, 4);
    for (const j of membros) filaRaid4.splice(filaRaid4.indexOf(j), 1);
    return raid4Iniciar(membros);
  }
  enviar(eu.socket, 'raid4', { kind: 'waiting', ready: prontos.length,
    message: 'Aguardando o grupo ficar pronto (' + prontos.length + '/4) — chame amigos ou forme grupo.' });
}
function raid4Leave(eu) {
  const i = filaRaid4.indexOf(eu);
  if (i >= 0) filaRaid4.splice(i, 1);
  const raid = eu.raid4Id && raids4.get(eu.raid4Id);
  eu.raid4Id = null; instanciaSair(eu);
  if (!raid) return;
  raid.membros = raid.membros.filter(id => id !== eu.id);
  delete raid.downed[eu.id];
  for (const j of raid4Membros(raid))
    enviar(j.socket, 'raid4', Object.assign(raid4Estado(raid, 'state'),
      { message: eu.name + ' saiu da raid.' }));
  if (!raid.membros.length) {
    inimigos.delete(raid.bossId);
    raids4.delete(raid.id);
  }
}
function raid4Concluir(boss, matador) {
  const raid = raids4.get(boss.raidId);
  if (!raid || raid.concluida) return;
  raid.concluida = true;
  const membros = raid4Membros(raid);
  for (const j of membros) {
    const ouro = 400 + j.level * 25, cristais = 10, xp = 120 + j.level * 12;
    creditarOuroServidor(j.id, ouro);
    authGanharXp(j, xp);
    j.raid4Id = null; instanciaSair(j);
    enviar(j.socket, 'raid4', { kind: 'complete', raidId: raid.id, rewardId: raid.rewardId,
      gold: ouro, gems: cristais, xp, bossName: raid.bossName });
  }
  raids4.delete(raid.id);
  salvar();
}
function raid4Tick() {
  for (const raid of [...raids4.values()]) {
    const membros = raid4Membros(raid);
    if (!membros.length) { inimigos.delete(raid.bossId); raids4.delete(raid.id); continue; }
    if (!inimigos.has(raid.bossId) && !raid.concluida) { raids4.delete(raid.id); continue; }
    let vivos = 0;
    for (const j of membros) {
      if (j.hp > 0) { vivos++; delete raid.downed[j.id]; continue; }
      if (!raid.downed[j.id]) {
        raid.downed[j.id] = Date.now();
        for (const m of membros) enviar(m.socket, 'raid4', { kind: 'member_down', name: j.name, raidId: raid.id });
      } else {
        const salvador = membros.find(m => m !== j && m.hp > 0 &&
          Math.hypot(m.x - j.x, m.z - j.z) < 7);
        if (salvador && Date.now() - raid.downed[j.id] > 2000) {
          j.hp = Math.round(j.maxHp * 0.5);
          delete raid.downed[j.id];
          vivos++;
          for (const m of membros)
            enviar(m.socket, 'raid4', { kind: 'revive', name: j.name, self: m === j ? 1 : 0, raidId: raid.id });
        }
      }
    }
    if (!vivos && membros.every(j => raid.downed[j.id] && Date.now() - raid.downed[j.id] > 30000)) {
      for (const j of membros) {
        j.raid4Id = null;
        j.hp = Math.round(j.maxHp * 0.3);
        enviar(j.socket, 'raid4', { kind: 'fail', raidId: raid.id, message: 'O grupo inteiro caiu na raid.' });
      }
      inimigos.delete(raid.bossId);
      raids4.delete(raid.id);
      continue;
    }
    for (const j of membros) enviar(j.socket, 'raid4', raid4Estado(raid, 'state'));
  }
}
setInterval(raid4Tick, 1000);

/* ---- correio entre jogadores ---- */
function correioLista(eu) {
  const list = Object.values(extras2026.correio.cartas)
    .filter(c => c.paraId === eu.id && !c.resgatada)
    .sort((a, b) => b.at - a.at).slice(0, 30)
    .map(c => ({ id: c.id, from: c.deNome, text: c.text, gold: c.gold, at: c.at,
      item: c.item || null }));
  enviar(eu.socket, 'mail', { list });
}
function correioEnviar(eu, d) {
  const agora = Date.now();
  eu.correioJanela = (eu.correioJanela || []).filter(t => agora - t < 60000);
  if (eu.correioJanela.length >= 5)
    return enviar(eu.socket, 'mail', { list: [], message: 'Correio: espere um pouco (máx. 5/min).' });
  const alvo = acharCharPorNome(cleanName(d.targetName) || '');
  if (!alvo) return enviar(eu.socket, 'error', { message: 'Correio: jogador não encontrado (ele precisa ter entrado online uma vez).' });
  if (alvo.id === eu.id) return enviar(eu.socket, 'error', { message: 'Correio: não dá p/ mandar p/ você mesmo.' });
  const gold = clamp(Math.floor(+d.gold) || 0, 0, 1000000);
  const fee = gold ? Math.max(10, Math.round(gold * 0.02)) : 10;
  let item = null;
  if (d.item) {
    item = mktValidarItem(d.item, eu.level);
    if (!item) return enviar(eu.socket, 'error', { message: 'Correio: item recusado na validação do servidor.' });
  }
  const pendentes = Object.values(extras2026.correio.cartas)
    .filter(c => c.paraId === alvo.id && !c.resgatada).length;
  if (pendentes >= 30) return enviar(eu.socket, 'error', { message: 'Correio: caixa de ' + alvo.name + ' cheia.' });
  if (!debitarOuroServidor(eu, gold + fee))
    return enviar(eu.socket, 'error', { message: 'Correio recusado: saldo de ouro do servidor insuficiente (' +
      authDe(eu).ouro + ' < ' + (gold + fee) + ' com taxa). Nada foi enviado.' });
  eu.correioJanela.push(agora);
  const id = 'carta-' + (++extras2026.correio.seq) + '-' + crypto.randomUUID().slice(0, 8);
  extras2026.correio.cartas[id] = { id, deId: eu.id, deNome: eu.name, paraId: alvo.id,
    paraNome: alvo.name, gold, fee, item, text: cleanText(d.text, 140), at: agora, resgatada: 0 };
  salvar();
  mktEnviarEstado(eu);
  enviar(eu.socket, 'mail', { list: [], sent: 1, to: alvo.name, gold, fee,
    message: 'Correio enviado para ' + alvo.name + ' (' + gold + ' ouro, taxa ' + fee + ').' });
  const alvoOn = onlinePorId(alvo.id);
  if (alvoOn) {
    enviar(alvoOn.socket, 'notification', { title: '✉ Correio novo',
      body: eu.name + ' te mandou uma carta.', key: 'mail-' + id });
    correioLista(alvoOn);
  }
}
function correioResgatar(eu, d) {
  const carta = extras2026.correio.cartas[String(d.id || '')];
  if (!carta || carta.paraId !== eu.id)
    return enviar(eu.socket, 'error', { message: 'Correio: carta não encontrada.' });
  if (carta.resgatada) { correioLista(eu); return; } // idempotente: nao credita 2x
  carta.resgatada = Date.now();
  if (carta.gold > 0) creditarOuroServidor(eu.id, carta.gold);
  if (carta.item) {
    const cart = mktCarteira(eu.id);
    cart.entregas.push({ id: 'ent-' + (++mercado.seq), kind: 'correio',
      item: carta.item, from: carta.deNome, at: Date.now(), status: 'pendente' });
  }
  salvar();
  enviar(eu.socket, 'chat', { from: 'Correio', channel: 'geral',
    text: '✉ Você resgatou ' + carta.gold + ' ouro de ' + carta.deNome + ' (saldo do servidor).' });
  correioLista(eu);
  mktEnviarEstado(eu);
}

/* ---- bau de guilda com desafio coletivo ---- */
function bauDe(nome) {
  if (!extras2026.bauGuilda[nome])
    extras2026.bauGuilda[nome] = { ouro: 0, week: semanaAtual(), semana: 0,
      contribuidores: {}, total: {}, goal: 5000 };
  const b = extras2026.bauGuilda[nome];
  if (b.week !== semanaAtual()) { b.week = semanaAtual(); b.semana = 0; b.contribuidores = {}; }
  b.ouro = clamp(Math.floor(+b.ouro) || 0, 0, 999999999);
  return b;
}
function bauEstado(eu, message) {
  if (!eu.guild) return { guild: null, ouro: 0, balance: 0, week: semanaAtual(),
    contributed: 0, goal: 5000, contributors: 0, message: message || 'Entre numa guilda p/ usar o baú.' };
  const b = bauDe(eu.guild);
  return { guild: eu.guild, ouro: b.ouro, balance: b.ouro, week: b.week,
    contributed: b.semana, goal: b.goal,
    contributors: Object.keys(b.contribuidores).length,
    myWeek: b.contribuidores[eu.id] || 0, myTotal: b.total[eu.id] || 0,
    message: message || '' };
}
function bauGuildaInfo(eu) { enviar(eu.socket, 'guild_chest', bauEstado(eu)); }
function bauGuildaDepositar(eu, d) {
  if (!eu.guild) return enviar(eu.socket, 'guild_chest', bauEstado(eu, 'Entre numa guilda p/ usar o baú.'));
  const valor = clamp(Math.floor(+d.gold) || 0, 0, 1000000);
  if (valor < 1) return enviar(eu.socket, 'guild_chest', bauEstado(eu, 'Informe um valor válido.'));
  if (!debitarOuroServidor(eu, valor))
    return enviar(eu.socket, 'guild_chest', bauEstado(eu,
      'Depósito recusado: saldo de ouro do servidor insuficiente (' + authDe(eu).ouro + '). Nada foi cobrado aqui.'));
  const b = bauDe(eu.guild);
  b.ouro = clamp(b.ouro + valor, 0, 999999999);
  b.semana += valor;
  b.contribuidores[eu.id] = (b.contribuidores[eu.id] || 0) + valor;
  b.total[eu.id] = (b.total[eu.id] || 0) + valor;
  salvar();
  mktEnviarEstado(eu);
  const msg = 'Depositou ' + valor + ' ouro. Desafio coletivo: ' + b.semana + '/' + b.goal +
    ' (' + Object.keys(b.contribuidores).length + ' contribuinte(s)).';
  for (const j of clientes.values()) if (j.id && j.guild === eu.guild)
    enviar(j.socket, 'guild_chest', bauEstado(j, j === eu ? msg : eu.name + ' depositou no baú da guilda.'));
}
function bauGuildaSacar(eu, d) {
  if (!eu.guild) return enviar(eu.socket, 'guild_chest', bauEstado(eu, 'Entre numa guilda p/ usar o baú.'));
  const valor = clamp(Math.floor(+d.gold) || 0, 0, 1000000);
  const b = bauDe(eu.guild);
  if (valor < 1 || valor > b.ouro)
    return enviar(eu.socket, 'guild_chest', bauEstado(eu, 'Saque inválido: baú tem ' + b.ouro + ' ouro.'));
  const meuTotal = b.total[eu.id] || 0;
  const desafioOk = b.semana >= b.goal && Object.keys(b.contribuidores).length >= 2;
  if (valor > meuTotal && !desafioOk)
    return enviar(eu.socket, 'guild_chest', bauEstado(eu,
      'Saque grande liberado quando o desafio coletivo da semana bater ' + b.goal +
      ' com pelo menos 2 contribuintes. Até lá, você saca até o que contribuiu (' + meuTotal + ').'));
  b.ouro -= valor;
  b.total[eu.id] = Math.max(0, meuTotal - valor);
  salvar();
  creditarOuroServidor(eu.id, valor);
  enviar(eu.socket, 'guild_chest', bauEstado(eu, 'Sacou ' + valor + ' ouro do baú da guilda (saldo do servidor).'));
}

/* ---- troca direta segura (oferta + aceite, escrow atomico) ---- */
const trocasPendentes = new Map(); // paraId -> {deId,deNome,gold,ate}
function trocaDevolver(paraId, motivo) {
  const t = trocasPendentes.get(paraId);
  if (!t) return null;
  trocasPendentes.delete(paraId);
  creditarOuroServidor(t.deId, t.gold);
  const de = onlinePorId(t.deId);
  if (de) enviar(de.socket, 'trade', { kind: 'cancelled', message: motivo || 'Troca cancelada; ouro devolvido.' });
  return t;
}
function trocaOferecer(eu, d) {
  const alvo = acharOnline(d.targetName);
  if (!alvo || alvo === eu)
    return enviar(eu.socket, 'trade', { kind: 'error', message: 'Troca: jogador precisa estar online.' });
  const gold = clamp(Math.floor(+d.gold) || 0, 0, 1000000);
  if (gold < 1) return enviar(eu.socket, 'trade', { kind: 'error', message: 'Troca: informe o ouro oferecido.' });
  if (trocasPendentes.has(alvo.id))
    return enviar(eu.socket, 'trade', { kind: 'error', message: 'Troca: ' + alvo.name + ' já tem uma oferta pendente.' });
  if (!debitarOuroServidor(eu, gold))
    return enviar(eu.socket, 'trade', { kind: 'error',
      message: 'Troca recusada: saldo de ouro do servidor insuficiente (' + authDe(eu).ouro + ').' });
  trocasPendentes.set(alvo.id, { deId: eu.id, deNome: eu.name, gold, ate: Date.now() + 120000 });
  salvar();
  mktEnviarEstado(eu);
  enviar(eu.socket, 'trade', { kind: 'offered', message: 'Oferta de ' + gold + ' ouro enviada p/ ' + alvo.name + ' (guardada no servidor até ele aceitar).' });
  enviar(alvo.socket, 'trade', { kind: 'offer', from: eu.name, gold,
    message: eu.name + ' oferece ' + gold + ' ouro na troca direta. Toque ACEITAR TROCA p/ confirmar.' });
  enviar(alvo.socket, 'notification', { title: '🤝 Troca direta',
    body: eu.name + ' oferece ' + gold + ' ouro.', key: 'trade-' + eu.id + '-' + Date.now() });
}
function trocaAceitar(eu) {
  const t = trocasPendentes.get(eu.id);
  if (!t || t.ate < Date.now()) {
    if (t) trocaDevolver(eu.id, 'Troca expirada; ouro devolvido.');
    return enviar(eu.socket, 'trade', { kind: 'error', message: 'Nenhuma troca pendente p/ aceitar.' });
  }
  trocasPendentes.delete(eu.id);
  creditarOuroServidor(eu.id, t.gold);
  salvar();
  enviar(eu.socket, 'trade', { kind: 'done', message: 'Troca concluída: +' + t.gold + ' ouro de ' + t.deNome + ' (saldo do servidor).' });
  const de = onlinePorId(t.deId);
  if (de) enviar(de.socket, 'trade', { kind: 'done', message: 'Troca concluída com ' + eu.name + ': ' + t.gold + ' ouro entregues.' });
}
function trocaCancelar(eu) {
  if (trocasPendentes.has(eu.id)) {
    trocaDevolver(eu.id, 'Troca recusada por ' + eu.name + '; ouro devolvido.');
    return enviar(eu.socket, 'trade', { kind: 'cancelled', message: 'Troca recusada.' });
  }
  for (const [paraId, t] of trocasPendentes) {
    if (t.deId === eu.id) {
      trocaDevolver(paraId, 'Troca cancelada por você; ouro devolvido.');
      const alvo = onlinePorId(paraId);
      if (alvo) enviar(alvo.socket, 'trade', { kind: 'cancelled', message: 'Troca cancelada por ' + eu.name + '.' });
      return;
    }
  }
  enviar(eu.socket, 'trade', { kind: 'error', message: 'Nenhuma troca pendente.' });
}
setInterval(() => {
  const agora = Date.now();
  for (const [paraId, t] of [...trocasPendentes])
    if (t.ate < agora) trocaDevolver(paraId, 'Troca expirada; ouro devolvido.');
}, 30000);

/* ---- espectador / visita / arena fisica / emblema ---- */
function espectadorStart(eu, d) {
  const alvo = acharOnline(d.targetName);
  if (!alvo || alvo === eu)
    return enviar(eu.socket, 'spectator', { message: 'Amigo não está online p/ assistir.' });
  eu.espectandoId = alvo.id;
  enviar(eu.socket, 'spectator', { targetName: alvo.name, x: alvo.x, z: alvo.z,
    message: 'assistindo ' + alvo.name });
}
function espectadorStop(eu) {
  eu.espectandoId = null;
  enviar(eu.socket, 'spectator', { message: 'Modo espectador desligado.' });
}
setInterval(() => {
  for (const j of clientes.values()) {
    if (!j.id || !j.espectandoId) continue;
    const alvo = onlinePorId(j.espectandoId);
    if (!alvo) { j.espectandoId = null; continue; }
    enviar(j.socket, 'spectator', { targetName: alvo.name, x: +alvo.x.toFixed(1), z: +alvo.z.toFixed(1),
      hp: alvo.hp, maxHp: alvo.maxHp, level: alvo.level });
  }
}, 1000);
function visitaCasa(eu, d) {
  const alvoNome = cleanName(d.targetName) || '';
  const alvo = acharOnline(alvoNome);
  const salvo = alvo ? null : acharCharPorNome(alvoNome);
  if (!alvo && !salvo)
    return enviar(eu.socket, 'house_visit', { message: 'Amigo não encontrado (precisa ter entrado online uma vez).' });
  const donoId = alvo ? alvo.id : salvo.id;
  const casa = casaPublica(donoId, salvos[donoId]);
  if (!casa)
    return enviar(eu.socket, 'house_visit', { targetName: alvo ? alvo.name : salvo.name, house: null,
      message: (alvo ? alvo.name : salvo.name) + ' ainda não tem casa comprada.' });
  eu.x = casa.x + 2.5; eu.z = casa.z + 8; eu.ultimoSalto = Date.now();   // portao sul do lote DO DONO
  enviar(eu.socket, 'house_visit', { targetName: casa.ownerName, x: eu.x, z: eu.z, house: casa,
    lot: casa.lot, houseX: casa.x, houseZ: casa.z,
    message: 'visitando a casa de ' + casa.ownerName + ' (lote ' + (casa.lot + 1) + ' do bairro)' });
  if (alvo) enviar(alvo.socket, 'notification', { title: '⌂ Visita em casa',
    body: eu.name + ' foi visitar sua casa.', key: 'visit-' + eu.id + '-' + Date.now() });
}
function arenaDuelInvite(eu, d) {
  const alvo = acharOnline(d.targetName);
  if (!alvo || alvo === eu)
    return erroNaoOnline(eu, 'arena_duel', { kind: 'error' });
  eu.arenaFisica = true; alvo.arenaFisica = true;
  alvo.arenaConvite = { de: eu.id, ate: Date.now() + INVITE_TTL_MS, weather: cleanText(d.weather, 24) };
  enviar(eu.socket, 'arena_duel', { kind: 'invited', message: 'Chamada p/ arena enviada p/ ' + alvo.name + '.' });
  enviar(alvo.socket, 'arena_duel', { kind: 'invite', from: eu.name,
    arena: { x: ARENA.x, z: ARENA.z }, weather: alvo.arenaConvite.weather,
    message: eu.name + ' te chamou p/ duelar na arena física!' });
}
function arenaDuelAccept(eu) {
  const conv = eu.arenaConvite;
  if (!conv || conv.ate < Date.now())
    return enviar(eu.socket, 'arena_duel', { kind: 'error', message: 'Chamada de arena expirada.' });
  const outro = onlinePorId(conv.de);
  eu.arenaConvite = null;
  eu.arenaFisica = true;
  eu.x = ARENA.x + 4; eu.z = ARENA.z; eu.ultimoSalto = Date.now();
  enviar(eu.socket, 'arena_duel', { kind: 'accepted', x: eu.x, z: eu.z,
    message: 'Você entrou na arena física. O duelo começa pelo aceite do PvP.' });
  if (outro) {
    outro.arenaFisica = true;
    enviar(outro.socket, 'arena_duel', { kind: 'accepted', from: eu.name,
      message: eu.name + ' aceitou e entrou na arena física!' });
  }
}
function arenaDuelLeave(eu) {
  eu.arenaFisica = false;
  eu.arenaConvite = null;
  enviar(eu.socket, 'arena_duel', { kind: 'left', message: 'Você saiu da arena de duelo.' });
}
function emblemaGuilda(eu, d) {
  const entrada = (d.emblema && typeof d.emblema === 'object') ? d.emblema : (d.emblem && typeof d.emblem === 'object') ? d.emblem : d;
  if (!eu.guild) return enviar(eu.socket, 'error', { message: 'Entre numa guilda p/ mudar o brasão.' });
  const g = guildaExtra(eu.guild);
  if (g.founderId && !['fundador', 'oficial'].includes(guildaCargo(g, eu.id)))
    return enviar(eu.socket, 'error', { message: 'Só fundador/oficial muda o brasão da guilda.' });
  g.emblema = emblemaValido(entrada, g.emblema);
  salvar();
  for (const j of clientes.values()) if (j.id && j.guild === eu.guild)
    enviar(j.socket, 'guild_emblem', { ...g.emblema, emblema: g.emblema, emblem: g.emblema, guild: eu.guild, level: g.level });
  avisarGuilda(eu.guild);
}

/* ---- limpeza ao desconectar ---- */
function protocolosNovosSair(eu) {
  const i = filaRanked.indexOf(eu);
  if (i >= 0) filaRanked.splice(i, 1);
  raid4Leave(eu);
  // troca pendente: devolve escrow (como ofertante ou como alvo)
  if (trocasPendentes.has(eu.id)) trocaDevolver(eu.id, 'Troca cancelada (jogador saiu); ouro devolvido.');
  for (const [paraId, t] of [...trocasPendentes])
    if (t.deId === eu.id) trocaDevolver(paraId, 'Troca cancelada (jogador saiu); ouro devolvido.');
  eu.espectandoId = null;
  if (eu.status) broadcast('presence', { name: eu.name, status: 'ausente' }, eu.socket);
}

const servidor = http.createServer((req, res) => {
  let online = 0;
  for (const j of clientes.values()) if (j.id) online++;
  const rota = (req.url || '/').split('?')[0];
  if (rota === '/ranking' || rota === '/online' || rota === '/health') {
    res.writeHead(200, { 'Content-Type': 'application/json; charset=utf-8', 'Access-Control-Allow-Origin': '*' });
    if (rota === '/ranking') return res.end(JSON.stringify({ online, ranking: rankingTop(), season: seasonAtual() }));
    if (rota === '/online') return res.end(JSON.stringify({ online,
      players: jogadoresOnline().map(j => ({ name: j.name, level: j.level, cls: j.cls })) }));
    return res.end(JSON.stringify({ ok: true, online, version: '2026-12-25-montaria-snapshot', features: ['raid4','pvp_ranked','account_recovery','offline_sync','mail','guild_chest','trade','spectator','house_visit','arena_duel','presence','skin_snapshot','market_averages','boss_confinement','mini_bosses','pois32','towers8','classes10','cronomante','engenheiro','key_boss_only','xp_grind','gold_slow','fx_eventos','snapshot_20hz','interesse_95','contas_multi_sessao','usuario_normalizado','chefoes_sempre','pets_snapshot','lotes_casa','guilda_nivel_xp','guilda_brasao','guilda_cargos','titulo_snapshot','conjunto_bonus','instancia_segura','torre_grupo','dungeon_centro_arena','onda_confinada','dungeon_rejoin','voz_rejoin','voz_ping','spawn_espacado','sem_ataque_construcao','tick_dt_real','montaria_snapshot'], nextEventAt: proximoEventoEm, weeklyBossAt: proximoSabado19() }));
  }
  res.writeHead(200, { 'Content-Type': 'text/plain; charset=utf-8' });
  res.end('Reinos Voxel — servidor multiplayer online. Jogadores: ' + online);
});

servidor.on('upgrade', (req, socket) => {
  const chave = req.headers['sec-websocket-key'];
  if (!chave) return socket.destroy();
  if (ALLOWED_ORIGINS.length && !ALLOWED_ORIGINS.includes(req.headers.origin || '')) return socket.destroy();
  const ip = req.socket.remoteAddress || '?';
  if (clientes.size >= MAX_CONN || (porIp.get(ip) || 0) >= MAX_CONN_IP) return socket.destroy();
  porIp.set(ip, (porIp.get(ip) || 0) + 1);
  const aceite = crypto.createHash('sha1')
    .update(chave + '258EAFA5-E914-47DA-95CA-C5AB0DC85B11').digest('base64');
  socket.write('HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n' +
    'Sec-WebSocket-Accept: ' + aceite + '\r\n\r\n');
  socket.setNoDelay(true);

  const eu = {
    socket, ip, id: null, accountId: null, name: 'Herói', cls: 'guerreiro', level: 1,
    x: SPAWN.x, z: SPAWN.z, angle: Math.PI, hp: 100, maxHp: 100,
    mounted: false, mount: '', mountArmor: 0, y: 0,
    mx: 0, mz: 0, flags: {}, partyId: null, guild: null,
    convite: null, ultimoInput: 0, ultimoChat: 0, ultimoConvite: 0, ultimoSalto: 0,
    ultimoTexto: '', repeticoes: 0, ultimoVisto: Date.now(), msgsJanela: 0, janelaInicio: Date.now(),
    helloTimer: null
  };
  clientes.set(socket, eu);
  eu.helloTimer = setTimeout(() => { if (!eu.id) try { socket.end(); } catch {} }, HELLO_TIMEOUT_MS);
  let buffer = Buffer.alloc(0);
  let fragOp = null, fragPartes = [], fragTam = 0;

  function tratar(msg) {
    if (!msg || msg.v !== 1 || typeof msg.t !== 'string') return;
    const d = (msg.d && typeof msg.d === 'object') ? msg.d : {};
    eu.ultimoVisto = Date.now();

    if (msg.t === 'hello') {
      if (eu.id) return; // hello uma vez só por conexão
      const charId = cleanId(d.characterId) || ('char-' + crypto.randomUUID());
      const salvo = salvos[charId];
      // PACOTE E (95): token secreto reivindica/protege o personagem
      if (salvo && salvo.tokenHash && !tokenOk(salvo.tokenHash, d.token)) {
        enviar(socket, 'error', { message: 'Este personagem pertence a outro aparelho (token não confere).' });
        try { socket.end(); } catch {}
        return;
      }
      // mesma personagem já conectada (com token válido): derruba a antiga
      for (const [s, j] of clientes) {
        if (j !== eu && j.id === charId) {
          // avisa a sessao antiga: cliente NAO deve reconectar sozinho
          // (duas abas/aparelhos se derrubando em loop = conectando/desconectando)
          enviar(s, 'error', { code: 'session_replaced', message: 'Este personagem entrou em outra aba/aparelho.' });
          try { s.end(); } catch {}
        }
      }
      const ch = (d.character && typeof d.character === 'object') ? d.character : {};
      eu.id = charId;
      eu.rosterOk = d.roster === 1; /* cliente novo mescla campos fixos em cache */
      eu.accountId = cleanId(d.accountId);
      const nomePedido = cleanName(d.name) || cleanName(ch.name) || 'Herói';
      eu.name = nomeUnico(nomePedido, charId);
      eu.cls = (ch.cls === 'arcano' || ch.cls === 'marionetes') ? 'cronomante' : (ch.cls === 'druida' || ch.cls === 'paladino') ? 'engenheiro' : ch.cls === 'duelista' ? 'ronin' : (CLASS_SPEED[ch.cls] ? ch.cls : 'guerreiro');
      // nivel autoritativo: migracao/sincronizacao com teto (authSemear);
      // declarar nivel alto no hello nao vira nivel alto online
      authSemear(eu, salvo, ch);
      authEquipamento(eu, ch);
      const hpBaseCls = { guerreiro: 185, patrulheiro: 122, ronin: 152, mago: 112, necromante: 118, arcano: 128, druida: 140, marionetes: 128, paladino: 140, cronomante: 128, engenheiro: 140, pirata: 145, berserker: 212, xama: 134, duelista: 132 }[eu.cls] || 130;
      const maxHpTeto = Math.round((hpBaseCls + 8 * Math.max(0, eu.level - 1) + (eu.equipHp || 0) + 600) * 1.6);
      eu.maxHp = clamp(Math.floor(+ch.maxHp) || hpBaseCls, 1, maxHpTeto);
      eu.hp = clamp(Math.floor(+ch.hp) || eu.maxHp, 0, eu.maxHp);
      eu.hpCredito = eu.maxHp * .5;
      eu.angle = Number.isFinite(+ch.angle) ? +ch.angle : Math.PI;
      if (salvo && Number.isFinite(salvo.x)) { const mp = migrarPosAntiga(salvo.x, salvo.z); eu.x = clamp(mp[0], -WORLD, WORLD); eu.z = clamp(mp[1], -WORLD, WORLD); }
      else if (Number.isFinite(+ch.x)) { eu.x = clamp(+ch.x, -WORLD, WORLD); eu.z = clamp(+ch.z, -WORLD, WORLD); }
      eu.guild = (salvo && cleanName(salvo.guild)) || null;
      eu.status = 'online';
      eu.skin = typeof ch.skin === 'string' && /^[a-z0-9_-]{1,24}$/i.test(ch.skin) ? ch.skin : 'padrao';
      eu.cape = (typeof ch.cape === 'number' && isFinite(ch.cape)) ? clamp(Math.round(ch.cape), 0, 16777215) : null;
      eu.armorCol = (typeof ch.armorCol === 'number' && isFinite(ch.armorCol)) ? clamp(Math.round(ch.armorCol), 0, 16777215) : null;
      eu.title = tituloValido(ch.title) || tituloValido(salvo && salvo.title);
      petSincronizar(eu, ch.pet, ch);
      montariaSincronizar(eu, ch);
      const codConvite = String(d.inviteCode || '').toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 6);
      if (codConvite.length === 6 && !convitesAmigo[codConvite])
        convitesAmigo[codConvite] = { donoId: charId, donoNome: eu.name, usados: [] };
      const graca = sessoesGraca.get(charId);
      if (graca && graca.ate > Date.now()) {
        if (graca.guild && !eu.guild) eu.guild = graca.guild;
        if (graca.partyId && grupos.has(graca.partyId) && grupos.get(graca.partyId).size < PARTY_MAX) {
          eu.partyId = graca.partyId; grupos.get(graca.partyId).add(eu);
        }
        eu.convidadoPor = graca.convidadoPor || null;
      }
      sessoesGraca.delete(charId);
      porNome.set(eu.name.toLowerCase(), eu);
      // reivindica/atualiza o registro (hash do token, nunca o token)
      salvos[eu.id] = {
        name: eu.name, cls: eu.cls, level: eu.level,
        x: +eu.x.toFixed(2), z: +eu.z.toFixed(2), guild: eu.guild, title: eu.title || '',
        casa: (salvo && salvo.casa) || undefined,
        tokenHash: (typeof d.token === 'string' && d.token.length >= 16)
          ? hashToken(d.token) : (salvo && salvo.tokenHash) || null
      };
      casaSincronizar(eu, ch.house);
      eu.casa = casaPublica(eu.id, salvos[eu.id]);
      registrarStats(eu, { power: clamp(Math.floor(+ch.power) || 0, 0, 1000000) });
      salvar();
      clearTimeout(eu.helloTimer);
      enviar(socket, 'welcome', {
        sessionId: crypto.randomUUID(), playerId: eu.id, name: eu.name,
        level: eu.level, cls: eu.cls,
        auth: { level: eu.level, kills: authDe(eu).kills, bosses: authDe(eu).bosses, serverGold: authDe(eu).ouro },
        partyId: eu.partyId, guild: eu.guild, title: eu.title || '', setInfo: eu.setInfo || null,
        guildInfo: eu.guild ? estadoGuilda(eu.guild) : null, x: eu.x, z: eu.z,
        shared: true, serverTime: Date.now(), nextEventAt: proximoEventoEm,
        house: eu.casa || null, houses: listaCasas(), lots: LOTES_CASA
      });
      enviar(socket, 'houses', { list: listaCasas(), mine: eu.casa || null, lots: LOTES_CASA });
      broadcast('chat', { from: 'Reinos', channel: 'geral', text: eu.name + ' entrou nos Reinos.' }, socket);
      enviar(socket, 'snapshot', snapshot());
      if (eu.guild) { guildaMembroTocar(eu); avisarGuilda(eu.guild); }
      if (eu.partyId) { avisarGrupo(eu.partyId);
        /* reconectou: peer de voz antigo dele nos outros esta morto */
        for (const j of grupos.get(eu.partyId) || []) if (j !== eu)
          enviar(j.socket, 'voice_signal', { kind: 'peer-leave', fromId: eu.id, fromName: eu.name });
      }
      { const cart = mktCarteira(eu.id);
        if (cart.entregas.length || cart.ouro > 0) mktEnviarEstado(eu); }
      if (!eu.partyId) { // dono de link de grupo valido volta p/ o grupo do link
        for (const reg of linksGrupo.values()) {
          if (reg.donoId === eu.id && reg.ate > Date.now()) {
            let g = grupos.get(reg.partyId);
            if (!g) { g = new Set(); grupos.set(reg.partyId, g); }
            if (g.size < PARTY_MAX) { eu.partyId = reg.partyId; g.add(eu); avisarGrupo(eu.partyId); }
            break;
          }
        }
      }
      if ((amigos[eu.id] || []).length) amigoLista(eu);
      return;
    }
    if (!eu.id) return; // tudo o resto exige hello primeiro

    switch (msg.t) {
      case 'input': {
        const agora = Date.now();
        if (agora - eu.ultimoInput < 25) return; // teto ~40/s (cliente manda 12/s)
        const dt = clamp((agora - (eu.ultimoInput || agora)) / 1000, 0, 0.25);
        eu.ultimoInput = agora;
        let mx = clamp(+d.mx || 0, -1, 1), mz = clamp(+d.mz || 0, -1, 1);
        const len = Math.hypot(mx, mz);
        if (len > 1) { mx /= len; mz /= len; }
        eu.mx = mx; eu.mz = mz;
        const skillNova = !!d.skill && !(eu.flags && eu.flags.skill);
        const fxKind = (!!d.ult && !(eu.flags && eu.flags.ult)) ? 'ult'
          : skillNova ? 'skill'
          : (!!d.attack && !(eu.flags && eu.flags.attack)) ? 'basic' : null;
        eu.flags = { attack: !!d.attack, block: !!d.block, skill: !!d.skill, ult: !!d.ult, dash: !!d.dash, jump: !!d.jump, emote: !!d.emote };
        if (fxKind && agora - (eu.ultimoFx || 0) > 110) { eu.ultimoFx = agora; broadcastFx(eu, fxKind, null); }
        /* Cronomante: Parada no Tempo (cd 8s) e Engenheiro: Torreta (cd 9s)
           avisam os outros p/ verem o efeito; dano entra pelo golpe
           autoritativo (skill/pet). Sem cura/invocacao viva. */
        const cdCls = eu.cls === 'cronomante' ? 8000 : eu.cls === 'engenheiro' ? 9000 : 0;
        if (skillNova && cdCls && agora - (eu.ultimaSkillCls || 0) > cdCls) {
          eu.ultimaSkillCls = agora;
          broadcast('event', { kind: eu.cls === 'cronomante' ? 'time_stop' : 'turret_deploy', fromId: eu.id, from: eu.name, x: +eu.x.toFixed(1), z: +eu.z.toFixed(1) });
        }
        if (d.eq != null && Number.isFinite(+d.eq)) eu.eq = clamp(Math.floor(+d.eq), -1, 4);
        if (typeof d.title === 'string') tituloSincronizar(eu, d.title);
        if (Array.isArray(d.equip)) { const sig = JSON.stringify(d.equip).slice(0, 4000);
          if (sig !== eu.equipSig) { eu.equipSig = sig; authEquipamento(eu, { equip: d.equip, forca: d.forca }); } }
        if (d.pet && typeof d.pet === 'object') petSincronizar(eu, d.pet);
        montariaSincronizar(eu, d);
        if (d.house && typeof d.house === 'object') casaSincronizar(eu, d.house);
        if (typeof d.skin === 'string' && /^[a-z0-9_-]{1,24}$/i.test(d.skin)) eu.skin = d.skin;
        if (d.cape === null || (typeof d.cape === 'number' && isFinite(d.cape)))
          eu.cape = d.cape === null ? null : clamp(Math.round(d.cape), 0, 16777215);
        if (d.armorCol === null || (typeof d.armorCol === 'number' && isFinite(d.armorCol)))
          eu.armorCol = d.armorCol === null ? null : clamp(Math.round(d.armorCol), 0, 16777215);
        // null/ausente NAO vira 0/1: so atualiza com numero valido
        if (d.maxHp != null && Number.isFinite(+d.maxHp) && +d.maxHp > 0) {
          const hpBaseCls = { guerreiro: 185, patrulheiro: 122, ronin: 152, mago: 112, necromante: 118, arcano: 128, druida: 140, marionetes: 128, paladino: 140, cronomante: 128, engenheiro: 140, pirata: 145, berserker: 212, xama: 134, duelista: 132 }[eu.cls] || 130;
          const teto = Math.round((hpBaseCls + 8 * Math.max(0, eu.level - 1) + (eu.equipHp || 0) + 600) * 1.6);
          eu.maxHp = clamp(Math.floor(+d.maxHp), 1, teto);
        }
        if (d.level != null && Number.isFinite(+d.level) && +d.level > 0)
          authSincronizarNivel(eu, d.level); // solo sincroniza com teto; declarar nao basta
        if (d.hp != null && Number.isFinite(+d.hp)) {
          // cair de HP e livre; CURAR tem credito (regen/pocao) — HP
          // sempre cheio declarado nao cola online
          const pedido = clamp(Math.floor(+d.hp), 0, eu.maxHp);
          eu.hpCredito = Math.min(eu.maxHp * .6, (eu.hpCredito || 0) + eu.maxHp * .05 * Math.max(dt, .08));
          if (pedido <= eu.hp) eu.hp = pedido;
          else {
            const cura = Math.min(pedido - eu.hp, eu.hpCredito);
            eu.hp += cura; eu.hpCredito -= cura;
          }
        }
        if (eu.instancia && Math.hypot(eu.x - eu.instancia.x, eu.z - eu.instancia.z) > 42) instanciaSair(eu); /* saiu da instancia andando */
        const px0 = eu.x, pz0 = eu.z;
        if (dt > 0) {
          const speed = CLASS_SPEED[eu.cls] * SPEED_TOLERANCE;
          if (Number.isFinite(+d.x) && d.x !== null && Number.isFinite(+d.z) && d.z !== null) {
            const tx = clamp(+d.x, -WORLD, WORLD), tz = clamp(+d.z, -WORLD, WORLD);
            const dx = tx - eu.x, dz = tz - eu.z, dist = Math.hypot(dx, dz);
            const maxStep = speed * dt + 0.1;
            if (dist <= maxStep) { eu.x = tx; eu.z = tz; }
            else if (dist > 40 && agora - eu.ultimoSalto > 20000) {
              eu.ultimoSalto = agora; eu.x = tx; eu.z = tz; // portal/renascer: 1x/20s
            }
            else { eu.x += dx / dist * maxStep; eu.z += dz / dist * maxStep; }
          } else if (len > 0.05) {
            eu.x = clamp(eu.x + mx * speed * dt, -WORLD, WORLD);
            eu.z = clamp(eu.z + mz * speed * dt, -WORLD, WORLD);
          }
          if (len > 0.05) eu.angle = Math.atan2(mx, mz);
          eu.vx = (eu.x - px0) / dt; eu.vz = (eu.z - pz0) / dt;
        }
        break;
      }
      case 'action': {
        const fxKindA = (!!d.ult && !(eu.flags && eu.flags.ult)) ? 'ult'
          : (!!d.skill && !(eu.flags && eu.flags.skill)) ? 'skill'
          : (!!d.attack && !(eu.flags && eu.flags.attack)) ? 'basic' : null;
        eu.flags = { attack: !!d.attack, block: !!d.block, skill: !!d.skill, ult: !!d.ult, dash: !!d.dash, jump: !!d.jump, emote: !!d.emote };
        const agoraA = Date.now();
        if (fxKindA && agoraA - (eu.ultimoFx || 0) > 110) { eu.ultimoFx = agoraA; broadcastFx(eu, fxKindA, null); }
        break;
      }
      case 'chat': {
        const agora = Date.now();
        if (agora - eu.ultimoChat < 700) return; // anti-spam
        const bruto = cleanText(d.text, 140);
        if (!bruto) return;
        if (bruto === eu.ultimoTexto) { if (++eu.repeticoes >= 3) return; }
        else { eu.ultimoTexto = bruto; eu.repeticoes = 0; }
        const sil = denuncias.get(eu.id);
        if (sil && sil.ate > agora) {
          enviar(socket, 'error', { message: 'Chat silenciado por denúncias. Volte em alguns minutos.' });
          return;
        }
        const text = moderarChat(bruto);
        if (text === null) {
          enviar(socket, 'error', { message: 'Links e telefones não passam no chat dos Reinos.' });
          return;
        }
        eu.ultimoChat = agora;
        const channel = ['geral', 'grupo', 'guilda'].includes(d.channel) ? d.channel : 'geral';
        const linha = { from: eu.name, channel, text };
        if (channel === 'grupo') {
          if (!eu.partyId) { enviar(socket, 'error', { message: 'Você não está em um grupo.' }); break; }
          for (const j of grupos.get(eu.partyId) || []) enviar(j.socket, 'chat', linha);
        } else if (channel === 'guilda') {
          if (!eu.guild) { enviar(socket, 'error', { message: 'Você não está em uma guilda.' }); break; }
          for (const j of clientes.values()) if (j.id && j.guild === eu.guild) enviar(j.socket, 'chat', linha);
        } else {
          broadcast('chat', linha); // inclui o autor (eco confirma)
        }
        break;
      }
      case 'report': {
        const alvo = acharOnline(d.targetName);
        if (!alvo || alvo === eu) { enviar(socket, 'error', { message: 'Jogador não encontrado online.' }); break; }
        let reg = denuncias.get(alvo.id);
        if (!reg) { reg = { de: new Set(), ate: 0 }; denuncias.set(alvo.id, reg); }
        reg.de.add(eu.id);
        console.log('[denuncia] ' + eu.name + ' denunciou ' + alvo.name + ' (' + reg.de.size + ' denunciantes)');
        if (reg.de.size >= 3) { reg.ate = Date.now() + 10 * 60 * 1000; reg.de.clear(); }
        enviar(socket, 'chat', { from: 'Reinos', channel: 'geral', text: 'Denúncia registrada. Obrigado por cuidar dos Reinos.' });
        break;
      }
      case 'party_invite': {
        const agora = Date.now();
        if (agora - eu.ultimoConvite < 3000) return;
        eu.ultimoConvite = agora;
        const alvo = acharOnline(d.targetName);
        if (!alvo || alvo === eu) { enviar(socket, 'error', { message: 'Jogador não encontrado online.' }); break; }
        if (eu.partyId && (grupos.get(eu.partyId) || new Set()).size >= PARTY_MAX) {
          enviar(socket, 'error', { message: 'Grupo cheio (máx. ' + PARTY_MAX + ').' }); break;
        }
        alvo.convite = { de: eu.id, kind: 'grupo', ate: agora + INVITE_TTL_MS };
        enviar(alvo.socket, 'invite', { from: eu.name, fromId: eu.id, kind: 'grupo' });
        break;
      }
      case 'party_accept': {
        const conv = eu.convite; eu.convite = null;
        if (!conv || conv.kind !== 'grupo' || conv.ate < Date.now()) {
          enviar(socket, 'error', { message: 'Convite expirado.' }); break;
        }
        let anfitriao = null;
        for (const j of clientes.values()) if (j.id === conv.de) anfitriao = j;
        if (!anfitriao) { enviar(socket, 'error', { message: 'Convite expirado.' }); break; }
        sairDoGrupo(eu);
        if (!anfitriao.partyId) {
          anfitriao.partyId = 'party-' + crypto.randomUUID().slice(0, 8);
          grupos.set(anfitriao.partyId, new Set([anfitriao]));
        }
        if (grupos.get(anfitriao.partyId).size >= PARTY_MAX) {
          enviar(socket, 'error', { message: 'Grupo cheio (máx. ' + PARTY_MAX + ').' }); break;
        }
        eu.partyId = anfitriao.partyId;
        grupos.get(eu.partyId).add(eu);
        avisarGrupo(eu.partyId);
        break;
      }
      case 'party_leave': sairDoGrupo(eu); break;
      case 'guild_create': {
        const nome = cleanName(d.name);
        if (!nome) { enviar(socket, 'error', { message: 'Nome de guilda inválido (3 a 16 letras).' }); break; }
        const existente = guildasExtra[nome];
        const jaTemMembros = Object.entries(salvos).some(([id, s]) => id !== eu.id && s && s.guild === nome);
        if (existente && existente.founderId && existente.founderId !== eu.id && jaTemMembros) {
          enviar(socket, 'error', { message: 'Essa guilda já existe — peça convite a um membro.' }); break;
        }
        const antiga = eu.guild;
        eu.guild = nome;
        if (salvos[eu.id]) salvos[eu.id].guild = nome;
        const g = guildaExtra(nome);
        if (!g.founderId) { g.founderId = eu.id; g.founderName = eu.name; g.createdAt = g.createdAt || Date.now(); }
        const emb = (d.emblema && typeof d.emblema === 'object') ? d.emblema : (d.emblem && typeof d.emblem === 'object') ? d.emblem : null;
        if (emb) g.emblema = emblemaValido(emb, g.emblema);
        if (typeof d.motd === 'string') g.motd = cleanText(d.motd, 120);
        guildaMembroTocar(eu);
        salvar();
        if (antiga && antiga !== nome) avisarGuilda(antiga);
        avisarGuilda(nome);
        broadcast('chat', { from: 'Reinos', channel: 'geral', text: eu.name + ' fundou a guilda ' + nome + '.' }, socket);
        break;
      }
      case 'guild_invite': {
        const agora = Date.now();
        if (agora - eu.ultimoConvite < 3000) return;
        eu.ultimoConvite = agora;
        const alvo = acharOnline(d.targetName);
        if (!eu.guild) { enviar(socket, 'error', { message: 'Você ainda não tem guilda.' }); break; }
        if (!alvo || alvo === eu) { enviar(socket, 'error', { message: 'Jogador não encontrado online.' }); break; }
        alvo.convite = { de: eu.id, kind: 'guilda', guild: eu.guild, ate: agora + INVITE_TTL_MS };
        enviar(alvo.socket, 'invite', { from: eu.name, fromId: eu.id, kind: 'guilda', guild: eu.guild });
        break;
      }
      case 'guild_accept': {
        const conv = eu.convite; eu.convite = null;
        if (!conv || conv.kind !== 'guilda' || conv.ate < Date.now() || !conv.guild) {
          enviar(socket, 'error', { message: 'Convite expirado.' }); break;
        }
        const antiga = eu.guild;
        eu.guild = conv.guild;
        if (salvos[eu.id]) salvos[eu.id].guild = eu.guild;
        guildaMembroTocar(eu);
        salvar();
        if (antiga && antiga !== eu.guild) avisarGuilda(antiga);
        avisarGuilda(eu.guild);
        break;
      }
      case 'guild_leave': {
        const antiga = eu.guild;
        if (antiga) {
          const g = guildaExtra(antiga);
          if (g.founderId === eu.id) {
            const herdeiro = estadoGuilda(antiga).members.find(m => m.id !== eu.id && salvos[m.id] && salvos[m.id].guild === antiga);
            g.founderId = herdeiro ? herdeiro.id : null;
            g.founderName = herdeiro ? herdeiro.name : '';
          }
        }
        eu.guild = null;
        if (salvos[eu.id]) salvos[eu.id].guild = null;
        salvar();
        enviar(socket, 'guild_state', { name: null, level: 0, members: [] });
        if (antiga) avisarGuilda(antiga);
        break;
      }
      case 'hit': acertarInimigo(eu, d); break;
      case 'account_register': contaRegistrar(eu, d); break;
      case 'account_login': contaEntrar(eu, d); break;
      case 'account_session': contaSessao(eu, d); break;
      case 'cloud_put': nuvemGuardar(eu, d); break;
      case 'cloud_get': nuvemPegar(eu); break;
      case 'stats_report': registrarStats(eu, d); salvar(); break;
      case 'ranking_get': enviar(socket, 'ranking', { list: rankingTop() }); break;
      case 'party_code_create': codigoGrupoCriar(eu); break;
      case 'party_join_code': codigoGrupoEntrar(eu, d); break;
      case 'online_list': listaOnline(eu); break;
      case 'teleport_friend': teleportAmigo(eu, d); break;
      case 'pvp_invite': pvpConvidar(eu, d); break;
      case 'pvp_accept': pvpAceitar(eu); break;
      case 'pvp_hit': pvpAcertar(eu, d); break;
      case 'pvp_leave': if (eu.pvp) {
        if (eu.pvp.ranked) { let o = null; for (const j of clientes.values()) if (j.id === eu.pvp.oppId) o = j; pvpEncerrar(eu, o); }
        else pvpEncerrar(eu, null);
      } break;
      case 'dungeon_start': dungeonIniciar(eu, d); break;
      case 'tower_start': case 'torre_start': torreIniciar(eu, d); break;
      case 'dungeon_revive': dungeonReviver(eu); break;
      case 'guild_mural_post': guildMuralPostar(eu, d); break;
      case 'guild_info': guildInfoEnviar(eu); break;
      case 'season_ranking': seasonEnviar(eu); break;
      case 'invite_friend': conviteAmigo(eu, d); break;
      case 'telemetry': telemetriaRegistrar(eu, d); break;
      case 'cloud_versions': nuvemVersoesEnviar(eu); break;
      case 'cloud_restore': nuvemRestaurar(eu, d); break;
      case 'weekly_boss_info': enviar(socket, 'weekly_boss',
        { active: chefeSemanal ? 1 : 0, nextAt: proximoSabado19() }); break;
      case 'market_list': case 'market_sync': case 'market_deposit': case 'market_withdraw':
      case 'market_create': case 'market_cancel': case 'market_buy':
      case 'market_claim': case 'market_confirm': mercadoTratar(eu, msg.t, d); break;
      case 'friends_list': amigoLista(eu); break;
      case 'friend_add': amigoAdicionar(eu, d); break;
      case 'friend_remove': amigoRemover(eu, d); break;
      case 'party_link_create': linkGrupoCriar(eu); break;
      case 'voice_signal': vozSinalizar(eu, d); break;
      case 'presence': presencaTratar(eu, d); break;
      case 'account_recovery_setup': recuperacaoSetup(eu, d); break;
      case 'account_recovery_request': recuperacaoRequest(eu, d); break;
      case 'account_recovery_reset': recuperacaoReset(eu, d); break;
      case 'offline_sync': nuvemGuardar(eu, d, 'offline_sync'); break;
      case 'raid4_start': raid4Start(eu, d); break;
      case 'raid4_leave': raid4Leave(eu); break;
      case 'pvp_ranked_queue': pvpRankedQueue(eu, d); break;
      case 'pvp_ranked_cancel': pvpRankedCancel(eu); break;
      case 'pvp_ranking_get': pvpRankingEnviar(eu); break;
      case 'mail_send': correioEnviar(eu, d); break;
      case 'mail_list': correioLista(eu); break;
      case 'mail_claim': correioResgatar(eu, d); break;
      case 'guild_chest_info': bauGuildaInfo(eu); break;
      case 'guild_chest_deposit': bauGuildaDepositar(eu, d); break;
      case 'guild_chest_withdraw': bauGuildaSacar(eu, d); break;
      case 'trade_offer': trocaOferecer(eu, d); break;
      case 'trade_accept': trocaAceitar(eu); break;
      case 'trade_cancel': trocaCancelar(eu); break;
      case 'spectator_start': espectadorStart(eu, d); break;
      case 'spectator_stop': espectadorStop(eu); break;
      case 'arena_duel_invite': arenaDuelInvite(eu, d); break;
      case 'arena_duel_accept': arenaDuelAccept(eu); break;
      case 'arena_duel_leave': arenaDuelLeave(eu); break;
      case 'house_visit': visitaCasa(eu, d); break;
      case 'house_sync': casaSincronizar(eu, d.house || d);
        enviar(socket, 'houses', { list: listaCasas(), mine: eu.casa || null, lots: LOTES_CASA }); break;
      case 'houses_get': enviar(socket, 'houses', { list: listaCasas(), mine: eu.casa || null, lots: LOTES_CASA }); break;
      case 'pet_sync': petSincronizar(eu, d.pet || d); break;
      case 'guild_emblem': emblemaGuilda(eu, d); break;
      case 'guild_motd': guildaMotd(eu, d); break;
      case 'guild_role': guildaCargoMudar(eu, d); break;
      case 'title_sync': tituloSincronizar(eu, d.title); break;
      case 'equip_sync': authEquipamento(eu, { equip: d.equip, forca: d.forca });
        enviar(socket, 'event', { kind: 'equip_synced', setInfo: eu.setInfo || null }); break;
      case 'ping': enviar(socket, 'pong', {}); break;
    }
  }

  socket.on('data', (chunk) => {
    buffer = Buffer.concat([buffer, chunk]);
    if (buffer.length > MAX_FRAME * 2) return socket.destroy();
    while (buffer.length >= 2) {
      const fin = (buffer[0] & 0x80) !== 0;
      const rsv = buffer[0] & 0x70;
      const opcode = buffer[0] & 0x0f;
      const mascarado = (buffer[1] & 0x80) !== 0;
      let len = buffer[1] & 0x7f, pos = 2;
      if (len === 126) { if (buffer.length < 4) return; len = buffer.readUInt16BE(2); pos = 4; }
      else if (len === 127) { if (buffer.length < 10) return; len = Number(buffer.readBigUInt64BE(2)); pos = 10; }
      // RFC 6455: cliente SEMPRE mascara; RSV sem extensão negociada é erro;
      // frame de controle não fragmenta e tem no máx. 125 bytes
      if (!mascarado || rsv !== 0 || len > MAX_FRAME) return socket.destroy();
      if (opcode >= 8 && (!fin || len > 125)) return socket.destroy();
      if (buffer.length < pos + 4) return;
      const mascara = buffer.slice(pos, pos + 4); pos += 4;
      if (buffer.length < pos + len) return;
      let payload = buffer.slice(pos, pos + len);
      buffer = buffer.slice(pos + len);
      payload = Buffer.from(payload.map((b, i) => b ^ mascara[i % 4]));
      if (opcode === 8) { try { socket.write(Buffer.from([0x88, 0])); } catch {} return socket.end(); }
      if (opcode === 9) { // ping -> pong com o mesmo payload
        try { socket.write(Buffer.concat([Buffer.from([0x8a, payload.length]), payload])); } catch {}
        continue;
      }
      if (opcode === 10) { eu.ultimoVisto = Date.now(); continue; } // pong = vivo, mesmo com aba em segundo plano
      if (opcode === 1 || opcode === 2) { fragOp = opcode; fragPartes = [payload]; fragTam = len; }
      else if (opcode === 0 && fragOp !== null) { fragPartes.push(payload); fragTam += len; }
      else return socket.destroy();
      if (fragTam > MAX_FRAME) return socket.destroy();
      if (!fin) continue;
      const completo = Buffer.concat(fragPartes);
      const op = fragOp; fragOp = null; fragPartes = []; fragTam = 0;
      if (op !== 1) continue; // só texto JSON
      const agora = Date.now();
      if (agora - eu.janelaInicio > 1000) { eu.janelaInicio = agora; eu.msgsJanela = 0; }
      if (++eu.msgsJanela > 60) continue; // teto geral 60/s por conexão
      let msg; try { msg = JSON.parse(completo.toString()); } catch { continue; }
      try { tratar(msg); } catch (e) { console.error('erro tratando mensagem', e); }
    }
  });

  let saiu = false;
  const sair = () => {
    if (saiu) return; saiu = true;
    clearTimeout(eu.helloTimer);
    porIp.set(ip, Math.max(0, (porIp.get(ip) || 1) - 1));
    if (eu.id) {
      vozDesligar(eu);
      if (typeof protocolosNovosSair === 'function') protocolosNovosSair(eu);
      if (eu.pvp) {
        if (eu.pvp.ranked) { let o = null; for (const j of clientes.values()) if (j.id === eu.pvp.oppId) o = j; pvpEncerrar(eu, o); }
        else pvpEncerrar(eu, null);
      }
      sessoesGraca.set(eu.id, { partyId: eu.partyId, guild: eu.guild, x: eu.x, z: eu.z,
        convidadoPor: eu.convidadoPor || null, ate: Date.now() + 120000 });
      const reg = salvos[eu.id] || {};
      salvos[eu.id] = {
        name: eu.name, cls: eu.cls, level: eu.level,
        x: +eu.x.toFixed(2), z: +eu.z.toFixed(2), guild: eu.guild,
        casa: reg.casa || undefined,
        tokenHash: reg.tokenHash || null
      };
      salvar();
      sairDoGrupo(eu);
      if (porNome.get(eu.name.toLowerCase()) === eu) porNome.delete(eu.name.toLowerCase());
      broadcast('chat', { from: 'Reinos', channel: 'geral', text: eu.name + ' saiu dos Reinos.' }, socket);
      if (eu.guild) avisarGuilda(eu.guild);
    }
    clientes.delete(socket);
  };
  socket.on('close', sair);
  socket.on('error', sair);
});

let ultimoTick = Date.now(), tickSeq = 0;
setInterval(() => {
  let online = 0;
  const agora = Date.now();
  const dtReal = clamp((agora - ultimoTick) / 1000, TICK_MS / 1000, 0.15); ultimoTick = agora;
  for (const [s, j] of clientes) {
    if (j.id) online++;
    if (agora - j.ultimoVisto > IDLE_TIMEOUT_MS) { try { s.end(); } catch {} }
  }
  simularMundo(dtReal); /* dt real: atraso nao vira camera lenta/lag */
  if (online && (++tickSeq % SNAPSHOT_EVERY === 0)) for (const [s, j] of clientes) if (j.id) enviar(s, 'snapshot', snapshot(j)); /* 10 snapshots/s */
}, TICK_MS);
setInterval(() => { for (const pid of grupos.keys()) avisarGrupo(pid); }, 2000); // HP do grupo vivo
setInterval(() => { // heartbeat: ping WS a cada 25s; navegador responde pong sozinho
  for (const [s, j] of clientes) if (j.id && !s.destroyed && s.writable) {
    try { s.write(Buffer.from([0x89, 0])); } catch {}
  }
}, 25000);

servidor.listen(PORT, () => console.log('Reinos Voxel multiplayer (mundo compartilhado + contas/nuvem/ranking) na porta ' + PORT));
