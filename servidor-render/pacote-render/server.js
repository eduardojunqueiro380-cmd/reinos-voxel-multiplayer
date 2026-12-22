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
const TICK_MS = 100;               // 10 snapshots/segundo
const WORLD = 298;                 // limite do mapa (±298, igual ao cliente)
const MAX_FRAME = 262144; /* save na nuvem cabe numa mensagem */           // mesmo teto do cliente (NET_MAX_MSG)
const CLASS_SPEED = { guerreiro: 6.3, patrulheiro: 7.0, duelista: 7.9, mago: 6.6 };
const SPEED_TOLERANCE = 1.45;      // folga p/ bônus de velocidade legítimos
const SPAWN = { x: 0, z: 182 };    // vila do Vale (spawn do cliente)
const MAX_CONN = 200;              // teto total de conexões
const MAX_CONN_IP = 5;             // teto por IP (família/casa ok, flood não)
const HELLO_TIMEOUT_MS = 10000;    // conectou e não disse hello: cai
const IDLE_TIMEOUT_MS = 90000;     // sem nenhuma mensagem: cai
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
setInterval(salvar, 15000);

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
function snapshot() {
  const players = [];
  for (const j of clientes.values()) {
    if (!j.id) continue;
    players.push({
      id: j.id, name: j.name, cls: j.cls, guild: j.guild || '',
      x: +j.x.toFixed(2), z: +j.z.toFixed(2), angle: +j.angle.toFixed(3),
      level: j.level, hp: j.hp, maxHp: j.maxHp,
      attack: !!j.flags.attack, block: !!j.flags.block, skill: !!j.flags.skill,
      ult: !!j.flags.ult, dash: !!j.flags.dash, jump: !!j.flags.jump, emote: !!j.flags.emote
    });
  }
  return { players, enemies: listaInimigos(), nextEventAt: proximoEventoEm, eventName: eventoAtual ? eventoAtual.nome : null };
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
  const g = grupos.get(j.partyId);
  const pid = j.partyId; j.partyId = null;
  if (g) { g.delete(j); if (g.size) avisarGrupo(pid); else grupos.delete(pid); }
  enviar(j.socket, 'party_state', { id: null, members: [] });
}
function membrosGuilda(nome) {
  const out = [];
  for (const j of clientes.values()) if (j.id && j.guild === nome) out.push({ id: j.id, name: j.name, level: j.level });
  return out;
}
function avisarGuilda(nome) {
  const st = { name: nome, members: membrosGuilda(nome) };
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
  { cx: 0, cz: 148, lvlMin: 1, lvlMax: 25, bossLevel: 25, bossHome: [80, 216], bossType: 'orc', bossName: 'GROTH, O SAQUEADOR',
    enemies: ['slime','goblin','boar','frog','shroom','bandit','bat','spider','rat','zombie','wildfox','harpy','treant','thornboar','valeArcher','scarecrow','bee','snail'] },
  { cx: -156, cz: 0, lvlMin: 20, lvlMax: 50, bossLevel: 50, bossHome: [-76, -72], bossType: 'wolf', bossName: 'PRESA BRANCA, A RAINHA',
    enemies: ['wolf','frostwolf','skeleton','iceimp','yeti','icegolem','frostmage','bear','frostbat','viking','frostwraith','snowspider','penguin','mammoth','owl'] },
  { cx: 156, cz: 0, lvlMin: 45, lvlMax: 75, bossLevel: 75, bossHome: [236, -72], bossType: 'golem', bossName: 'FORJA VIVA, O COLOSSO',
    enemies: ['imp','orc','scorpion','magmaslime','lavabat','golem','hellhound','firemage','minotaur','bombimp','obsidiangolem','ashmage','salamander','crab','phoenix'] },
  { cx: 0, cz: -156, lvlMin: 70, lvlMax: 100, bossLevel: 100, bossHome: [0, -236], bossType: 'boss', bossName: 'GUARDIÃO DO CRISTAL',
    enemies: ['cultist','darkknight','wraith','voidspider','voidimp','crystalgolem','vampire','lich','shadowwolf','crystalspider','deathknight','voiddrake','voidpriest','voideye','lantern','serpent'] }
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
  voideye:[182,3.9,29,104,1],lantern:[152,3.4,27,98,1],serpent:[305,4.8,32,128]
};
const SPAWN_SRV = { capPerto: 8, capTotal: 40, intervalo: 2.2, aggro: 11.5, leashDist: 21, leashCasa: 40, perseguidores: 6, persegueMax: 14 };
const inimigos = new Map();       // id -> monstro simulado
let inimigoSeq = 0, spawnAcum = 0;
const chefaoRespawn = [0, 0, 0, 0];
const codigosGrupo = new Map();   // codigo -> {partyId, donoId, ate}
let eventoAtual = null;
function proximoSlotEvento(t) { const slot = 20 * 60 * 1000; return Math.ceil((t + 1) / slot) * slot; }
let proximoEventoEm = proximoSlotEvento(Date.now());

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
  const level = clamp(Math.floor(opts.level) || zn.lvlMin, 1, 100);
  const escala = Math.pow(1.052, Math.min(level, 45) - 1) * Math.pow(1.034, Math.max(0, level - 45));
  const hpMul = opts.boss ? (type === 'boss' ? 5.2 : 9) : (opts.elite ? 3.4 : 1);
  const e = {
    id: 'srv-' + (++inimigoSeq), type, x, z, homeX: x, homeZ: z, angle: Math.random() * 6.28,
    level, region, elite: !!opts.elite, boss: !!opts.boss, bossZone: opts.bossZone !== undefined ? opts.bossZone : -1,
    name: opts.name || type, ranged: !!t[4],
    hp: Math.round(t[0] * escala * hpMul), maxHp: Math.round(t[0] * escala * hpMul),
    speed: t[1] * (0.9 + Math.random() * 0.2), dmg: t[2] * (1 + (level - 1) * 0.10) * (opts.boss ? 1.25 : opts.elite ? 1.22 : 1),
    xp: Math.round(t[3] * (1 + (level - 1) * 0.55) * (opts.boss ? 4 : opts.elite ? 2.2 : 1)),
    aggro: false, alvoId: null, chaseT: 0, atkCd: 0.6, wanderA: Math.random() * 6.28, wanderT: 2, evento: !!opts.evento
  };
  inimigos.set(e.id, e);
  return e;
}
function listaInimigos() {
  const out = [];
  for (const e of inimigos.values()) {
    out.push({ id: e.id, type: e.type, x: +e.x.toFixed(2), z: +e.z.toFixed(2), angle: +e.angle.toFixed(2),
      hp: Math.ceil(e.hp), maxHp: e.maxHp, level: e.level, region: e.region,
      elite: e.elite ? 1 : 0, boss: e.boss ? 1 : 0, name: e.name, aggro: e.aggro ? 1 : 0 });
    if (out.length >= 64) break;
  }
  return out;
}
function jogadoresOnline() { return [...clientes.values()].filter(j => j.id); }
function diretorSpawn(dt) {
  spawnAcum += dt;
  if (spawnAcum < SPAWN_SRV.intervalo) return;
  spawnAcum = 0;
  const js = jogadoresOnline();
  if (!js.length || inimigos.size >= SPAWN_SRV.capTotal) return;
  for (const j of js) {
    if (inimigos.size >= SPAWN_SRV.capTotal) break;
    if (Math.hypot(j.x - SAFE.x, j.z - SAFE.z) < SAFE.r + 6) continue;   // vila: paz
    let perto = 0;
    for (const e of inimigos.values()) if (!e.boss && Math.hypot(e.x - j.x, e.z - j.z) < 35) perto++;
    if (perto >= SPAWN_SRV.capPerto) continue;
    for (let tent = 0; tent < 12; tent++) {
      const a = Math.random() * Math.PI * 2, r = 20 + Math.random() * 10;  // nasce longe: sem aggro instantaneo
      const x = clamp(j.x + Math.cos(a) * r, -296, 296), z = clamp(j.z + Math.sin(a) * r, -296, 296);
      if (Math.hypot(x - SAFE.x, z - SAFE.z) < SAFE.r + 7) continue;
      const region = regiaoSrv(x, z), zn = ZONAS_SRV[region];
      if (Math.hypot(x - zn.cx, z - zn.cz) > 106) continue;
      const type = zn.enemies[Math.floor(Math.random() * zn.enemies.length)];
      const level = clamp(Math.min(zn.lvlMax, Math.max(zn.lvlMin, j.level + Math.floor(Math.random() * 5) - 2)), 1, 100);
      criarInimigo(type, x, z, { region, level, elite: Math.random() < 0.045 });
      break;                                                                // um por jogador por ciclo: sem enxame
    }
  }
}
function garantirChefoes() {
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
    const nivelMedio = clamp(Math.round(js.reduce((a, j) => a + j.level, 0) / js.length), 1, 100);
    const chefe = criarInimigo(nivelMedio >= 45 ? 'golem' : 'orc', 0, 104,
      { region: 0, level: clamp(nivelMedio + 3, 1, 100), elite: true, evento: true, name: '★ ' + nome });
    chefe.hp = chefe.maxHp = Math.round(chefe.maxHp * (1 + js.length * 0.6));
    for (let i = 0; i < Math.min(4, 1 + js.length); i++) {
      const a = i / 4 * Math.PI * 2;
      criarInimigo('goblin', Math.sin(a) * 8, 104 + Math.cos(a) * 8, { region: 0, level: nivelMedio, evento: true });
    }
  }
}
function simularMundo(dt) {
  garantirChefoes();
  eventoAgendado();
  if (eventoAtual && Date.now() > eventoAtual.ate) eventoAtual = null;
  const js = jogadoresOnline();
  if (!js.length) return;
  diretorSpawn(dt);
  const perseguidores = {};
  for (const e of inimigos.values()) if (e.aggro && e.alvoId) perseguidores[e.alvoId] = (perseguidores[e.alvoId] || 0) + 1;
  for (const e of [...inimigos.values()]) {
    // alvo: jogador vivo mais perto
    let alvo = null, dAlvo = 1e9;
    for (const j of js) {
      if (j.hp <= 0) continue;
      const d = Math.hypot(j.x - e.x, j.z - e.z);
      if (d < dAlvo) { dAlvo = d; alvo = j; }
    }
    const alvoSeguro = alvo && Math.hypot(alvo.x - SAFE.x, alvo.z - SAFE.z) < SAFE.r;
    const dCasa = Math.hypot(e.x - e.homeX, e.z - e.homeZ);
    if (!e.aggro && alvo && !alvoSeguro && dAlvo < (e.boss ? 24 : SPAWN_SRV.aggro)) {
      if (e.boss || (perseguidores[alvo.id] || 0) < SPAWN_SRV.perseguidores) {
        e.aggro = true; e.alvoId = alvo.id; e.chaseT = 0;
        perseguidores[alvo.id] = (perseguidores[alvo.id] || 0) + 1;
      }
    }
    if (e.aggro) {
      e.chaseT += dt;
      const desistir = !alvo || alvoSeguro || dAlvo > (e.boss ? 46 : SPAWN_SRV.leashDist) ||
        (!e.boss && dCasa > SPAWN_SRV.leashCasa) || (!e.boss && e.chaseT > SPAWN_SRV.persegueMax && dAlvo > 5);
      if (desistir) { e.aggro = false; e.alvoId = null; e.chaseT = 0; if (e.boss) e.hp = e.maxHp; }
    }
    e.atkCd -= dt;
    let vx = 0, vz = 0, andando = false;
    if (e.aggro && alvo) {
      const dx = alvo.x - e.x, dz = alvo.z - e.z, d = Math.max(0.01, dAlvo);
      e.angle = Math.atan2(dx, dz);
      const parar = e.ranged ? 8.5 : (e.boss ? 2.6 : 1.8);
      if (d > parar) { vx = dx / d * e.speed; vz = dz / d * e.speed; andando = true; }
      else if (e.ranged && d < 5) { vx = -dx / d * e.speed * 0.8; vz = -dz / d * e.speed * 0.8; andando = true; }
      const alcance = e.ranged ? 11 : (e.boss ? 3.4 : 2.3);
      if (d < alcance && e.atkCd <= 0 && !alvoSeguro) {
        e.atkCd = e.ranged ? 2.1 : 1.15;
        enviar(alvo.socket, 'event', { kind: 'enemy_hit', dmg: Math.round(e.dmg), from: e.name, ranged: e.ranged ? 1 : 0 });
      }
    } else if (dCasa > 3) {
      const dx = e.homeX - e.x, dz = e.homeZ - e.z, d = Math.max(0.01, dCasa);
      vx = dx / d * e.speed * 0.55; vz = dz / d * e.speed * 0.55; e.angle = Math.atan2(dx, dz); andando = true;
      if (!e.boss && e.hp < e.maxHp) e.hp = Math.min(e.maxHp, e.hp + e.maxHp * 0.04 * dt);
    } else {
      e.wanderT -= dt;
      if (e.wanderT <= 0) { e.wanderT = 1.5 + Math.random() * 2; e.wanderA = Math.random() * 6.28; }
      vx = Math.sin(e.wanderA) * e.speed * 0.3; vz = Math.cos(e.wanderA) * e.speed * 0.3;
      e.angle = e.wanderA; andando = true;
    }
    if (andando) {
      e.x = clamp(e.x + vx * dt, -296, 296);
      e.z = clamp(e.z + vz * dt, -296, 296);
      const sd = Math.hypot(e.x - SAFE.x, e.z - SAFE.z);
      if (!e.boss && sd < SAFE.r + 1.1 && sd > 0.01) {
        e.x = SAFE.x + (e.x - SAFE.x) / sd * (SAFE.r + 1.1);
        e.z = SAFE.z + (e.z - SAFE.z) / sd * (SAFE.r + 1.1);
        e.aggro = false; e.alvoId = null;
      }
    }
    // longe de todo mundo e sem dono: some p/ liberar o teto (chefao fica)
    if (!e.boss && !e.evento && dAlvo > 75) inimigos.delete(e.id);
  }
}
function acertarInimigo(eu, d) {
  const agora = Date.now();
  if (agora - (eu.ultimoHit || 0) < 70) return;                    // teto ~14 golpes/s
  eu.ultimoHit = agora;
  const e = inimigos.get(String(d.id || ''));
  if (!e) return;
  if (Math.hypot(e.x - eu.x, e.z - eu.z) > 17) return;            // longe demais: nao acerta
  if (Math.hypot(eu.x - SAFE.x, eu.z - SAFE.z) < SAFE.r) return;  // vila segura: sem combate
  const teto = 1500 + eu.level * 350;
  const dmg = clamp(Math.round(+d.dmg) || 0, 0, teto);
  if (dmg <= 0) return;
  e.hp -= dmg;
  e.aggro = true; e.alvoId = eu.id; e.chaseT = 0;
  if (e.hp > 0) return;
  inimigos.delete(e.id);
  if (e.boss && e.bossZone >= 0) chefaoRespawn[e.bossZone] = Date.now() + 240000;
  const ouro = Math.round((4 + e.level * 1.6) * (e.boss ? 30 : e.elite ? 6 : 1));
  broadcast('event', { kind: 'enemy_died', id: e.id, killerId: eu.id, killerName: eu.name,
    name: e.name, type: e.type, level: e.level, region: e.region, boss: e.boss ? 1 : 0, elite: e.elite ? 1 : 0,
    xp: e.xp, gold: ouro, x: +e.x.toFixed(1), z: +e.z.toFixed(1) });
  // grupo divide XP (50% p/ cada aliado perto)
  if (eu.partyId) {
    for (const j of grupos.get(eu.partyId) || []) {
      if (j !== eu && Math.hypot(j.x - e.x, j.z - e.z) < 45) {
        enviar(j.socket, 'event', { kind: 'xp_share', xp: Math.round(e.xp * 0.5), from: eu.name });
      }
    }
  }
  const st = statsRank[eu.id] || {};
  registrarStats(eu, { kills: (st.kills || 0) + 1, bosses: (st.bosses || 0) + (e.boss ? 1 : 0) });
  salvar();
}
/* ---- contas, nuvem, ranking, codigo de grupo ---- */
const tentativasLogin = new Map();
function usuarioOk(u) { return typeof u === 'string' && /^[a-z0-9_.-]{3,20}$/.test(u.toLowerCase()); }
function hashSenha(senha, salt) { return crypto.scryptSync(String(senha), salt, 64).toString('hex'); }
function novaSessao(conta) {
  const token = crypto.randomBytes(32).toString('hex');
  conta.sessionHash = hashToken(token);
  conta.sessionExp = Date.now() + 30 * 24 * 3600 * 1000;
  return token;
}
function contaRegistrar(eu, d) {
  const user = String(d.user || '').toLowerCase(), pass = String(d.pass || '');
  if (!usuarioOk(user)) return enviar(eu.socket, 'error', { message: 'Usuário inválido: 3 a 20 letras/números.' });
  if (pass.length < 6 || pass.length > 72) return enviar(eu.socket, 'error', { message: 'Senha precisa de 6 a 72 caracteres.' });
  if (contas[user]) return enviar(eu.socket, 'error', { message: 'Esse usuário já existe. Toque ENTRAR.' });
  const salt = crypto.randomBytes(16).toString('hex');
  contas[user] = { salt, hash: hashSenha(pass, salt), charId: eu.id, criadaEm: Date.now() };
  eu.contaUser = user;
  const token = novaSessao(contas[user]);
  salvar();
  enviar(eu.socket, 'account', { user, session: token, charId: eu.id, cloud: metaNuvem(user) });
}
function contaEntrar(eu, d) {
  const user = String(d.user || '').toLowerCase(), pass = String(d.pass || '');
  const chave = eu.ip + ':' + user, agora = Date.now();
  const tent = (tentativasLogin.get(chave) || []).filter(t => agora - t < 10 * 60 * 1000);
  if (tent.length >= 8) return enviar(eu.socket, 'error', { message: 'Muitas tentativas. Espere 10 minutos.' });
  const conta = contas[user];
  let ok = false;
  if (conta && pass.length >= 6 && pass.length <= 72) {
    const a = Buffer.from(conta.hash), b = Buffer.from(hashSenha(pass, conta.salt));
    ok = a.length === b.length && crypto.timingSafeEqual(a, b);
  }
  if (!ok) {
    tent.push(agora); tentativasLogin.set(chave, tent);
    return enviar(eu.socket, 'error', { message: 'Usuário ou senha não conferem.' });
  }
  tentativasLogin.delete(chave);
  conta.charId = eu.id;
  eu.contaUser = user;
  const token = novaSessao(conta);
  salvar();
  enviar(eu.socket, 'account', { user, session: token, charId: eu.id, cloud: metaNuvem(user) });
}
function contaSessao(eu, d) {
  const user = String(d.user || '').toLowerCase(), conta = contas[user];
  if (!conta || !conta.sessionHash || conta.sessionExp < Date.now() || !tokenOk(conta.sessionHash, d.session)) {
    return enviar(eu.socket, 'error', { message: 'Sessão da conta expirou. Entre com usuário e senha.' });
  }
  eu.contaUser = user;
  enviar(eu.socket, 'account', { user, session: d.session, charId: conta.charId, cloud: metaNuvem(user) });
}
function chaveNuvem(eu) { return eu.contaUser ? 'conta:' + eu.contaUser : 'char:' + eu.id; }
function metaNuvem(user) {
  const n = nuvem['conta:' + user];
  return n ? { savedAt: n.savedAt, level: n.level, cls: n.cls } : null;
}
function nuvemGuardar(eu, d) {
  const save = typeof d.save === 'string' ? d.save : '';
  if (!save || save.length > 240000) return enviar(eu.socket, 'error', { message: 'Save grande demais p/ nuvem.' });
  let parsed; try { parsed = JSON.parse(save); } catch { return enviar(eu.socket, 'error', { message: 'Save inválido.' }); }
  if (!parsed || typeof parsed !== 'object' || !parsed.cls) return enviar(eu.socket, 'error', { message: 'Save inválido.' });
  const chave = chaveNuvem(eu);
  const savedAt = clamp(Math.floor(+d.savedAt) || Date.now(), 0, Date.now() + 60000);
  const atual = nuvem[chave];
  if (atual && atual.savedAt > savedAt && !d.force) {
    return enviar(eu.socket, 'cloud', { ok: 0, savedAt: atual.savedAt, level: atual.level, cls: atual.cls,
      message: 'A nuvem tem um save mais novo (' + new Date(atual.savedAt).toLocaleString('pt-BR') + '). Baixe ele antes.' });
  }
  nuvem[chave] = { save, savedAt, level: clamp(Math.floor(+parsed.level) || 1, 1, 100), cls: String(parsed.cls).slice(0, 20) };
  salvar();
  enviar(eu.socket, 'cloud', { ok: 1, savedAt, level: nuvem[chave].level, cls: nuvem[chave].cls });
}
function nuvemPegar(eu) {
  const n = nuvem[chaveNuvem(eu)];
  if (!n) return enviar(eu.socket, 'error', { message: 'Nenhum save na nuvem ainda. Toque ENVIAR SAVE P/ NUVEM.' });
  enviar(eu.socket, 'cloud_save', { save: n.save, savedAt: n.savedAt, level: n.level, cls: n.cls });
}
function registrarStats(eu, d) {
  const atual = statsRank[eu.id] || {};
  const num = (v, max, padrao) => Number.isFinite(+v) ? clamp(Math.floor(+v), 0, max) : (padrao || 0);
  statsRank[eu.id] = {
    name: eu.name, cls: eu.cls,
    level: Math.max(atual.level || 0, num(d.level, 100, eu.level)),
    kills: Math.max(atual.kills || 0, num(d.kills, 10000000, atual.kills)),
    bosses: Math.max(atual.bosses || 0, num(d.bosses, 100000, atual.bosses)),
    tower: Math.max(atual.tower || 0, num(d.tower, 100000, atual.tower)),
    dungeons: Math.max(atual.dungeons || 0, num(d.dungeons, 100000, atual.dungeons)),
    power: Math.max(atual.power || 0, num(d.power, 1000000, atual.power)),
    updatedAt: Date.now()
  };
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
  const codigo = String(d.code || '').toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 6);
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

const servidor = http.createServer((req, res) => {
  let online = 0;
  for (const j of clientes.values()) if (j.id) online++;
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
        if (j !== eu && j.id === charId) { try { s.end(); } catch {} }
      }
      const ch = (d.character && typeof d.character === 'object') ? d.character : {};
      eu.id = charId;
      eu.accountId = cleanId(d.accountId);
      const nomePedido = cleanName(d.name) || cleanName(ch.name) || 'Herói';
      eu.name = nomeUnico(nomePedido, charId);
      eu.cls = CLASS_SPEED[ch.cls] ? ch.cls : 'guerreiro';
      // nivel real: hello sem nivel nao rebaixa quem ja tinha nivel salvo
      eu.level = (ch.level != null && Number.isFinite(+ch.level) && +ch.level > 0)
        ? clamp(Math.floor(+ch.level), 1, 100)
        : clamp(Math.floor(+(salvo && salvo.level)) || 1, 1, 100);
      eu.maxHp = clamp(Math.floor(+ch.maxHp) || 100, 1, 100000);
      eu.hp = clamp(Math.floor(+ch.hp) || eu.maxHp, 0, eu.maxHp);
      eu.angle = Number.isFinite(+ch.angle) ? +ch.angle : Math.PI;
      if (salvo && Number.isFinite(salvo.x)) { eu.x = clamp(salvo.x, -WORLD, WORLD); eu.z = clamp(salvo.z, -WORLD, WORLD); }
      else if (Number.isFinite(+ch.x)) { eu.x = clamp(+ch.x, -WORLD, WORLD); eu.z = clamp(+ch.z, -WORLD, WORLD); }
      eu.guild = (salvo && cleanName(salvo.guild)) || null;
      porNome.set(eu.name.toLowerCase(), eu);
      // reivindica/atualiza o registro (hash do token, nunca o token)
      salvos[eu.id] = {
        name: eu.name, cls: eu.cls, level: eu.level,
        x: +eu.x.toFixed(2), z: +eu.z.toFixed(2), guild: eu.guild,
        tokenHash: (typeof d.token === 'string' && d.token.length >= 16)
          ? hashToken(d.token) : (salvo && salvo.tokenHash) || null
      };
      registrarStats(eu, { level: eu.level, power: clamp(Math.floor(+ch.power) || 0, 0, 1000000) });
      salvar();
      clearTimeout(eu.helloTimer);
      enviar(socket, 'welcome', {
        sessionId: crypto.randomUUID(), playerId: eu.id, name: eu.name,
        level: eu.level, cls: eu.cls,
        partyId: eu.partyId, guild: eu.guild, x: eu.x, z: eu.z,
        shared: true, serverTime: Date.now(), nextEventAt: proximoEventoEm
      });
      broadcast('chat', { from: 'Reinos', channel: 'geral', text: eu.name + ' entrou nos Reinos.' }, socket);
      enviar(socket, 'snapshot', snapshot());
      if (eu.guild) avisarGuilda(eu.guild);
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
        eu.flags = { attack: !!d.attack, block: !!d.block, skill: !!d.skill, ult: !!d.ult, dash: !!d.dash, jump: !!d.jump, emote: !!d.emote };
        // null/ausente NAO vira 0/1: so atualiza com numero valido
        if (d.maxHp != null && Number.isFinite(+d.maxHp) && +d.maxHp > 0) eu.maxHp = clamp(Math.floor(+d.maxHp), 1, 100000);
        if (d.level != null && Number.isFinite(+d.level) && +d.level > 0) {
          const novoNivel = clamp(Math.floor(+d.level), 1, 100);
          if (novoNivel !== eu.level) { eu.level = novoNivel; registrarStats(eu, { level: eu.level }); }
        }
        if (d.hp != null && Number.isFinite(+d.hp)) eu.hp = clamp(Math.floor(+d.hp), 0, eu.maxHp);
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
        }
        break;
      }
      case 'action': {
        eu.flags = { attack: !!d.attack, block: !!d.block, skill: !!d.skill, ult: !!d.ult, dash: !!d.dash, jump: !!d.jump, emote: !!d.emote };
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
        const alvo = porNome.get(String(d.targetName || '').toLowerCase());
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
        const alvo = porNome.get(String(d.targetName || '').toLowerCase());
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
        const antiga = eu.guild;
        eu.guild = nome;
        if (salvos[eu.id]) salvos[eu.id].guild = nome;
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
        const alvo = porNome.get(String(d.targetName || '').toLowerCase());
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
        salvar();
        if (antiga && antiga !== eu.guild) avisarGuilda(antiga);
        avisarGuilda(eu.guild);
        break;
      }
      case 'guild_leave': {
        const antiga = eu.guild;
        eu.guild = null;
        if (salvos[eu.id]) salvos[eu.id].guild = null;
        salvar();
        enviar(socket, 'guild_state', { name: null, members: [] });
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
      if (opcode === 10) continue;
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
      const reg = salvos[eu.id] || {};
      salvos[eu.id] = {
        name: eu.name, cls: eu.cls, level: eu.level,
        x: +eu.x.toFixed(2), z: +eu.z.toFixed(2), guild: eu.guild,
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

setInterval(() => {
  let online = 0;
  const agora = Date.now();
  for (const [s, j] of clientes) {
    if (j.id) online++;
    if (agora - j.ultimoVisto > IDLE_TIMEOUT_MS) { try { s.end(); } catch {} }
  }
  simularMundo(TICK_MS / 1000);
  if (online) broadcast('snapshot', snapshot());
}, TICK_MS);
setInterval(() => { for (const pid of grupos.keys()) avisarGrupo(pid); }, 2000); // HP do grupo vivo

servidor.listen(PORT, () => console.log('Reinos Voxel multiplayer (mundo compartilhado + contas/nuvem/ranking) na porta ' + PORT));
