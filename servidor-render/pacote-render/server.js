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
const MAX_FRAME = 65536;           // mesmo teto do cliente (NET_MAX_MSG)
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
let salvos = {};
try { salvos = JSON.parse(fs.readFileSync(SAVE_FILE, 'utf8')) || {}; } catch { salvos = {}; }
let salvando = false, salvarPendente = false;
function salvar() {
  if (salvando) { salvarPendente = true; return; }
  salvando = true;
  const tmp = SAVE_FILE + '.tmp';
  fs.writeFile(tmp, JSON.stringify(salvos), (err) => {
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
  return { players, enemies: [] }; // inimigos compartilhados = próximo salto (94), não fingido
}
function estadoGrupo(partyId) {
  const membros = [...(grupos.get(partyId) || [])].map(j => ({ id: j.id, name: j.name, level: j.level }));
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
      eu.level = clamp(Math.floor(+ch.level) || 1, 1, 100);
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
      salvar();
      clearTimeout(eu.helloTimer);
      enviar(socket, 'welcome', {
        sessionId: crypto.randomUUID(), playerId: eu.id, name: eu.name,
        partyId: eu.partyId, guild: eu.guild, x: eu.x, z: eu.z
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
        if (Number.isFinite(+d.hp)) eu.hp = clamp(Math.floor(+d.hp), 0, eu.maxHp);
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
  if (online) broadcast('snapshot', snapshot());
}, TICK_MS);

servidor.listen(PORT, () => console.log('Reinos Voxel multiplayer (protocolo v1, Pacote E) na porta ' + PORT));
