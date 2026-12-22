# Reinos Voxel — Servidor Multiplayer (grátis)

Servidor WebSocket em Node puro, **sem dependências e sem custo**: sobe em
qualquer plano free só com `node server.js`, sem `npm install`.

**Pacote A (21/12/2026):** protocolo alinhado com o cliente do jogo —
envelope único `{v:1, t, seq, ts, d}` nos dois sentidos.

**Pacote E (21/12/2026): multiplayer de verdade**
- **Token secreto de conta guest**: o 1º `hello` reivindica o personagem
  (servidor guarda só o SHA-256); sem o token ninguém entra como você.
- **Nome de herói único** (registro persistente; colisão ganha sufixo e o
  nome final volta no `welcome`).
- **Chat moderado**: palavrão vira `***` (inclusive com acento), link e
  telefone não passam, anti-spam/repetição, canais geral/grupo/guilda
  roteados de verdade, denúncia com silêncio de 10 min após 3 denúncias.
- **Grupo** (máx. 4) e **guilda** com convite que expira em 60 s e aceite
  de verdade dos dois lados.
- **Servidor endurecido**: máscara RFC 6455 obrigatória, RSV/frames de
  controle validados, teto de tamanho, backpressure, rate-limit por tipo,
  teto de conexões total/por IP, prazo p/ `hello`, ociosidade, `Origin`
  opcional via env `ALLOWED_ORIGINS` (lista separada por vírgula).
  (Decisão: manter zero dependências em vez da lib `ws` — deploy free sem
  install; o parser foi endurecido e testado.)
- **Snapshot** com guilda, HP e flags de ação (ataque/defesa/habilidade/
  ultimate/esquiva/pulo/emote) p/ o avatar remoto animar.
- Teste real com clientes no formato exato do jogo:
  `node teste-protocolo.js` → **29/29** em 21/12/2026 (usa arquivo de
  jogadores temporário via env `JOGADORES_FILE`, não suja o real).

## Rodar local (teste)
```
node server.js           # porta 8080 (ou $PORT)
node teste-protocolo.js  # sobe o servidor numa porta de teste e valida tudo
```

## Hospedar grátis (conferir termos atuais do plano free)
- **Render** (free web service): sobe esta pasta, comando `node server.js`.
  Obs.: plano free hiberna sem uso (1ª conexão demora ~1 min — o cliente
  tenta sozinho por até ~2 min) e o disco é efêmero — `jogadores.json`
  pode zerar num restart (personagens seriam reivindicados de novo no
  próximo login; o progresso do jogo fica no aparelho de cada um).
- Depois de hospedar: no jogo, tela MULTIPLAYER → endereço
  `wss://SEU-SERVIDOR` → CONECTAR (fica salvo no aparelho). Quando o
  endereço existir, ele também entra como padrão no código do jogo
  (`MP_DEFAULT_URL`) e o jogador só toca CONECTAR.

## Limites honestos (decisão do item 94)
- Compartilhado hoje: presença, movimento validado no servidor, ações
  animadas, HP, chat moderado, grupo e guilda.
- **Inimigos/chefões/loot/XP ainda são locais** de cada jogador: lutar no
  mesmo monstro juntos exige o servidor simulando o mundo — próximo salto,
  não fingido nesta etapa. O jogo solo não depende do servidor.
- Identidade é guest com token do aparelho (sem e-mail/senha): trocar de
  aparelho sem o token = personagem novo no servidor (o save do jogo vai
  pelo EXPORTAR/IMPORTAR, que não carrega token nem IDs).
- Persistência em arquivo JSON atômico (trocar por banco quando crescer).

## 12 melhorias (2026-12-21) — mundo compartilhado de verdade
- **Monstros e chefões simulados no servidor**: diretor de spawn justo
  (teto 8 perto de cada jogador, nascimento a cada 2,2s longe do herói,
  aggro 11,5, leash 21/40 da casa/14s, máx. 6 perseguidores), 4 chefões
  nas arenas com respawn de 4 min, dano validado (distância + teto por
  nível + rate-limit), morte com recompensa p/ quem matou e XP dividido
  com o grupo. Masmorra/torre seguem locais de cada jogador.
- **Contas**: usuário+senha (scrypt com salt, sessão de 30 dias com hash),
  rate-limit de login. Sem e-mail/recuperação por enquanto.
- **Save na nuvem**: por conta (ou por personagem), com proteção contra
  sobrescrever save mais novo. **Ranking**: nível/poder/abates/chefões/
  Torre/masmorras (só sobe, com tetos anti-trapaça básicos).
- **Grupo por código** de 6 letras (10 min) + HP dos aliados no
  `party_state`. **Evento mundial agendado** a cada 20 min (invasão/
  chefão errante/chuva de cristais) com chefão de evento escalado.
- Persistência v2 no mesmo `jogadores.json` (chars+contas+nuvem+stats);
  formato antigo migra sem perder personagens. No Render free o disco é
  efêmero: contas/nuvem podem zerar num restart — progresso local do
  aparelho continua sendo a cópia principal.
- Testes: `node teste-protocolo.js` 29/29 e `node teste-12-melhorias.js`
  19/19 (2 clientes reais) em 2026-12-21.
- **Deploy**: subir o `server.js` novo em
  `servidor-render/pacote-render/` no GitHub (pacote pronto em
  `../servidor-render.zip`) e Manual Deploy no Render. Cliente novo com
  servidor antigo segue solo nos monstros (sem quebrar); cliente antigo
  com servidor novo ignora as mensagens novas.
