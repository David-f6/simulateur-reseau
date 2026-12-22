// Moteur réseau : trames, commutation, STP, ARP, VRRP, OSPF, ICMP. Aucune dépendance au navigateur.
// Les minuteries gardent les rapports réels (dead = 4 × hello) mais sont raccourcies.
const T = { hop: .35, hello: 2, dead: 8, wait: 4, spf: .5, rxmt: 2, stp: 1, adv: 1, arp: 8, ping: 20 };
const BC = "ff:ff:ff:ff:ff:ff", MC5 = "01:00:5e:00:00:05", MC18 = "01:00:5e:00:00:12", h2 = n => n.toString(16).padStart(2, "0");
const ip2n = s => s.split(".").reduce((a, b) => a * 256 + +b, 0), n2ip = n => [24, 16, 8, 0].map(k => Math.floor(n / 2 ** k) % 256).join(".");
const isIp = s => /^\d{1,3}(\.\d{1,3}){3}$/.test(s) && s.split(".").every(x => +x < 256), inNet = (ip, net) => { const [a, l] = net.split("/"), k = 2 ** (32 - l); return Math.floor(ip2n(ip) / k) === Math.floor(ip2n(a) / k); };
class Net {
  constructor(t = { nodes: [], links: [] }) {
    this.t = 0; this.fr = []; this.log = []; this.cap = []; this.tap = null; this.stats = { sent: 0, ok: 0, lost: 0, rtt: 0 }; this.jobs = []; this.O = {}; this.V = {}; this.mac = {}; this.arp = {}; this.wait = {}; this.fw = new Set(); this.seqs = {}; this.ses = {}; this.sid = 1; this.flows = []; this.fib = {};
    this.nodes = t.nodes.map(n => ({ up: true, prio: 100, ...n })); this.links = t.links.map(l => ({ up: true, cost: 10, ...l })); for (const l of this.links) l.vlan ??= this.defVlan(l); this.id = 1 + Math.max(0, ...this.nodes.map(n => n.id), ...this.links.map(l => l.id));
    this.plan(); this.stp(); for (let i = 0; i < 700 && this.nodes.length; i++) this.step(.05); this.log = []; this.cap = [];
  }
  node(i) { return this.nodes.find(n => n.id === i); } link(i) { return this.links.find(l => l.id === i); }
  sw(i) { return this.node(i)?.type === "switch"; } on(l) { return !!l && l.up && this.node(l.a).up && this.node(l.b).up; } far(l, n) { return l.a === n ? l.b : l.a; }
  say(s) { this.log.unshift({ t: this.t, s }); if (this.log.length > 80) this.log.pop(); }
  defVlan(l) { const a = this.sw(l.a), b = this.sw(l.b); return a && b ? 0 : a || b ? 1 : null; } // 0 = trunk, null = lien routé
  pname(n, l) { return (this.node(n).type === "pc" ? "eth" : "Gi0/") + this.links.filter(x => x.a === n || x.b === n).findIndex(x => x.id === l); }
  carry(l, v) { return l.vlan === 0 || l.vlan === v; }
  plan() {
    const old = new Map((this.ifs || []).map(i => [i.k, i])), S = [], used = new Set(); let p2p = 0;
    for (const l of this.links) if (!this.sw(l.a) && !this.sw(l.b)) S.push({ id: "L" + l.id, v: null, sw: [], links: [l.id], ports: [[l.a, l.id], [l.b, l.id]] });
    for (const v of [...new Set(this.links.filter(l => l.vlan).map(l => l.vlan))].sort((a, b) => a - b)) {
      const seen = new Set(); for (const s of this.nodes) { if (s.type !== "switch" || seen.has(s.id)) continue; const q = [s.id], g = { v, sw: [], links: [], ports: [] }; seen.add(s.id); while (q.length) { const u = q.pop(); g.sw.push(u); for (const l of this.links) { if (l.a !== u && l.b !== u || !this.carry(l, v)) continue; if (!g.links.includes(l.id)) g.links.push(l.id); const w = this.far(l, u); if (this.sw(w)) { if (!seen.has(w)) { seen.add(w); q.push(w); } } else g.ports.push([w, l.id]); } } if (g.ports.length && g.links.some(i => this.link(i).vlan === v)) { g.id = "V" + v + "-" + Math.min(...g.sw); S.push(g); } }
    }
    this.ifs = []; for (const g of S) {
      const R = g.ports.filter(p => this.node(p[0]).type === "router"); g.p2p = g.v === null && R.length === 2; g.lan = g.ports.length > R.length; let base; if (g.p2p) { base = n2ip(ip2n("10.255.0.0") + 4 * p2p++); g.len = 30; } else { let o = g.v ?? 100; while (used.has(o)) o = o >= 250 ? 2 : o + 1; if (o > 250) o = 2; while (used.has(o)) o++; used.add(o); base = `10.0.${o}.0`; g.len = 24; } g.net = base + "/" + g.len; g.vip = g.lan && R.length ? n2ip(ip2n(base) + 254) : null; g.multi = R.length > 1; let r = 1, h = 10;
      for (const [n, l] of g.ports.sort((a, b) => a[0] - b[0])) { const k = `${n}/${l}/${g.v ?? 0}`, rt = this.node(n).type === "router"; this.ifs.push({ k, n, l, v: g.v, g, rt, ip: n2ip(ip2n(base) + (rt || g.p2p ? r++ : h++)), mac: `00:1b:0d:${h2(n >> 8)}:${h2(n & 255)}:${h2(l & 255)}` }); }
    }
    this.segs = S; for (const i of this.ifs) { const o = old.get(i.k); if (o && o.ip !== i.ip) for (const n in this.arp) for (const a in this.arp[n]) if (a === o.ip) delete this.arp[n][a]; }
    const K = new Set(this.ifs.map(i => i.k)); for (const n of this.nodes) { if (n.type === "router") { const o = this.O[n.id] ??= this.newO(); for (const k in o.nb) if (!K.has(k)) { delete o.nb[k]; delete o.dr[k]; } } this.arp[n.id] ??= {}; this.mac[n.id] ??= {}; } for (const k in this.V) if (!K.has(k)) delete this.V[k];
  }
  newO() { return { nb: {}, dr: {}, db: {}, pend: {}, own: {}, due: 0 }; }
  my(n) { return this.ifs.filter(i => i.n === n); } upIf(i) { return this.on(this.link(i.l)); } rid(n) { const k = this.nodes.filter(x => x.type === "router").findIndex(x => x.id === n) + 1; const m = this.node(n)?.name.match(/^R(\d{1,3})$/); return m && +m[1] < 256 ? Array(4).fill(m[1]).join(".") : `10.254.0.${k}`; }
  ip(n) { return this.my(n)[0]?.ip || null; } who(ip) { const i = this.ifs.find(i => i.ip === ip); return i ? i.n : null; }
  vmac(g) { return `00:00:5e:00:01:${h2((g.v || 1) & 255)}`; }

  // --- Niveau 2
  emit(n, l, f) { if (!this.on(l)) { if (f.p.k === "icmp") this.drop(f.p, "lien coupé"); return; } const x = { ...f, l: l.id, from: n, to: this.far(l, n), f: 0 }; this.fr.push(x); if (this.tap === null || this.tap === l.id) { this.cap.push({ no: this.capn = (this.capn || 0) + 1, t: this.t, l: l.id, from: n, src: f.src, dst: f.dst, v: f.v, p: f.p }); if (this.cap.length > 600) this.cap.splice(0, 100); } }
  out(i, dst, p, src = i.mac) { this.emit(i.n, this.link(i.l), { src, dst, v: i.v, p }); }
  fwd(l) { return !(this.sw(l.a) && this.sw(l.b)) || this.fw.has(l.id); }
  bridge(n, x) {
    const L = this.link(x.l); if (!this.fwd(L) || !this.carry(L, x.v)) return; const M = this.mac[n]; M[x.v + " " + x.src] = { l: x.l, t: this.t }; const e = M[x.v + " " + x.dst], f = { src: x.src, dst: x.dst, v: x.v, p: x.p }, ok = l => l && l.id !== x.l && this.on(l) && this.carry(l, x.v) && this.fwd(l);
    if (e && this.t - e.t < 120) { const l = this.link(e.l); if (e.l === x.l) return; if (ok(l)) { this.emit(n, l, f); return; } } for (const l of this.links) if ((l.a === n || l.b === n) && ok(l)) this.emit(n, l, f);
  }
  stp() {
    const W = this.nodes.filter(n => n.type === "switch" && n.up), done = new Set(), F = new Set(); this.root = {}; this.rootPort = {};
    for (const r of [...W].sort((a, b) => (a.bprio ?? 32768) - (b.bprio ?? 32768) || a.id - b.id)) { if (done.has(r.id)) continue; const D = { [r.id]: 0 }, P = {}, q = [r.id]; done.add(r.id); while (q.length) { q.sort((a, b) => D[a] - D[b] || a - b); const u = q.shift(); this.root[u] = r.id; if (P[u]) { F.add(P[u]); this.rootPort[u] = P[u]; } for (const l of this.links) if ((l.a === u || l.b === u) && this.on(l) && this.sw(l.a) && this.sw(l.b)) { const w = this.far(l, u); if (!(w in D)) { D[w] = D[u] + 4; P[w] = l.id; done.add(w); q.push(w); } } } }
    const a = [...this.fw].sort().join(), b = [...F].sort().join(); this.fw = F; if (a !== b) { for (const n of W) this.mac[n.id] = {}; if (a) this.say("STP a recalculé l'arbre, tables MAC vidées"); }
  }

  // --- ARP et IP
  arpTx(i, ip, pkt) { const m = this.arp[i.n][ip]; if (m && this.t - m.t < 120) { this.out(i, m.m, pkt); return; } const k = i.k + " " + ip, w = this.wait[k]; if (w) { w.q.push(pkt); return; } this.wait[k] = { q: [pkt], t: this.t, n: i.n, tries: 1, i, ip }; this.out(i, BC, { k: "arp", op: 1, sip: i.ip, smac: i.mac, tip: ip }); }
  arpRx(i, p) {
    const C = this.arp[i.n], g = i.g; if (p.sip && (C[p.sip] || p.tip === i.ip)) C[p.sip] = { m: p.smac, t: this.t, i: i.k }; const vm = p.tip === g.vip && this.V[i.k]?.st === "Master";
    if (p.op === 1 && p.sip !== p.tip && (p.tip === i.ip || vm)) { const m = vm ? this.vmac(g) : i.mac; this.out(i, p.smac, { k: "arp", op: 2, sip: p.tip, smac: m, tip: p.sip }, m); }
    const k = i.k + " " + p.sip, w = this.wait[k]; if (w && p.op === 2) { delete this.wait[k]; C[p.sip] = { m: p.smac, t: this.t, i: i.k }; for (const q of w.q) this.out(i, p.smac, q); }
  }
  look(n, ip) { let b = null; for (const k in this.fib[n]) if (inNet(ip, k)) { const r = this.fib[n][k]; if (!b || +k.split("/")[1] > +b.k.split("/")[1]) b = { ...r, k }; } return b; }
  ipTx(n, p) {
    const N = this.node(n); if (!N?.up) return; if (N.type === "pc") { const i = this.my(n)[0]; if (!i) return this.drop(p, `${N.name} n'est relié à rien`); if (inNet(p.dst, i.g.net)) return this.arpTx(i, p.dst, p); const gw = this.gw(i); if (!gw) return this.drop(p, `${N.name} n'a pas de passerelle`); return this.arpTx(i, gw, p); }
    const r = this.look(n, p.dst); if (!r) return this.fail(n, p, "unr", `${N.name} n'a pas de route vers ${p.dst}`); const H = r.hops, h = H[(p.id * 7 + ip2n(p.src) + ip2n(p.dst)) % H.length], i = this.ifs.find(i => i.k === h.i); if (!i || !this.upIf(i)) return this.drop(p, `${N.name} envoie sur une interface tombée`); this.arpTx(i, h.ip || p.dst, p);
  }
  gw(i) { return i.g.vip; }
  fail(n, p, t, why) { this.drop(p, why); if (p.t === "ttl" || p.t === "unr") return; const i = this.my(n).find(i => i.k === p.inn) || this.my(n)[0]; if (i && this.who(p.src) !== n) this.ipTx(n, { k: "icmp", t, src: i.ip, dst: p.src, ttl: 64, id: p.id, sq: p.sq, path: [n] }); }
  drop(p, why) { if (p.k !== "icmp" || p.t === "ttl" || p.t === "unr") return; const s = this.ses[p.id]; if (s) s.why = why; }
  icmpRx(i, p0) {
    const n = i.n, N = this.node(n), p = { ...p0, inn: i.k, path: [...p0.path, n] }, mine = this.my(n).some(x => x.ip === p.dst) || this.my(n).some(x => x.g.vip === p.dst && this.V[x.k]?.st === "Master");
    if (!mine) { if (N.type === "pc") return; if (p.ttl <= 1) return this.fail(n, p, "ttl", "TTL épuisé"); p.ttl--; return this.ipTx(n, p); }
    if (p.t === "req") return this.ipTx(n, { k: "icmp", t: "rep", src: p.dst, dst: p.src, ttl: 64, id: p.id, sq: p.sq, path: [n], go: p.path });
    const s = this.ses[p.id]; if (!s || s.n !== n) return; delete this.ses[p.id]; s.cb({ t: p.t, from: p.src, ttl: p.ttl, rtt: this.t - s.t0, go: p.go, back: p.path });
  }
  ping(n, dst, cb, ttl = 64) { const i = this.my(n)[0], id = this.sid++; const r = this.node(n).type === "router" ? this.look(n, dst) : null, src = r ? this.ifs.find(x => x.k === r.hops[0].i)?.ip : i?.ip; this.ses[id] = { n, cb, t0: this.t, why: "" }; if (this.my(n).some(x => x.ip === dst)) { delete this.ses[id]; cb({ t: "rep", from: dst, ttl: 64, rtt: 0, go: [n], back: [n] }); return; } if (!i || !this.node(n).up) this.ses[id].why = `${this.node(n).name} n'est pas en service`; else this.ipTx(n, { k: "icmp", t: "req", src: src || i.ip, dst, ttl, id, sq: id & 65535, path: [n] }); }
  probe(a, b) { const d = this.ip(b); if (!d) return; this.stats.sent++; this.ping(a, d, r => { if (r.t === "rep") { this.stats.ok++; this.stats.rtt = r.rtt; this.last = { ok: true, go: r.go, back: r.back }; } else { this.stats.lost++; this.last = { ok: false, why: r.t === "ttl" ? "TTL épuisé, le paquet tourne en boucle" : r.t === "unr" ? `${this.node(this.who(r.from))?.name} répond « destination injoignable »` : r.why || "aucune réponse" }; this.say("Ping perdu : " + this.last.why); } }); }

  // --- VRRP
  better(a, b) { return a.prio > b.prio || a.prio === b.prio && ip2n(a.ip) > ip2n(b.ip); }
  vrrp(i) {
    const g = i.g; if (!g.vip) { delete this.V[i.k]; return; } const v = this.V[i.k] ??= { st: "Backup", last: this.t, next: 0 }; if (!this.upIf(i)) { v.st = "Init"; return; } if (v.st === "Init") { v.st = "Backup"; v.last = this.t; } const pr = this.node(i.n).prio;
    if (v.st === "Backup" && (!g.multi || this.t - v.last > 3 * T.adv + (256 - pr) / 256 + (256 - ip2n(i.ip) % 256) / 1024)) { v.st = "Master"; v.next = 0; if (g.multi) this.say(`${this.node(i.n).name} devient passerelle active (VRRP) sur ${g.net}`); this.out(i, BC, { k: "arp", op: 1, sip: g.vip, smac: this.vmac(g), tip: g.vip }, this.vmac(g)); }
    if (v.st === "Master" && g.multi && this.t >= v.next) { v.next = this.t + T.adv; this.out(i, MC18, { k: "vrrp", prio: pr, ip: i.ip, vip: g.vip }, this.vmac(g)); }
  }
  vrrpRx(i, p) { const v = this.V[i.k]; if (!v) return; const me = { prio: this.node(i.n).prio, ip: i.ip }; if (v.st === "Master") { if (this.better(p, me)) { v.st = "Backup"; v.last = this.t; } } else if (!this.better(me, p)) v.last = this.t; }

  // --- OSPF
  full(o, k) { return Object.values(o.nb[k] || {}).filter(b => b.st === "Full"); }
  ospf(n) {
    const o = this.O[n], me = this.rid(n);
    for (const i of this.my(n)) {
      if (!i.g.multi) continue; const N = o.nb[i.k] ??= {}, D = o.dr[i.k] ??= { dr: null, bdr: null, w: this.t + T.wait, next: this.t + (n % 7) * .1 };
      if (!this.upIf(i)) { for (const r in N) this.kill(n, i, r, "lien tombé"); D.dr = D.bdr = null; D.w = this.t + T.wait; continue; }
      for (const r in N) if (this.t - N[r].last > T.dead) this.kill(n, i, r, "dead timer expiré");
      if (this.t >= D.next) { D.next = this.t + T.hello; this.out(i, MC5, { k: "hello", rid: me, ip: i.ip, len: i.g.len, prio: this.node(n).oprio ?? 1, nbr: Object.keys(N), dr: D.dr, bdr: D.bdr }); }
      if (!i.g.p2p && this.t >= D.w) this.elect(n, i);
      for (const r in N) { const b = N[r]; if (b.st === "2-Way" && this.adj(n, i, r)) { b.st = "ExStart"; b.tx = 0; } if (b.st === "ExStart" && this.t >= b.tx) { b.tx = this.t + T.rxmt; this.dbd(n, i, b, false); } if (b.st === "Full" && !this.adj(n, i, r)) b.st = "2-Way"; const P = o.pend[i.k + " " + r]; if (P && this.t >= P.t) { P.t = this.t + T.rxmt; const L = Object.keys(P.m).map(k => o.db[k]).filter(Boolean); if (L.length) this.uni(i, b, { k: "lsu", rid: me, ls: L }); else delete o.pend[i.k + " " + r]; } }
    }
    this.orig(n); if (o.due && this.t >= o.due) { o.due = 0; this.spf(n); }
  }
  kill(n, i, r, why) { const o = this.O[n]; delete o.nb[i.k][r]; delete o.pend[i.k + " " + r]; this.say(`${this.node(n).name} : voisin OSPF ${r} perdu (${why})`); }
  adj(n, i, r) { if (i.g.p2p) return true; const D = this.O[n].dr[i.k], me = this.rid(n); return this.t >= D.w && [D.dr, D.bdr].some(x => x && (x === me || x === r)); }
  elect(n, i) {
    const o = this.O[n], D = o.dr[i.k], me = this.rid(n), C = [{ rid: me, prio: this.node(n).oprio ?? 1, dr: D.dr, bdr: D.bdr }, ...Object.entries(o.nb[i.k]).filter(([, b]) => b.st !== "Init").map(([rid, b]) => ({ rid, prio: b.prio, dr: b.dr, bdr: b.bdr }))].filter(c => c.prio > 0), top = a => a.sort((x, y) => y.prio - x.prio || ip2n(y.rid) - ip2n(x.rid))[0]?.rid || null;
    let bdr = top(C.filter(c => c.bdr === c.rid && c.dr !== c.rid)) || top(C.filter(c => c.dr !== c.rid)), dr = top(C.filter(c => c.dr === c.rid)); if (!dr) { dr = bdr; bdr = top(C.filter(c => c.rid !== dr)); } if (dr !== D.dr || bdr !== D.bdr) { if (dr !== D.dr && dr === me) this.say(`${this.node(n).name} élu DR sur ${i.g.net}`); D.dr = dr; D.bdr = bdr; }
  }
  uni(i, b, p) { this.out(i, b.mac, p); }
  dbd(n, i, b, ack) { this.uni(i, b, { k: "dbd", rid: this.rid(n), ls: Object.values(this.O[n].db), ack }); }
  helloRx(n, i, p, mac) { if (!i.g.multi) return; const o = this.O[n], me = this.rid(n), N = o.nb[i.k] ??= {}, b = N[p.rid] ??= { st: "Init", ip: p.ip }; b.last = this.t; b.mac = mac; b.ip = p.ip; b.prio = p.prio; b.dr = p.dr; b.bdr = p.bdr; if (p.nbr.includes(me)) { if (b.st === "Init") b.st = "2-Way"; } else if (b.st !== "Init") { b.st = "Init"; delete o.pend[i.k + " " + p.rid]; } }
  lsRx(n, i, p) {
    const o = this.O[n], b = o.nb[i.k]?.[p.rid]; if (!b) return; if (p.k === "ack") { const P = o.pend[i.k + " " + p.rid]; if (P) for (const [k, s] of p.a) if (P.m[k] <= s) delete P.m[k]; return; }
    if (p.k === "dbd") { if (b.st === "Init" || !this.adj(n, i, p.rid) && b.st !== "ExStart") return; const was = b.st; b.st = "Full"; if (was !== "Full") this.say(`${this.node(n).name} : voisin OSPF ${p.rid} Full`); if (!p.ack) this.dbd(n, i, b, true); }
    else if (b.st !== "Full") return; else this.uni(i, b, { k: "ack", rid: this.rid(n), a: p.ls.map(l => [l.key, l.seq]) });
    for (const l of p.ls) { const c = o.db[l.key]; if (c && c.seq >= l.seq) continue; if (l.by === n && o.own[l.key] !== JSON.stringify(l.x)) { this.seqs[l.key] = l.seq; o.own[l.key] = null; o.db[l.key] = l; if (!(l.key in this.want(n))) this.put(n, l.key, null); continue; } o.db[l.key] = l; o.due ||= this.t + T.spf; this.flood(n, l, i.k + " " + p.rid); }
  }
  flood(n, l, skip) { const o = this.O[n]; for (const i of this.my(n)) for (const b of Object.entries(o.nb[i.k] || {})) { const k = i.k + " " + b[0]; if (k === skip || !["Full", "ExStart"].includes(b[1].st)) continue; const P = o.pend[k] ??= { m: {}, t: this.t + .05 }; P.m[l.key] = l.seq; P.t = Math.min(P.t, this.t + .05); } }
  want(n) { const o = this.O[n], me = this.rid(n), W = {}, X = []; for (const i of this.my(n)) { if (!this.upIf(i)) continue; const c = this.link(i.l).cost, F = this.full(o, i.k), D = o.dr[i.k]; if (i.g.p2p) { for (const r in o.nb[i.k]) if (o.nb[i.k][r].st === "Full") X.push({ t: "p2p", id: "R" + r, c }); X.push({ t: "stub", net: i.g.net, c }); continue; } const dr = D?.dr; if (i.g.multi && dr === me && F.length) { const k = "N" + i.ip; X.push({ t: "transit", id: k, c }); W[k] = { net: i.g.net, r: [me, ...Object.keys(o.nb[i.k]).filter(r => o.nb[i.k][r].st === "Full")].sort() }; } else if (i.g.multi && dr && o.nb[i.k][dr]?.st === "Full") X.push({ t: "transit", id: "N" + o.nb[i.k][dr].ip, c }); else X.push({ t: "stub", net: i.g.net, c }); } W["R" + me] = { links: X }; return W; }
  put(n, k, x) { const o = this.O[n], q = this.seqs[k] = Math.max(this.seqs[k] || 0, o.db[k]?.seq || 0) + 1, l = { key: k, by: n, seq: q, x }; o.db[k] = l; o.own[k] = JSON.stringify(x); o.due ||= this.t + T.spf; this.flood(n, l, null); }
  orig(n) { const o = this.O[n], W = this.want(n); for (const k in W) if (o.own[k] !== JSON.stringify(W[k])) this.put(n, k, W[k]); for (const k in o.own) if (!(k in W) && o.own[k] !== "null") this.put(n, k, null); const c = this.my(n).filter(i => this.upIf(i)).map(i => i.k).join(); if (c !== o.con) { o.con = c; this.spf(n); } }
  spf(n) {
    const o = this.O[n], me = "R" + this.rid(n), db = o.db, D = { [me]: 0 }, H = { [me]: [] }, done = new Set(), F = {}, back = (v, u) => { const x = db[v]?.x; return !!x && (v[0] === "N" ? x.r.includes(u.slice(1)) : x.links.some(l => l.id === u)); }, add = (net, c, h) => { const r = F[net]; if (!r || c < r.c) F[net] = { c, hops: [...h], o: 1 }; else if (c === r.c) for (const x of h) if (!r.hops.some(y => y.i === x.i && y.ip === x.ip)) r.hops.push(x); };
    const first = (u, v) => { if (u === me) { if (v[0] === "N") { const a = db[v]?.x.net, i = this.my(n).find(i => i.g.net === a && this.upIf(i)); return i ? [{ i: i.k, ip: null }] : []; } return this.my(n).filter(i => i.g.p2p && this.upIf(i) && o.nb[i.k]?.[v.slice(1)]?.st === "Full").map(i => ({ i: i.k, ip: o.nb[i.k][v.slice(1)].ip })); } if (u[0] === "N" && H[u].length && H[u].every(h => h.ip === null)) return H[u].map(h => ({ i: h.i, ip: o.nb[h.i]?.[v.slice(1)]?.ip })).filter(h => h.ip); return H[u]; };
    for (;;) { let u = null; for (const k in D) if (!done.has(k) && (u === null || D[k] < D[u] || D[k] === D[u] && k[0] === "N" && u[0] === "R")) u = k; if (u === null) break; done.add(u); const x = db[u]?.x; if (!x) continue; if (u[0] === "N") add(x.net, D[u], H[u]); for (const l of u[0] === "N" ? x.r.map(r => ({ id: "R" + r, c: 0 })) : x.links) { if (l.t === "stub") { if (u !== me) add(l.net, D[u] + l.c, H[u]); continue; } const v = l.id; if (v === me || !db[v]?.x || !back(v, u)) continue; const c = D[u] + l.c, h = first(u, v); if (!h.length) continue; if (!(v in D) || c < D[v]) { D[v] = c; H[v] = [...h]; } else if (c === D[v]) for (const y of h) if (!H[v].some(z => z.i === y.i && z.ip === y.ip)) H[v].push(y); } }
    for (const i of this.my(n)) if (this.upIf(i)) F[i.g.net] = { c: 0, hops: [{ i: i.k, ip: null }], o: 0 }; const s = r => JSON.stringify(Object.keys(r || {}).sort().map(k => [k, r[k].c, r[k].hops.map(h => h.i + h.ip).sort()])), old = this.fib[n]; this.fib[n] = F; if (old && s(old) !== s(F)) this.say(`${this.node(n).name} : table de routage mise à jour`);
  }

  // --- Horloge
  rx(x) { const N = this.node(x.to); if (!N?.up) return; if (N.type === "switch") return this.bridge(x.to, x); for (const i of this.my(x.to)) { if (i.l !== x.l || i.v !== x.v) continue; const vm = x.dst === this.vmac(i.g) && this.V[i.k]?.st === "Master"; if (x.dst !== i.mac && x.dst !== BC && !x.dst.startsWith("01:") && !vm) continue; const p = x.p; if (p.k === "arp") this.arpRx(i, p); else if (p.k === "icmp") { if (x.dst !== BC) this.icmpRx(i, p); } else if (N.type !== "router") continue; else if (p.k === "vrrp") this.vrrpRx(i, p); else if (p.k === "hello") this.helloRx(i.n, i, p, x.src); else this.lsRx(i.n, i, p); } }
  step(dt) {
    this.t += dt; const Q = this.fr; this.fr = []; for (const x of Q) { const l = this.link(x.l); if (!this.on(l)) { this.drop(x.p, "le lien a été coupé pendant le trajet"); continue; } x.f += dt / T.hop; if (x.f < 1) this.fr.push(x); else this.rx(x); }
    if (this.stpAt && this.t >= this.stpAt) { this.stpAt = 0; this.stp(); } for (const n of this.nodes) if (n.type === "router" && n.up) { for (const i of this.my(n.id)) this.vrrp(i); this.ospf(n.id); }
    for (const k in this.wait) { const w = this.wait[k]; if (this.t - w.t < T.arp / 2) continue; if (w.tries < 2 && this.node(w.n)?.up && this.ifs.includes(w.i)) { w.tries++; w.t = this.t; this.out(w.i, BC, { k: "arp", op: 1, sip: w.i.ip, smac: w.i.mac, tip: w.ip }); continue; } delete this.wait[k]; for (const p of w.q) if (p.k === "icmp") { const N = this.node(w.n), y = `${N?.name} : pas de réponse ARP de ${w.ip}`; if (N?.type === "router") this.fail(w.n, p, "unr", y); else this.drop(p, y); } }
    for (const k in this.ses) { const s = this.ses[k]; if (this.t - s.t0 > T.ping) { delete this.ses[k]; s.cb({ t: "out", why: s.why }); } } for (const f of this.flows) if (this.t >= f.next) { f.next = this.t + 1.5; this.probe(f.a, f.b); }
  }

  // --- Modifications
  touch() { this.stpAt = this.t + T.stp; for (const n of this.nodes) for (const a in this.arp[n.id]) { const i = this.ifs.find(i => i.k === this.arp[n.id][a].i); if (!i || !this.upIf(i)) delete this.arp[n.id][a]; } for (const l of this.links) if (!this.on(l)) for (const s in this.mac) for (const k in this.mac[s]) if (this.mac[s][k].l === l.id) delete this.mac[s][k]; }
  toggle(o) { o.up = !o.up; this.say(o.type ? `${o.name} ${o.up ? "redémarre" : "s'arrête"}` : `Lien ${this.lname(o)} ${o.up ? "rétabli" : "coupé"}`); if (o.type) { this.arp[o.id] = {}; this.mac[o.id] = {}; if (o.type === "router") { this.O[o.id] = this.newO(); this.fib[o.id] = {}; for (const i of this.my(o.id)) delete this.V[i.k]; } } this.touch(); }
  lname(l) { return `${this.node(l.a).name} – ${this.node(l.b).name}`; }
  add(type, x, y) { const L = { router: "R", switch: "SW", pc: "PC" }[type]; let k = 1; while (this.nodes.some(m => m.name === L + k)) k++; const n = { id: this.id++, type, x, y, up: true, prio: 100, name: L + k }; this.nodes.push(n); this.plan(); this.touch(); return n; }
  join(a, b) { if (a === b || this.links.some(l => l.a === a && l.b === b || l.a === b && l.b === a)) return "Ces deux équipements sont déjà reliés."; for (const i of [a, b]) if (this.node(i).type === "pc" && this.links.some(l => l.a === i || l.b === i)) return `${this.node(i).name} n'a qu'une carte réseau.`; const l = { id: this.id++, a, b, up: true, cost: 10 }; l.vlan = this.defVlan(l); this.links.push(l); this.plan(); this.touch(); return l; }
  setVlan(l, v) { const pc = [l.a, l.b].some(i => this.node(i).type === "pc"); if (l.vlan === null) return "Ce lien est routé, il n'a pas de VLAN."; if (!(Number.isInteger(v) && v >= 0 && v <= 250)) return "Choisis un VLAN entre 1 et 250."; if (v === 0 && pc) return "Un PC se branche sur un port access."; l.vlan = v; this.mac = Object.fromEntries(this.nodes.map(n => [n.id, {}])); this.plan(); this.touch(); return ""; }
  drop1(o) { if (o.type) { for (const l of this.links.filter(l => l.a === o.id || l.b === o.id)) this.cut1(l); this.nodes = this.nodes.filter(n => n !== o); this.flows = this.flows.filter(f => f.a !== o.id && f.b !== o.id); for (const k of ["O", "fib", "arp", "mac"]) delete this[k][o.id]; for (const k in this.ses) if (this.ses[k].n === o.id) delete this.ses[k]; for (const k in this.wait) if (this.wait[k].n === o.id) delete this.wait[k]; } else this.cut1(o); this.fr = this.fr.filter(x => this.link(x.l)); this.cap = this.cap.filter(c => this.link(c.l)); if (this.tap && !this.link(this.tap)) this.tap = null; if (this.last?.ok) this.last = null; this.plan(); this.touch(); }
  cut1(l) { this.links = this.links.filter(x => x !== l); this.fr = this.fr.filter(x => x.l !== l.id); }
  save() { return { nodes: this.nodes.map(({ id, type, name, x, y, up, prio, oprio, bprio }) => ({ id, type, name, x, y, up, prio, oprio, bprio })), links: this.links.map(({ id, a, b, cost, up, vlan }) => ({ id, a, b, cost, up, vlan })) }; }
}
function valid(t) { const s = new Set(), id = x => Number.isInteger(x) && x > 0 && x < 60000 && !s.has(x) && !!s.add(x), pr = (x, m) => x == null || Number.isInteger(x) && x >= 0 && x <= m; return !!t && Array.isArray(t.nodes) && Array.isArray(t.links) && t.nodes.length <= 60 && t.links.length <= 150 && t.nodes.every(n => n && id(n.id) && ["router", "switch", "pc"].includes(n.type) && typeof n.name === "string" && /^[\w-]{1,15}$/.test(n.name) && Number.isFinite(n.x) && Number.isFinite(n.y) && pr(n.prio, 254) && pr(n.oprio, 255) && pr(n.bprio, 61440)) && t.links.every(l => { if (!l || !id(l.id) || l.a === l.b) return false; const a = t.nodes.find(n => n.id === l.a), b = t.nodes.find(n => n.id === l.b), sw = a?.type === "switch" || b?.type === "switch"; return a && b && (l.cost == null || Number.isInteger(l.cost) && l.cost >= 1 && l.cost <= 65535) && (l.vlan == null || sw && Number.isInteger(l.vlan) && l.vlan >= 0 && l.vlan <= 250); }); }

// Description et export des trames
function sum(p) { switch (p.k) { case "arp": return ["ARP", p.op === 2 ? `${p.sip} est à ${p.smac}` : p.sip === p.tip ? `ARP gratuit pour ${p.sip}` : `Qui a ${p.tip} ? Répondre à ${p.sip}`]; case "icmp": return ["ICMP", ({ req: "Echo request", rep: "Echo reply", ttl: "TTL expiré en transit", unr: "Destination injoignable" })[p.t] + `, ${p.src} vers ${p.dst}, TTL ${p.ttl}`]; case "vrrp": return ["VRRP", `Annonce de ${p.ip}, priorité ${p.prio}, adresse virtuelle ${p.vip}`]; case "hello": return ["OSPF", `Hello de ${p.rid}, DR ${p.dr || "aucun"}, voisins ${p.nbr.join(", ") || "aucun"}`]; case "dbd": return ["OSPF", `Échange de base de ${p.rid}, ${p.ls.length} LSA`]; case "lsu": return ["OSPF", `LS Update de ${p.rid} : ${p.ls.map(l => (l.key[0] === "R" ? "Router " : "Network ") + l.key.slice(1) + " n° " + l.seq).join(", ")}`]; case "ack": return ["OSPF", `LS Ack de ${p.rid}`]; } }
const ck = b => { let s = 0; for (let i = 0; i < b.length; i += 2) s += b[i] * 256 + (b[i + 1] || 0); while (s >> 16) s = (s & 65535) + (s >> 16); return ~s & 65535; }, w16 = n => [n >> 8 & 255, n & 255], mb = m => m.split(":").map(x => parseInt(x, 16)), ib = s => s.split(".").map(Number);
function bytes(c) { const p = c.p; let ty = 0x800, b; const ip = (pr, s, d, ttl, x) => { const h = [0x45, 0, ...w16(20 + x.length), 0, 0, 0, 0, ttl, pr, 0, 0, ...ib(s), ...ib(d)], k = ck(h); h[10] = k >> 8; h[11] = k & 255; return [...h, ...x]; }, fix = (x, o) => { const k = ck(x); x[o] = k >> 8; x[o + 1] = k & 255; return x; }; if (p.k === "arp") { ty = 0x806; b = [0, 1, 8, 0, 6, 4, 0, p.op, ...mb(p.smac), ...ib(p.sip), ...(p.op === 2 ? mb(c.dst) : [0, 0, 0, 0, 0, 0]), ...ib(p.tip)]; } else if (p.k === "icmp" && (p.t === "req" || p.t === "rep")) b = ip(1, p.src, p.dst, p.ttl, fix([p.t === "req" ? 8 : 0, 0, 0, 0, ...w16(p.id & 65535), ...w16(p.sq), ...Array.from({ length: 32 }, (_, i) => 97 + i % 23)], 2)); else if (p.k === "hello") { const x = [2, 1, ...w16(44 + 4 * p.nbr.length), ...ib(p.rid), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ...ib(n2ip(2 ** 32 - 2 ** (32 - p.len))), ...w16(T.hello), 2, p.prio, 0, 0, 0, T.dead, ...ib("0.0.0.0"), ...ib("0.0.0.0"), ...p.nbr.flatMap(ib)]; b = ip(89, p.ip, "224.0.0.5", 1, fix(x, 12)); } else return null; const f = [...mb(c.dst), ...mb(c.src), ...(c.v ? [0x81, 0, ...w16(c.v)] : []), ...w16(ty), ...b]; while (f.length < 60) f.push(0); return f; }
function pcap(C, t0 = 0) { const o = [], u = n => [n & 255, n >>> 8 & 255, n >>> 16 & 255, n >>> 24 & 255]; o.push(...u(0xa1b2c3d4), 2, 0, 4, 0, ...u(0), ...u(0), ...u(65535), ...u(1)); let n = 0; for (const c of C) { const b = bytes(c); if (!b) continue; n++; const t = t0 + c.t; o.push(...u(Math.floor(t)), ...u(Math.floor(t % 1 * 1e6)), ...u(b.length), ...u(b.length), ...b); } return { data: Uint8Array.from(o), n }; }

const mk = (N, L) => ({ nodes: N.map(([name, x, y], i) => ({ id: i + 1, name, type: name[0] === "R" ? "router" : name[0] === "S" ? "switch" : "pc", x, y })), links: L.map(([a, b, vlan, cost = 10], i) => ({ id: 100 + i, a: N.findIndex(n => n[0] === a) + 1, b: N.findIndex(n => n[0] === b) + 1, vlan, cost })) });
const TOPO = {
  "Campus redondant": mk([["PC1", 70, 60], ["PC2", 70, 170], ["PC3", 70, 330], ["SW2", 210, 115], ["SW3", 210, 330], ["SW1", 340, 220], ["R1", 480, 110], ["R2", 480, 330], ["R3", 660, 110], ["R4", 660, 330], ["PC4", 830, 220]], [["PC1", "SW2", 10], ["PC2", "SW2", 20], ["PC3", "SW3", 10], ["SW2", "SW1", 0], ["SW3", "SW1", 0], ["SW2", "SW3", 0], ["SW1", "R1", 0], ["SW1", "R2", 0], ["R1", "R3"], ["R2", "R4"], ["R1", "R4", undefined, 30], ["R3", "R4"], ["PC4", "R3"]]),
  "Cœur OSPF et ECMP": mk([["PC1", 70, 200], ["R1", 220, 200], ["R2", 400, 70], ["R3", 400, 200], ["R4", 400, 330], ["R5", 580, 200], ["PC2", 740, 200]], [["PC1", "R1"], ["R1", "R2"], ["R1", "R3"], ["R1", "R4", undefined, 20], ["R2", "R5"], ["R3", "R5"], ["R4", "R5"], ["R5", "PC2"]]),
  "Boucle de switchs": mk([["PC1", 70, 80], ["PC2", 70, 320], ["SW1", 250, 80], ["SW2", 480, 80], ["SW3", 480, 320], ["SW4", 250, 320], ["PC3", 660, 80], ["PC4", 660, 320]], [["PC1", "SW1", 10], ["PC2", "SW4", 10], ["PC3", "SW2", 10], ["PC4", "SW3", 10], ["SW1", "SW2", 0], ["SW2", "SW3", 0], ["SW3", "SW4", 0], ["SW4", "SW1", 0]]),
  "Routeur sur un trunk": mk([["PC1", 80, 80], ["PC2", 80, 300], ["SW1", 270, 190], ["R1", 480, 190]], [["PC1", "SW1", 10], ["PC2", "SW1", 20], ["SW1", "R1", 0]]),
  "DR et BDR sur un LAN": mk([["R1", 200, 80], ["R2", 520, 80], ["R3", 200, 320], ["R4", 520, 320], ["SW1", 360, 200], ["PC1", 50, 80], ["PC2", 670, 320]], [["R1", "SW1", 50], ["R2", "SW1", 50], ["R3", "SW1", 50], ["R4", "SW1", 50], ["PC1", "R1"], ["PC2", "R4"]]),
  "Page blanche": { nodes: [], links: [] }
};
