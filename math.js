/* NEXORA MATH engine — deterministic, runs entirely in the browser.
   Parses expressions, evaluates them, solves one-variable equations
   (exact for linear/quadratic, numeric otherwise), differentiates
   symbolically and integrates numerically. No network, no model. */
(function (root) {
  'use strict';

  const FUNCS = {
    sin: Math.sin, cos: Math.cos, tan: Math.tan, asin: Math.asin, acos: Math.acos, atan: Math.atan,
    sinh: Math.sinh, cosh: Math.cosh, tanh: Math.tanh, sqrt: Math.sqrt, cbrt: Math.cbrt, abs: Math.abs,
    ln: Math.log, log: (x, b) => b === undefined ? Math.log10(x) : Math.log(x) / Math.log(b),
    log2: Math.log2, log10: Math.log10, exp: Math.exp, floor: Math.floor, ceil: Math.ceil, round: Math.round,
    min: Math.min, max: Math.max, sign: Math.sign,
    gcd: (a, b) => { a = Math.abs(a); b = Math.abs(b); while (b) [a, b] = [b, a % b]; return a; },
    lcm: (a, b) => Math.abs(a * b) / FUNCS.gcd(a, b),
    ncr: (n, k) => { if (k < 0 || k > n) return 0; let r = 1; for (let i = 1; i <= k; i++) r = r * (n - k + i) / i; return Math.round(r); },
    npr: (n, k) => { let r = 1; for (let i = 0; i < k; i++) r *= (n - i); return r; }
  };
  const CONSTS = { pi: Math.PI, e: Math.E, tau: 2 * Math.PI, phi: (1 + Math.sqrt(5)) / 2 };

  // ---------- tokenizer ----------
  function normalize(s) {
    return String(s)
      .replace(/[×·]/g, '*').replace(/÷/g, '/').replace(/[−–—]/g, '-').replace(/π/g, 'pi')
      .replace(/√\s*\(/g, 'sqrt(').replace(/√\s*([0-9.]+|[a-z])/gi, 'sqrt($1)')
      .replace(/²/g, '^2').replace(/³/g, '^3').replace(/\*\*/g, '^')
      .replace(/\bx\s*squared\b/gi, 'x^2').replace(/\bsquared\b/gi, '^2').replace(/\bcubed\b/gi, '^3')
      .replace(/\btimes\b/gi, '*').replace(/\bplus\b/gi, '+').replace(/\bminus\b/gi, '-')
      .replace(/\bdivided by\b/gi, '/').replace(/\bover\b/gi, '/').replace(/\bmod\b/gi, '%%')
      .replace(/(\d)\s*%\s*of\b/gi, '$1%*').replace(/\bof\b/gi, '*');
  }
  function tokenize(src) {
    const s = normalize(src); const out = []; let i = 0;
    while (i < s.length) {
      const c = s[i];
      if (/\s/.test(c)) { i++; continue; }
      if (/[0-9.]/.test(c)) {
        const m = s.slice(i).match(/^(\d+\.?\d*|\.\d+)(e[+-]?\d+)?/i);
        if (!m) throw new Error('Bad number near "' + s.slice(i, i + 6) + '"');
        out.push({ t: 'num', v: parseFloat(m[0]) }); i += m[0].length; continue;
      }
      if (/[a-z_]/i.test(c)) {
        const m = s.slice(i).match(/^[a-z_][a-z0-9_]*/i); out.push({ t: 'id', v: m[0].toLowerCase() }); i += m[0].length; continue;
      }
      if (s.startsWith('%%', i)) { out.push({ t: 'op', v: 'mod' }); i += 2; continue; }
      if ('+-*/^(),=!%°'.includes(c)) { out.push({ t: 'op', v: c }); i++; continue; }
      if ('[{'.includes(c)) { out.push({ t: 'op', v: '(' }); i++; continue; }
      if (']}'.includes(c)) { out.push({ t: 'op', v: ')' }); i++; continue; }
      throw new Error('Unexpected character "' + c + '"');
    }
    return out;
  }

  // ---------- parser (precedence climbing) ----------
  function parse(src) {
    const tk = tokenize(src); let p = 0;
    const peek = () => tk[p]; const isOp = (v) => tk[p] && tk[p].t === 'op' && tk[p].v === v;
    const startsAtom = (t) => t && (t.t === 'num' || t.t === 'id' || (t.t === 'op' && t.v === '('));
    function expr() {
      let a = term();
      while (isOp('+') || isOp('-')) { const op = tk[p++].v; a = { t: 'bin', op, a, b: term() }; }
      return a;
    }
    function term() {
      let a = unary();
      for (;;) {
        if (isOp('*') || isOp('/') || isOp('mod')) { const op = tk[p++].v; a = { t: 'bin', op: op === 'mod' ? '%' : op, a, b: unary() }; continue; }
        if (startsAtom(peek())) { a = { t: 'bin', op: '*', a, b: unary(), implicit: true }; continue; } // implicit multiplication
        return a;
      }
    }
    function unary() {
      if (isOp('-')) { p++; return { t: 'neg', a: unary() }; }
      if (isOp('+')) { p++; return unary(); }
      return power();
    }
    function power() {
      const base = postfix();
      if (isOp('^')) { p++; return { t: 'bin', op: '^', a: base, b: unary() }; }
      return base;
    }
    function postfix() {
      let a = atom();
      for (;;) {
        if (isOp('!')) { p++; a = { t: 'call', f: 'fact', args: [a] }; continue; }
        if (isOp('%')) { p++; a = { t: 'bin', op: '/', a, b: { t: 'num', v: 100 } }; continue; }
        if (isOp('°')) { p++; a = { t: 'bin', op: '*', a, b: { t: 'bin', op: '/', a: { t: 'const', n: 'pi' }, b: { t: 'num', v: 180 } } }; continue; }
        return a;
      }
    }
    function atom() {
      const t = tk[p];
      if (!t) throw new Error('Expression ended unexpectedly');
      if (t.t === 'num') { p++; return { t: 'num', v: t.v }; }
      if (t.t === 'op' && t.v === '(') {
        p++; const e = expr(); if (!isOp(')')) throw new Error('Missing ")"'); p++; return e;
      }
      if (t.t === 'id') {
        p++;
        if ((FUNCS[t.v] || t.v === 'fact') && isOp('(')) {
          p++; const args = [];
          if (!isOp(')')) { args.push(expr()); while (isOp(',')) { p++; args.push(expr()); } }
          if (!isOp(')')) throw new Error('Missing ")" after ' + t.v); p++;
          return { t: 'call', f: t.v, args };
        }
        if (FUNCS[t.v] && startsAtom(peek())) { return { t: 'call', f: t.v, args: [power()] }; } // sin x
        if (CONSTS[t.v] !== undefined) return { t: 'const', n: t.v };
        if (t.v.length > 1 && !/^[a-z]\d*$/.test(t.v)) {
          // split "xy" into x*y, but reject unknown words
          if (/^[a-z]{2,3}$/.test(t.v) && !FUNCS[t.v]) {
            return t.v.split('').map(n => ({ t: 'var', n })).reduce((a, b) => ({ t: 'bin', op: '*', a, b, implicit: true }));
          }
          throw new Error('Unknown name "' + t.v + '"');
        }
        return { t: 'var', n: t.v };
      }
      throw new Error('Unexpected "' + t.v + '"');
    }
    const lhs = expr();
    let res = lhs;
    if (isOp('=')) { p++; res = { t: 'eq', a: lhs, b: expr() }; }
    if (p < tk.length) throw new Error('Unexpected "' + tk[p].v + '"');
    return res;
  }

  // ---------- evaluation ----------
  function fact(n) { if (n < 0 || !Number.isInteger(n)) return gamma(n + 1); let r = 1; for (let i = 2; i <= n; i++) r *= i; return r; }
  function gamma(z) { // Lanczos
    if (z < 0.5) return Math.PI / (Math.sin(Math.PI * z) * gamma(1 - z));
    const g = 7, c = [0.99999999999980993, 676.5203681218851, -1259.1392167224028, 771.32342877765313, -176.61502916214059, 12.507343278686905, -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7];
    z -= 1; let x = c[0]; for (let i = 1; i < g + 2; i++) x += c[i] / (z + i);
    const t = z + g + 0.5; return Math.sqrt(2 * Math.PI) * Math.pow(t, z + 0.5) * Math.exp(-t) * x;
  }
  function evaluate(n, env) {
    env = env || {};
    switch (n.t) {
      case 'num': return n.v;
      case 'const': return CONSTS[n.n];
      case 'var': if (env[n.n] === undefined) throw new Error('No value for ' + n.n); return env[n.n];
      case 'neg': return -evaluate(n.a, env);
      case 'call': { const a = n.args.map(x => evaluate(x, env)); return n.f === 'fact' ? fact(a[0]) : FUNCS[n.f](...a); }
      case 'bin': {
        const a = evaluate(n.a, env), b = evaluate(n.b, env);
        switch (n.op) { case '+': return a + b; case '-': return a - b; case '*': return a * b; case '/': return a / b; case '^': return Math.pow(a, b); case '%': return ((a % b) + b) % b; }
      }
    }
    throw new Error('Cannot evaluate');
  }
  function vars(n, set) {
    set = set || new Set();
    if (!n) return set;
    if (n.t === 'var') set.add(n.n);
    ['a', 'b'].forEach(k => n[k] && vars(n[k], set));
    if (n.args) n.args.forEach(x => vars(x, set));
    return set;
  }

  // ---------- formatting ----------
  function fmtNum(x) {
    if (!isFinite(x)) return isNaN(x) ? 'undefined' : (x > 0 ? '\\infty' : '-\\infty');
    if (Math.abs(x - Math.round(x)) < 1e-10) return String(Math.round(x));
    const fr = toFraction(x);
    if (fr && fr[1] <= 1000 && Math.abs(fr[0]) <= 1e6) return (fr[0] < 0 ? '-' : '') + '\\frac{' + Math.abs(fr[0]) + '}{' + fr[1] + '}';
    return String(+x.toPrecision(12));
  }
  function plainNum(x) {
    if (!isFinite(x)) return isNaN(x) ? 'undefined' : (x > 0 ? '∞' : '-∞');
    if (Math.abs(x - Math.round(x)) < 1e-10) return String(Math.round(x));
    return String(+x.toPrecision(12));
  }
  function toFraction(x) { // continued fractions
    if (!isFinite(x)) return null;
    let h1 = 1, h0 = 0, k1 = 0, k0 = 1, b = x;
    for (let i = 0; i < 20; i++) {
      const a = Math.floor(b); [h1, h0] = [a * h1 + h0, h1]; [k1, k0] = [a * k1 + k0, k1];
      if (Math.abs(x - h1 / k1) < 1e-11 * Math.max(1, Math.abs(x))) return [h1, k1];
      if (b - a === 0) break; b = 1 / (b - a);
    }
    return null;
  }
  const PREC = { '+': 1, '-': 1, '*': 2, '/': 2, '%': 2, '^': 3 };
  function tex(n, parent) {
    switch (n.t) {
      case 'num': return fmtNum(n.v);
      case 'const': return n.n === 'pi' ? '\\pi' : n.n === 'phi' ? '\\varphi' : n.n === 'tau' ? '\\tau' : 'e';
      case 'var': return n.n;
      case 'neg': { const s = '-' + tex(n.a, 2.5); return parent >= 2 ? '\\left(' + s + '\\right)' : s; }
      case 'eq': return tex(n.a) + ' = ' + tex(n.b);
      case 'call': {
        if (n.f === 'sqrt') return '\\sqrt{' + tex(n.args[0]) + '}';
        if (n.f === 'abs') return '\\left|' + tex(n.args[0]) + '\\right|';
        if (n.f === 'fact') return tex(n.args[0], 4) + '!';
        const name = ['sin', 'cos', 'tan', 'ln', 'log', 'exp', 'sinh', 'cosh', 'tanh', 'min', 'max', 'gcd'].includes(n.f) ? '\\' + n.f : '\\operatorname{' + n.f + '}';
        return name + '\\left(' + n.args.map(a => tex(a)).join(', ') + '\\right)';
      }
      case 'bin': {
        const pr = PREC[n.op]; let s;
        if (n.op === '/') return '\\frac{' + tex(n.a) + '}{' + tex(n.b) + '}';
        if (n.op === '^') s = tex(n.a, 4) + '^{' + tex(n.b) + '}';
        else if (n.op === '*') {
          const l = tex(n.a, 2), r = tex(n.b, 2.5);
          const implicitOk = (n.b.t === 'var' || n.b.t === 'const' || n.b.t === 'call' || (n.b.t === 'bin' && n.b.op === '^' && n.b.a.t === 'var')) && n.a.t !== 'var' || (n.a.t === 'var' && n.b.t === 'var');
          s = l + (implicitOk && !/^[0-9-]/.test(r) ? '' : ' \\cdot ') + r;
        }
        else if (n.op === '%') s = tex(n.a, 2) + ' \\bmod ' + tex(n.b, 2.5);
        else s = tex(n.a, 1) + ' ' + n.op + ' ' + tex(n.b, n.op === '-' ? 1.5 : 1);
        return parent !== undefined && parent > pr ? '\\left(' + s + '\\right)' : s;
      }
    }
    return '?';
  }

  // ---------- symbolic differentiation + light simplification ----------
  const N = v => ({ t: 'num', v }), B = (op, a, b) => simp({ t: 'bin', op, a, b }), C = (f, a) => ({ t: 'call', f, args: [a] });
  const isN = (n, v) => n.t === 'num' && (v === undefined || Math.abs(n.v - v) < 1e-15);
  function same(a, b) { return JSON.stringify(a) === JSON.stringify(b); }
  function simp(n) {
    if (n.t === 'neg') { const a = simp(n.a); if (a.t === 'num') return N(-a.v); if (a.t === 'neg') return a.a; return { t: 'neg', a }; }
    if (n.t !== 'bin') return n;
    const a = simp(n.a), b = simp(n.b), op = n.op;
    if (a.t === 'num' && b.t === 'num' && op !== '%') { const v = evaluate({ t: 'bin', op, a, b }); if (Number.isFinite(v) && (Number.isInteger(v) || op !== '/')) return N(v); }
    switch (op) {
      case '+': if (isN(a, 0)) return b; if (isN(b, 0)) return a; if (same(a, b)) return B('*', N(2), a); if (b.t === 'neg') return B('-', a, b.a); if (b.t === 'num' && b.v < 0) return B('-', a, N(-b.v)); break;
      case '-': if (isN(b, 0)) return a; if (isN(a, 0)) return simp({ t: 'neg', a: b }); if (same(a, b)) return N(0); if (b.t === 'num' && b.v < 0) return B('+', a, N(-b.v)); break;
      case '*':
        if (isN(a, 0) || isN(b, 0)) return N(0); if (isN(a, 1)) return b; if (isN(b, 1)) return a;
        if (isN(a, -1)) return simp({ t: 'neg', a: b });
        if (b.t === 'num' && a.t !== 'num') return B('*', b, a);
        if (a.t === 'num' && b.t === 'bin' && b.op === '*' && b.a.t === 'num') return B('*', N(a.v * b.a.v), b.b);
        if (same(a, b)) return B('^', a, N(2));
        if (a.t === 'neg') return simp({ t: 'neg', a: B('*', a.a, b) });
        if (b.t === 'neg') return simp({ t: 'neg', a: B('*', a, b.a) });
        break;
      case '/': if (isN(a, 0)) return N(0); if (isN(b, 1)) return a; if (same(a, b)) return N(1); break;
      case '^': if (isN(b, 0)) return N(1); if (isN(b, 1)) return a; if (isN(a, 1)) return N(1); break;
    }
    return { t: 'bin', op, a, b };
  }
  function dependsOn(n, x) { return vars(n).has(x); }
  function diff(n, x) {
    if (!dependsOn(n, x)) return N(0);
    switch (n.t) {
      case 'var': return N(1);
      case 'neg': return simp({ t: 'neg', a: diff(n.a, x) });
      case 'bin': {
        const { a, b, op } = n, da = () => diff(a, x), db = () => diff(b, x);
        if (op === '+' || op === '-') return B(op, da(), db());
        if (op === '*') return B('+', B('*', da(), b), B('*', a, db()));
        if (op === '/') return B('/', B('-', B('*', da(), b), B('*', a, db())), B('^', b, N(2)));
        if (op === '^') {
          if (!dependsOn(b, x)) return B('*', B('*', b, B('^', a, B('-', b, N(1)))), da());
          if (!dependsOn(a, x)) return B('*', B('*', n, C('ln', a)), db());
          return B('*', n, B('+', B('*', db(), C('ln', a)), B('/', B('*', b, da()), a)));
        }
        throw new Error('Cannot differentiate ' + op);
      }
      case 'call': {
        const u = n.args[0], du = diff(u, x); let d;
        switch (n.f) {
          case 'sin': d = C('cos', u); break;
          case 'cos': d = { t: 'neg', a: C('sin', u) }; break;
          case 'tan': d = B('/', N(1), B('^', C('cos', u), N(2))); break;
          case 'exp': d = C('exp', u); break;
          case 'ln': d = B('/', N(1), u); break;
          case 'log': if (n.args.length > 1) throw new Error('log base form'); d = B('/', N(1), B('*', u, C('ln', N(10)))); break;
          case 'sqrt': d = B('/', N(1), B('*', N(2), C('sqrt', u))); break;
          case 'asin': d = B('/', N(1), C('sqrt', B('-', N(1), B('^', u, N(2))))); break;
          case 'acos': d = { t: 'neg', a: B('/', N(1), C('sqrt', B('-', N(1), B('^', u, N(2))))) }; break;
          case 'atan': d = B('/', N(1), B('+', N(1), B('^', u, N(2)))); break;
          case 'sinh': d = C('cosh', u); break;
          case 'cosh': d = C('sinh', u); break;
          default: throw new Error('No derivative rule for ' + n.f);
        }
        return B('*', simp(d), du);
      }
    }
    throw new Error('Cannot differentiate');
  }

  // ---------- solving ----------
  function polyCoeffs(f, x) { // returns [c0..cd] if f is a polynomial of degree <= 4 in x
    const pts = [-2, -1, 0, 1, 2], ys = pts.map(v => evaluate(f, { [x]: v }));
    if (ys.some(y => !Number.isFinite(y))) return null;
    // solve Vandermonde 5x5 by Gaussian elimination
    const M = pts.map((v, i) => [1, v, v * v, v ** 3, v ** 4, ys[i]]);
    for (let c = 0; c < 5; c++) {
      let piv = c; for (let r = c + 1; r < 5; r++) if (Math.abs(M[r][c]) > Math.abs(M[piv][c])) piv = r;
      [M[c], M[piv]] = [M[piv], M[c]];
      for (let r = 0; r < 5; r++) if (r !== c) { const k = M[r][c] / M[c][c]; for (let j = c; j < 6; j++) M[r][j] -= k * M[c][j]; }
    }
    let co = M.map((row, i) => row[5] / row[i]).map(v => Math.abs(v - Math.round(v)) < 1e-9 ? Math.round(v) : +v.toPrecision(12));
    for (const t of [0.37, 3.3, -4.6, 7.1]) { // verify it really is a polynomial
      const want = evaluate(f, { [x]: t }), got = co.reduce((s, c, i) => s + c * t ** i, 0);
      if (!Number.isFinite(want) || Math.abs(want - got) > 1e-7 * Math.max(1, Math.abs(want))) return null;
    }
    while (co.length > 1 && Math.abs(co[co.length - 1]) < 1e-12) co.pop();
    return co;
  }
  function polyTex(co, x) {
    let s = '';
    for (let i = co.length - 1; i >= 0; i--) {
      const c = co[i]; if (c === 0) continue;
      const mag = Math.abs(c), sign = c < 0 ? '-' : '+';
      const coef = (mag === 1 && i > 0) ? '' : fmtNum(mag);
      const pw = i === 0 ? '' : i === 1 ? x : x + '^{' + i + '}';
      s += (s ? ' ' + sign + ' ' : (c < 0 ? '-' : '')) + coef + pw;
    }
    return s || '0';
  }
  function sqrtSimplify(D) { // D positive integer -> [k, m] with sqrt(D) = k*sqrt(m)
    let k = 1, m = D;
    for (let f = 2; f * f <= m; f++) while (m % (f * f) === 0) { m /= f * f; k *= f; }
    return [k, m];
  }
  function numericRoots(fn) {
    const roots = [], xs = [];
    for (let v = -100; v <= 100; v += 0.05) xs.push(v);
    for (let v = 100; v <= 1e4; v *= 1.05) { xs.push(v); xs.unshift(-v); }
    const add = r => { if (Number.isFinite(r) && Math.abs(fn(r)) < 1e-7 * Math.max(1, Math.abs(r)) && !roots.some(q => Math.abs(q - r) < 1e-6 * Math.max(1, Math.abs(r)))) roots.push(r); };
    let px = xs[0], py = fn(px);
    for (let i = 1; i < xs.length; i++) {
      const cx = xs[i], cy = fn(cx);
      if (Number.isFinite(py) && Number.isFinite(cy)) {
        if (py === 0) add(px);
        else if (py * cy < 0 && Math.abs(cy - py) < 1e6) { // bisection
          let lo = px, hi = cx, flo = py;
          for (let k = 0; k < 200; k++) { const mid = (lo + hi) / 2, fm = fn(mid); if (fm === 0) { lo = hi = mid; break; } if (fm * flo < 0) hi = mid; else { lo = mid; flo = fm; } }
          add((lo + hi) / 2);
        } else if (Math.abs(cy) < 1e-3) { // touching root: Newton polish
          let r = cx; for (let k = 0; k < 50; k++) { const h = 1e-7 * Math.max(1, Math.abs(r)), d = (fn(r + h) - fn(r - h)) / (2 * h); if (!d) break; r -= fn(r) / d; }
          add(r);
        }
      }
      px = cx; py = cy;
    }
    return roots.sort((a, b) => a - b).map(r => Math.abs(r) < 1e-12 ? 0 : r);
  }
  function solve(eq, x) {
    const f = simp({ t: 'bin', op: '-', a: eq.a, b: eq.b });
    const steps = [{ title: 'Equation', tex: tex(eq) }];
    const co = polyCoeffs(f, x);
    if (co) {
      const deg = co.length - 1;
      steps.push({ title: 'Move everything to one side and collect terms', tex: polyTex(co, x) + ' = 0' });
      if (deg === 0) {
        const ok = Math.abs(co[0]) < 1e-12;
        return { kind: 'solve', steps, answer: ok ? '\\text{Every value of } ' + x + ' \\text{ is a solution}' : '\\text{No solution}', answerText: ok ? 'Every value of ' + x + ' works (identity).' : 'No solution (contradiction).', roots: [] };
      }
      if (deg === 1) {
        const [b, a] = co, r = -b / a;
        steps.push({ title: 'Isolate the ' + x + ' term', tex: polyTex([0, a], x) + ' = ' + fmtNum(-b) });
        steps.push({ title: 'Divide both sides by ' + plainNum(a), tex: x + ' = \\frac{' + fmtNum(-b) + '}{' + fmtNum(a) + '} = ' + fmtNum(r) });
        steps.push({ title: 'Check', tex: '\\text{Substituting } ' + x + ' = ' + fmtNum(r) + '\\text{ makes both sides equal ✓}' });
        return { kind: 'solve', steps, answer: x + ' = ' + fmtNum(r), answerText: x + ' = ' + plainNum(r), roots: [r] };
      }
      if (deg === 2) {
        const [c, b, a] = co, D = b * b - 4 * a * c;
        steps.push({ title: 'Identify coefficients', tex: 'a = ' + fmtNum(a) + ',\\; b = ' + fmtNum(b) + ',\\; c = ' + fmtNum(c) });
        steps.push({ title: 'Discriminant', tex: '\\Delta = b^2 - 4ac = ' + fmtNum(b * b) + ' - ' + (4 * a * c < 0 ? '\\left(' + fmtNum(4 * a * c) + '\\right)' : fmtNum(4 * a * c)) + ' = ' + fmtNum(D) });
        steps.push({ title: 'Quadratic formula', tex: x + ' = \\frac{-b \\pm \\sqrt{\\Delta}}{2a} = \\frac{' + fmtNum(-b) + ' \\pm \\sqrt{' + fmtNum(D) + '}}{' + fmtNum(2 * a) + '}' });
        const intCo = co.every(Number.isInteger);
        if (Math.abs(D) < 1e-12) {
          const r = -b / (2 * a); steps.push({ title: 'Δ = 0, so there is one repeated root', tex: x + ' = ' + fmtNum(r) });
          return { kind: 'solve', steps, answer: x + ' = ' + fmtNum(r), answerText: x + ' = ' + plainNum(r) + ' (double root)', roots: [r] };
        }
        if (D > 0) {
          const r1 = (-b - Math.sqrt(D)) / (2 * a), r2 = (-b + Math.sqrt(D)) / (2 * a), lo = Math.min(r1, r2), hi = Math.max(r1, r2);
          let exact = '';
          if (intCo && Number.isInteger(D) && !Number.isInteger(Math.sqrt(D))) {
            const [k, m] = sqrtSimplify(D); const g = FUNCS.gcd(FUNCS.gcd(Math.abs(b), k), Math.abs(2 * a)) * Math.sign(2 * a);
            const nb = -b / g, nk = k / g, den = 2 * a / g;
            const num = (nb ? fmtNum(nb) + ' \\pm ' : '\\pm ') + (Math.abs(nk) === 1 ? '' : fmtNum(Math.abs(nk))) + '\\sqrt{' + m + '}';
            exact = den === 1 ? num : '\\frac{' + num + '}{' + fmtNum(den) + '}';
            steps.push({ title: 'Simplify the radical', tex: '\\sqrt{' + D + '} = ' + (k === 1 ? '' : k) + '\\sqrt{' + m + '} \\;\\Rightarrow\\; ' + x + ' = ' + exact });
          }
          steps.push({ title: 'Two real roots', tex: x + '_1 = ' + fmtNum(lo) + ',\\quad ' + x + '_2 = ' + fmtNum(hi) });
          const ans = exact ? x + ' = ' + exact + ' \\approx ' + plainNum(+lo.toPrecision(6)) + ',\\ ' + plainNum(+hi.toPrecision(6)) : x + ' = ' + fmtNum(lo) + ' \\text{ or } ' + x + ' = ' + fmtNum(hi);
          return { kind: 'solve', steps, answer: ans, answerText: x + ' = ' + plainNum(lo) + ' or ' + x + ' = ' + plainNum(hi), roots: [lo, hi] };
        }
        const re = -b / (2 * a), im = Math.sqrt(-D) / Math.abs(2 * a);
        steps.push({ title: 'Δ < 0, so the roots are complex', tex: x + ' = ' + fmtNum(re) + ' \\pm ' + fmtNum(im) + 'i' });
        return { kind: 'solve', steps, answer: x + ' = ' + fmtNum(re) + ' \\pm ' + fmtNum(im) + 'i', answerText: x + ' = ' + plainNum(re) + ' ± ' + plainNum(im) + 'i (no real roots)', roots: [] };
      }
    }
    steps.push({ title: 'Rewrite as f(' + x + ') = 0', tex: 'f(' + x + ') = ' + tex(f) });
    steps.push({ title: 'Search for sign changes on [-10000, 10000] and refine by bisection', tex: '\\text{numerical method, about 12 significant digits}' });
    const fn = v => { try { return evaluate(f, { [x]: v }); } catch (e) { return NaN; } };
    const roots = numericRoots(fn);
    if (!roots.length) return { kind: 'solve', steps, answer: '\\text{No real root found in } [-10^4, 10^4]', answerText: 'No real root found in [-10000, 10000].', roots: [] };
    const shown = roots.slice(0, 12);
    return { kind: 'solve', steps, answer: shown.map((r, i) => x + (shown.length > 1 ? '_{' + (i + 1) + '}' : '') + ' \\approx ' + plainNum(+r.toPrecision(10))).join(',\\; '), answerText: shown.map(r => x + ' ≈ ' + plainNum(+r.toPrecision(10))).join(', ') + (roots.length > 12 ? ' (and more)' : ''), roots: shown };
  }

  function simpsons(fn, a, b) {
    const n = 2000, h = (b - a) / n; let s = fn(a) + fn(b);
    for (let i = 1; i < n; i++) s += fn(a + i * h) * (i % 2 ? 4 : 2);
    return s * h / 3;
  }

  // ---------- top level: understand a request ----------
  function stripWords(s) {
    return s.trim().replace(/[?]+$/, '')
      .replace(/^(please\s+)?(what\s+is|what's|calculate|compute|evaluate|simplify|work out|find|hesapla|çöz|cozum|solve)\s*(the\s+value\s+of\s+)?:?\s*/i, '');
  }
  function run(input) {
    let s = String(input || '').trim();
    if (!s) throw new Error('Type a calculation or equation');
    let m;
    // derivative
    if ((m = s.match(/^(?:d\/d([a-z])\s*|(?:the\s+)?(?:derivative|differentiate|türev)(?:\s+of)?\s+)(.+?)(?:\s+(?:with respect to|wrt)\s+([a-z]))?$/i))) {
      const ast = parse(m[2]); if (ast.t === 'eq') throw new Error('Differentiate an expression, not an equation');
      const x = (m[1] || m[3] || [...vars(ast)][0] || 'x').toLowerCase(); const d = diff(ast, x);
      return { kind: 'derivative', steps: [{ title: 'Function', tex: 'f(' + x + ') = ' + tex(ast) }, { title: 'Apply sum, product, quotient, power and chain rules', tex: "f'(" + x + ') = ' + tex(d) }], answer: "\\frac{d}{d" + x + '}\\left[' + tex(ast) + '\\right] = ' + tex(d), answerText: "f'(" + x + ') = ' + toText(d), plot: { ast, x, d } };
    }
    // definite integral
    if ((m = s.match(/^(?:integrate|integral(?:\s+of)?|∫|integral)\s+(.+?)\s+(?:d([a-z])\s+)?from\s+(\S+)\s+to\s+(\S+)$/i))) {
      const ast = parse(m[1]); const x = (m[2] || [...vars(ast)][0] || 'x').toLowerCase();
      const a = evaluate(parse(m[3])), b = evaluate(parse(m[4]));
      const v = simpsons(t => evaluate(ast, { [x]: t }), a, b);
      return { kind: 'integral', steps: [{ title: 'Definite integral', tex: '\\int_{' + fmtNum(a) + '}^{' + fmtNum(b) + '} ' + tex(ast) + '\\, d' + x }, { title: 'Composite Simpson rule, 2000 intervals', tex: '\\approx ' + plainNum(+v.toPrecision(10)) }], answer: '\\int_{' + fmtNum(a) + '}^{' + fmtNum(b) + '} ' + tex(ast) + '\\, d' + x + ' \\approx ' + fmtNum(+v.toPrecision(10)), answerText: '≈ ' + plainNum(+v.toPrecision(10)), plot: { ast, x, shade: [a, b] } };
    }
    s = stripWords(s);
    const forM = s.match(/^(.*?)\s+for\s+([a-z])$/i); let target = null;
    if (forM) { s = forM[1]; target = forM[2].toLowerCase(); }
    const ast = parse(s);
    if (ast.t === 'eq') {
      const vs = [...new Set([...vars(ast.a), ...vars(ast.b)])];
      const x = target || (vs.includes('x') ? 'x' : vs[0]);
      if (!x) { const l = evaluate(ast.a), r = evaluate(ast.b); const ok = Math.abs(l - r) < 1e-9 * Math.max(1, Math.abs(l)); return { kind: 'check', steps: [{ title: 'Evaluate both sides', tex: fmtNum(l) + (ok ? ' = ' : ' \\neq ') + fmtNum(r) }], answer: ok ? '\\text{True}' : '\\text{False}', answerText: ok ? 'True' : 'False' }; }
      if (vs.length > 1) throw new Error('This engine solves for one variable; other letters (' + vs.filter(v => v !== x).join(', ') + ') need values. Try Explain with AI.');
      return Object.assign(solve(ast, x), { plot: { ast: simp({ t: 'bin', op: '-', a: ast.a, b: ast.b }), x } });
    }
    const vs = [...vars(ast)];
    if (vs.length === 0) {
      const v = evaluate(ast);
      const steps = [{ title: 'Expression', tex: tex(ast) }];
      if (ast.t === 'bin') steps.push({ title: 'Evaluate left side, then right side', tex: tex(ast.a) + ' = ' + fmtNum(evaluate(ast.a)) + ',\\quad ' + tex(ast.b) + ' = ' + fmtNum(evaluate(ast.b)) });
      const ap = Number.isInteger(v) || !Number.isFinite(v) ? '' : ' \\approx ' + plainNum(+v.toPrecision(12));
      return { kind: 'evaluate', steps, answer: (tex(ast) === fmtNum(v) ? '' : tex(ast) + ' = ') + fmtNum(v) + (fmtNum(v).includes('frac') ? ap : ''), answerText: plainNum(v), value: v };
    }
    if (vs.length === 1) {
      const x = vs[0], s2 = simp(ast); const co = polyCoeffs(ast, x);
      const steps = [{ title: 'Expression in ' + x, tex: tex(ast) }];
      const form = co ? polyTex(co, x) : tex(s2);
      if (form !== tex(ast)) steps.push({ title: co ? 'Expand and collect like terms' : 'Simplify', tex: form });
      return { kind: 'simplify', steps, answer: tex(ast) + ' = ' + form, answerText: co ? polyTexToText(co, x) : toText(s2), plot: { ast, x } };
    }
    throw new Error('Several variables (' + vs.join(', ') + '): use Explain with AI for symbolic work.');
  }
  function polyTexToText(co, x) { return polyTex(co, x).replace(/\^\{(\d+)\}/g, '^$1').replace(/\\frac\{(\d+)\}\{(\d+)\}/g, '$1/$2'); }
  function toText(n) { return tex(n).replace(/\\left|\\right/g, '').replace(/\\frac\{([^{}]*)\}\{([^{}]*)\}/g, '($1)/($2)').replace(/\\cdot/g, '·').replace(/\\(sin|cos|tan|ln|log|exp|sqrt|pi)/g, '$1').replace(/[{}]/g, '').replace(/\\/g, ''); }
  function compile(ast, x) { return v => { try { return evaluate(ast, { [x]: v }); } catch (e) { return NaN; } }; }

  const api = { parse, evaluate, tex, run, solve, diff, simp, vars, compile, fmtNum, plainNum, looksLikeMath };
  function looksLikeMath(s) {
    s = String(s).trim();
    if (/^(d\/d[a-z]|derivative|differentiate|integrate|integral|türev|solve|çöz|hesapla)\b/i.test(s)) return true;
    if (!/\d/.test(s) && !/[a-z]\s*[\^=]/i.test(s)) return false;
    if (/[a-z]{4,}/i.test(s.replace(/\b(sqrt|sin|cos|tan|log|ln|exp|abs|pi|what|is|calculate|compute|evaluate|simplify|solve|for|of|plus|minus|times|divided|by|squared|cubed|floor|ceil|round|asin|acos|atan|cbrt|factorial)\b/gi, ''))) return false;
    try { parse(stripWords(s).replace(/\s+for\s+[a-z]$/i, '')); return true; } catch (e) { return false; }
  }
  if (typeof module !== 'undefined' && module.exports) module.exports = api; else root.NXMath = api;
})(typeof window !== 'undefined' ? window : globalThis);
