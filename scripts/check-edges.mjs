// Finite checks for the symmetric Cauchy step in the three-slope bound.
// Run with node scripts/check-edges.mjs

function checkEdges(seed = 442, rounds = 40) {
  let n = seed
  function random() {
    n = (Math.imul(n, 1664525) + 1013904223) >>> 0
    return n / 4294967296
  }
  let maxError = 0
  let inequalities = 0
  let equations = 0
  let pairs = 0
  let shifts = 0
  let separated = 0

  const range = k => Array.from({length: k}, (_, i) => i)
  const add = ([a, b], [c, d]) => [a+c, b+d]
  const star = ([a, b]) => [a, -b]
  const mul = ([a, b], [c, d]) => [a*c-b*d, b*c+a*d]
  const normSq = ([a, b]) => a*a+b*b
  const scale = ([a, b], c) => [a*c, b*c]
  const wave = x => [Math.cos(2*Math.PI*x), Math.sin(2*Math.PI*x)]
  const sum = (s, f) => s.reduce((x, i) => add(x, f(i)), [0, 0])
  const mean = (s, f) => scale(sum(s, f), 1 / s.length)
  const total = (s, f) => s.reduce((x, i) => x + f(i), 0)
  const average = (s, f) => total(s, f) / s.length
  const dyad = x => range(Math.floor(2*x)-Math.floor(x)).map(i => i+1+Math.floor(x))

  function atMost(a, b) {
    ++inequalities
    if (!Number.isFinite(a+b) || a > b + 2e-8) throw Error('Failed inequality')
  }
  function equal(x, y) {
    ++equations
    const err = Math.sqrt(normSq(add(x, scale(y, -1))))
    if (!Number.isFinite(err) || err > 5e-9) throw Error('Failed equality')
    maxError = Math.max(maxError, err)
  }

  for (let step = 0; step < rounds; ++step) {
    const p = [5, 7, 11, 13, 17, 19, 23, 29][step % 8]
    const I = range(p)
    const mod = x => ((x % p) + p) % p
    const M = 2 + step % 3 + random()
    const N = M + 1 + 2*random()
    const S = [0.35, 0.8, 1.3, 1.56, 2, 0.55][step % 6]
    const ms = dyad(M)
    const ns = dyad(N)
    function randomFunction() {
      const row = I.map(() => scale(wave(random()), step % 2 ? Math.sqrt(random()) : 1))
      return i => row[mod(i)]
    }

    const A = randomFunction(), B = randomFunction()
    const F = randomFunction(), G = randomFunction(), H = randomFunction()
    const u = mod(step*3-2)
    const v = mod(u+1+Math.floor(random()*(p-1)))
    const w = I.filter(x => x !== u && x !== v)[Math.floor(random()*(p-2))]
    const d = mod(w-v)
    const a = I.find(x => mod(x*d-v+u) === 0)
    const actual = mean(ms, m => mean(ns, j => mul(mul(A(m), B(j)), mean(I, x =>
      mul(mul(F(x+u*m*j), G(x+v*m*j)), H(x+w*m*j))))))
    const V = (m, j, x) => mul(G(d*(x+a*m*j)), H(d*(x+(a+1)*m*j)))
    const normalized = mean(ns, j => mul(B(j), mean(ms, m => mean(I, x =>
      mul(mul(A(m), F(d*x)), V(m, j, x))))))
    equal(actual, normalized)
    const cross = (m, j, k) => mean(I, x => mul(V(m, j, x), star(V(m, k, x))))
    const fourth = average(ns, j => average(ns, k =>
      normSq(mean(ms, m => cross(m, j, k)))))
    atMost(normSq(actual)**2, fourth)

    let recoveredFourth = 0
    let upper = 0
    for (let h = -Math.floor(2*N); h <= Math.floor(2*N); ++h) {
      const J = ns.filter(j => ns.includes(j+h))
      if (!J.length) continue
      ++shifts
      const transform = (f, i, k) => mean(I, x =>
        mul(mul(f(d*(x+i)), star(f(d*x))), wave(-x*k/p)))
      const data = ms.map(m => I.map(k => {
        const left = transform(G, a*h*m, -k)
        const right = transform(H, (a+1)*h*m, k)
        return {m, r: mod(m*k), L: normSq(left), R: normSq(right), v: mul(left, right)}
      }))
      const near = r => Math.min(mod(r), mod(-r)) <= p*S/N
      const view = I.map(r => average(data, row =>
        total(row, o => near(o.r-r) ? o.R : 0)))
      const peak = Math.max(...view)
      const direct = total(J, j => normSq(mean(ms, m => cross(m, j+h, j))))
      recoveredFourth += direct
      for (const j of J) for (const row of data) {
        equal(cross(row[0].m, j+h, j), sum(row, o => mul(o.v, wave(o.r*j/p))))
      }

      let close = 0
      let first = 0
      let second = 0
      let absolute = 0
      let expansion = [0, 0]
      for (const row of data) for (const o of row)
        for (const other of data) for (const z of other) {
          const phase = sum(J, j => wave((o.r-z.r)*j/p))
          const val = mul(mul(o.v, star(z.v)), phase)
          expansion = add(expansion, val)
          ++pairs
          const coeff = Math.sqrt(normSq(o.v)*normSq(z.v))
          if (near(o.r-z.r)) {
            const c = o.L*z.R
            const q = o.R*z.L
            close += coeff
            first += c
            second += q
            atMost(2*coeff, c+q)
            atMost(Math.sqrt(normSq(val)), N*(c+q))
          } else {
            ++separated
            atMost(Math.sqrt(normSq(phase)), N/(2*S))
            atMost(Math.sqrt(normSq(val)), N/(2*S)*coeff)
          }
          absolute += Math.sqrt(normSq(val))
        }

      const r = ms.length**2
      equal([first/r, 0], [second/r, 0])
      equal([direct, 0], scale(expansion, 1/r))
      atMost(close/r, first/r)
      atMost(first/r, peak)
      atMost(absolute/r, N/(2*S) + 2*N*peak)
      atMost(direct, absolute/r)
      upper += N/(2*S) + 2*N*peak
    }
    equal([recoveredFourth / ns.length**2, 0], [fourth, 0])
    atMost(fourth, upper / ns.length**2)
  }

  return {seed, rounds, shifts, pairs, separated, inequalities, equations, maxError}
}

console.log(checkEdges())
