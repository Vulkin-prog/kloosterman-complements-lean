// Independent period, collision, and variation checks for the envelope in §10.
// Run with node scripts/check-peaks.mjs

function checkPeaks() {
  const I = n => Array.from({length: n}, (_, i) => i)
  const mod = (x, p) => ((x % p) + p) % p
  const gcd = (a, b) => b ? gcd(b, a % b) : a
  const circ = x => Math.abs(x-Math.round(x))
  const e = t => [Math.cos(2*Math.PI*t), Math.sin(2*Math.PI*t)]
  const add = ([a,b], [c,d]) => [a+c, b+d]
  const star = ([a,b]) => [a, -b]
  const sub = ([a,b], [c,d]) => [a-c,b-d]
  const mul = ([a,b], [c,d]) => [a*c-b*d, a*d+b*c]
  const abs = z => Math.hypot(z[0], z[1])
  const scale = ([a,b], x) => [a*x, b*x]
  const sum = (A, f) => A.reduce((s, j) => add(s, f(j)), [0, 0])
  const total = (A, f) => A.reduce((s, j) => s+f(j), 0)
  const ft = (A, f, u) => scale(sum(A, j => mul(f(j), e(-u*j))), 1/A.length)
  const wave = (K, p, a, b) => K / (K + p*circ(a-b))

  let checks = 0, error = 0, periods = 0, pairs = 0, spectra = 0
  function le(a, b) {
    ++checks
    if (!Number.isFinite(a+b) || a > b+2e-9) throw Error(['estimate', a, b])
  }
  function same(a, b) {
    const gap = abs(sub(a,b))
    le(gap, 0)
    error = Math.max(error, gap)
  }
  // Delta Fourier coefficients of a sparse periodic sequence. Quadratic
  // chirps of odd length have constant Fourier magnitude, even at 0.
  for (const [l,d] of [[1,1], [1,3], [2,3], [5,3], [1,5], [2,5], [3,7], [2,9]]) {
    const q = l*d
    const f = x => e(mod(x*x,d)/d)
    const a = i => i%l === 0 ? f(i/l) : [0,0]
    for (const k of I(q)) {
      same(ft(I(q), a, k/q), scale(ft(I(d), f, k/d), 1/l))
      le(abs(ft(I(q), a, k/q)), Math.sqrt(d)/q)
    }
    for (const [s,h] of [[1,1], [2,3], [1,5], [3,5], [2,7]]) {
      const r = s*h
      const m = q*r/gcd(q,r)
      const J = I(m)
      const b = j => j%s === 0 ? e(-mod((j/s)**2+j/s,h)/h) : [0,0]
      for (const y of [-r-1, 0, q+1]) {
        ++periods
        const v = i => mul(a(i+y),star(b(i)))
        const c = J.map(k => ft(J, v, k/m))
        for (const k of J) {
          const sol = J.filter(t => mod(q*t,m) === 0 && mod(r*(t-k),m) === 0)
          if (sol.length !== gcd(q,r)) throw Error('Period intersection')
          le(abs(c[k]), Math.sqrt(d*h)/m)
        }

        // Include negative shifts, disjoint supports and a sharp truncation.
        const p = 59, P = I(p)
        const smooth = n => n >= 2 && n <= 22 ?
          scale(e(1.7*Math.log(n)), Math.min(1, n/8, (23-n)/5)) : [0,0]
        const w = i => mul(smooth(i+y), star(smooth(i)))
        const variation = abs(w(0)) + total(I(p-1), i => abs(sub(w(i+1), w(i)))) + abs(w(p-1))
        const K = Math.max(variation, 1)
        for (const k of [0, 1, 8, 29, 58]) {
          const direct = ft(P, i => mul(w(i), v(i)), k/p)
          const coeff = J.map(j => ft(P, w, k/p-j/m))
          same(direct, sum(J, j => mul(c[j],coeff[j])))
          for (const j of J) le(abs(coeff[j]), 2*wave(K,p,k/p,j/m))
          const bound = 2*Math.sqrt(d*h)/m * total(J, j => wave(K,p,k/p,j/m))
          le(abs(direct), bound)
        }
      }
    }
  }

  for (let q = 1; q <= 60; ++q) for (let r = 1; r <= 60; ++r) {
    let count = 0
    for (let a = 0; a < q; ++a) for (let b = 0; b < r; ++b) count += +(a*r === b*q)
    if (count !== gcd(q,r)) throw Error('Collision count')
    ++pairs
  }

  for (const [H,p] of [[1,1], [2,127], [3,769], [4,5003], [11,6113], [33,947]]) {
    const R = I(H).map(i => i+1)
    const P = I(p)
    const harmonic = total(R, m => 1/m)
    const energy = total(R, m => total(R, n => gcd(m,n)/(m*n)))
    le(energy, harmonic**3)
    for (const K of [1, 1.7, 7]) {
      ++spectra
      const peak = P.map(() => 0)
      const all = P.map(() => 0)
      for (const m of R) for (const a of I(m)) {
        let local = 0
        for (const k of P) {
          const t = wave(K,p,k/p,a/m)
          all[k] += t/m
          if (circ(k/p-a/m) <= 1/(4*H**2)) peak[k] += t/m
          local += t*t
        }
        le(local,16*K)
      }
      for (const k of P) le(all[k],peak[k]+4*K*H**3/p)
      le(total(P, k => peak[k]**2),16*K*energy)
      le(total(P, k => all[k]**2),32*K*harmonic**3 + 32*K**2*H**6/p)
    }
  }
  return {checks, periods, pairs, spectra, error}
}

console.log(checkPeaks())
