// Finite checks for the quadratic fiber identities used in the U³ estimate.
// The additive transforms and all moments use probability measures.
// Run with node scripts/check-quadratic-fibers.mjs

function checkQuadraticFibers(limit = 31) {
  const range = n => Array.from({length: n}, (_, i) => i)
  const gcd = (a, b) => b === 0 ? a : gcd(b, a % b)
  const residue = (a, q) => ((a % q) + q) % q
  const times = ([a, b], [c, d]) => [a*c - b*d, a*d + b*c]
  const bar = ([a, b]) => [a, -b]
  const normSq = ([a, b]) => a*a + b*b
  const wave = x => [Math.cos(2*Math.PI*x), Math.sin(2*Math.PI*x)]
  const add = ([a, b], [c, d]) => [a+c, b+d]
  const sum = (s, f) => s.reduce((x, i) => add(x, f(i)), [0, 0])
  const total = (s, f) => s.reduce((x, i) => x + f(i), 0)

  let maxError = 0
  let checked = 0
  let primitive = 0
  let checks = 0

  function atMost(a, b) {
    ++checks
    if (!Number.isFinite(a+b) || a > b + 3e-9) {
      throw new Error('Failed comparison ' + a + ' <= ' + b)
    }
  }

  function equal(a, b) {
    const error = Math.abs(a-b)
    maxError = Math.max(error, maxError)
    atMost(error, 0)
  }

  // Extend a character of a subgroup to the next cyclic quotient.
  // This includes modulus one and even moduli with noncyclic unit groups.
  function characters(q, units, initial = new Map([[1 % q, 0]])) {
    const b = units.find(u => !initial.has(u))
    if (b === undefined) return [initial]
    let p = b
    let order = 1
    while (!initial.has(p)) {
      p = p*b % q
      ++order
    }
    const result = []
    for (let i = 0; i < order; ++i) {
      const ext = new Map(initial)
      let w = b
      for (let j = 1; j < order; ++j) {
        for (const [z, v] of initial) {
          ext.set(w*z % q, v + j*(initial.get(p) + i) / order)
        }
        w = w*b % q
      }
      result.push(...characters(q, units, ext))
    }
    return result
  }

  for (let q = 1; q <= limit; ++q) {
    const I = range(q)
    const units = I.filter(x => gcd(x, q) === 1)
    const divisors = I.map(i => i + 1).filter(d => q % d === 0)
    const family = characters(q, units)
    equal(family.length, units.length)

    const fibers = I.map(d => {
      const r = I.map(x => x*(x+d) % q)
      const K = I.map(() => 0)
      r.forEach(t => ++K[t])
      return {r, K, energy: total(K, v => v*v) / q}
    })

    const collisions = total(fibers, f => f.energy) / q
    equal(collisions, total(I, x => gcd(x, q)) / q)
    atMost(collisions, divisors.length)

    for (const char of family) {
      ++checked
      const v = I.map(x => char.has(x) ? wave(char.get(x)) : [0, 0])
      const cond = divisors.find(d => units.every(z => units.every(w =>
        z % d !== w % d || normSq(add(v[z], times([-1, 0], v[w]))) < 1e-14)))
      const peak = Math.sqrt(Math.max(...I.map(k =>
        normSq(sum(I, x => times(v[x], wave(-k*x/q))))))) / q

      if (cond === q) {
        equal(peak, 1 / Math.sqrt(q))
        ++primitive
      }

      let direct = 0
      let viaFibers = 0
      for (const d of I) {
        const {r, K, energy} = fibers[d]
        const c = I.map(t => normSq(sum(I, x =>
          times(v[residue(r[x]-t, q)], bar(v[r[x]])))) / (q*q))
        const weighted = total(I, t => K[t]*c[t]) / q
        atMost(total(c, a => a) / q, peak*peak*energy)
        atMost(weighted, peak*energy)
        viaFibers += weighted / q
        // Independent formula in the original coordinates with k = h + d.
        const actual = total(I, h => normSq(sum(I, x => times(
          times(v[x], bar(v[(x+h) % q])),
          times(bar(v[(x+h+d) % q]), v[(x+2*h+d) % q])
        )))) / (q*q*q)
        equal(actual, weighted)
        direct += actual / q
      }
      equal(direct, viaFibers)
      atMost(direct, peak*collisions)
    }
  }

  return {limit, checked, primitive, checks, maxError}
}

console.log(checkQuadraticFibers())
