// Independent checks of a mixed cube restricted to a subgroup.
// Run with node scripts/check-subgroup.mjs

function checkSubgroup() {
  const range = n => Array.from({length: n}, (_, i) => i)
  const add = ([a, b], [c, d]) => [a+c, b+d]
  const times = ([a, b], [c, d]) => [a*c-b*d, b*c+a*d]
  const bar = ([a, b]) => [a, -b]
  const scale = ([a, b], k) => [k*a, k*b]
  const norm = ([a, b]) => Math.hypot(a, b)
  const wave = x => [Math.cos(2*Math.PI*x), Math.sin(2*Math.PI*x)]
  const sum = (s, f) => s.reduce((x, i) => add(x, f(i)), [0, 0])
  const shift = (w, h) => ((w & 1) ? h[0] : 0) +
    ((w & 2) ? h[1] : 0) + ((w & 4) ? h[2] : 0)
  const odd = [false, true, true, false, true, false, false, true]
  const vertices = range(8)
  let seed = 7949
  function uniform() {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0
    return seed / 4294967296
  }
  const value = () => scale(wave(uniform()), 0.6 + uniform()*0.4)
  const cmp = (a, b) => {
    if (!Number.isFinite(a+b) || a > b + 1e-10) throw Error('Mismatch')
  }

  function cube(size, values) {
    const I = range(size)
    let mixed = [0, 0]
    for (const a of I) for (const b of I) for (const c of I) {
      const row = vertices.map(w => shift(w, [a, b, c]))
      mixed = add(mixed, sum(I, x => vertices.reduce((product, w) => {
        const v = values[w][(x+row[w]) % size]
        return times(product, odd[w] ? bar(v) : v)
      }, [1, 0])))
    }
    return scale(mixed, size ** -4)
  }

  let maxError = 0
  let cases = 0
  // Use one representative for each increment modulo l.
  for (const [l, m] of [[1, 3], [2, 1], [2, 3], [3, 3], [4, 2], [3, 4], [5, 2]]) {
    const values = vertices.map(w => range(l*m).map(x =>
      w === 0 && x % l !== 0 ? [0, 0] : value()))
    const original = cube(l*m, values)
    const source = values[0].filter((v, i) => i % l === 0)
    const normU = norm(cube(m, vertices.map(() => source))) ** (1/8)
    const D = range(l)
    let pooled = [0, 0]
    for (const a of D) for (const b of D) for (const c of D) {
      const slices = vertices.map(w => range(m).map(x =>
        values[w][(l*x + shift(w, [a, b, c])) % (l*m)]))
      pooled = add(pooled, cube(m, slices))
    }
    const error = norm(add(original, scale(pooled, -(l ** -4))))
    maxError = Math.max(maxError, error)
    cmp(error, 0)
    cmp(norm(original), normU/l)
    ++cases
  }
  return {cases, maxError}
}

console.log(checkSubgroup())
