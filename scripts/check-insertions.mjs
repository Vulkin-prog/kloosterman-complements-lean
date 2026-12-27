// Check the identities for both insertions of §10.
// Run with node scripts/check-insertions.mjs

function checkInsertions(rounds = 14) {
  const range = n => Array.from({length: n}, (_, i) => i)
  const add = ([a, b], [c, d]) => [a+c, b+d]
  const star = ([a, b]) => [a, -b]
  const mul = ([a, b], [c, d]) => [a*c-b*d, b*c+a*d]
  const scale = ([a, b], z) => [a*z, b*z]
  const norm = a => Math.hypot(a[0], a[1])
  const minus = (a, b) => add(a, scale(b, -1))
  const wave = r => [Math.cos(2*Math.PI*r), Math.sin(2*Math.PI*r)]
  const sum = (s, f) => s.reduce((x, i) => add(x, f(i)), [0, 0])
  const mean = (s, f) => scale(sum(s, f), 1 / s.length)
  const total = (s, f) => s.reduce((x, i) => x + f(i), 0)
  const average = (s, f) => total(s, f) / s.length

  let seed = 60
  let checks = 0
  let error = 0
  const uniform = () => {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0
    return seed / 4294967296
  }
  function atMost(a, b) {
    ++checks
    if (!Number.isFinite(a+b) || a > b + 1e-9) throw Error('Failed inequality')
  }
  function equal(a, b) {
    const diff = norm(minus(a, b))
    error = Math.max(error, diff)
    atMost(diff, 0)
  }

  for (let step = 0; step < rounds; ++step) {
    const p = [5, 7, 11, 13][step % 4]
    const I = range(p)
    const mod = x => ((x % p) + p) % p
    const vertex = V => x => V[mod(x)]
    function randomWeight() {
      const row = I.map(() => scale(wave(uniform()), 0.1+uniform()*0.9))
      return vertex(row)
    }
    const F = step % 5 === 0 ? x => wave(mod(x)**2/p) : randomWeight()
    const B = randomWeight()
    const G = randomWeight()
    const a = randomWeight()
    const b = randomWeight()
    const A = [3, 4]
    const D = [4, 5, 6]
    const conv = I.map(() => [0, 0])
    for (const i of A) for (const j of D) conv[mod(i*j)] =
      add(conv[mod(i*j)], mul(a(i), b(j)))
    const V = vertex(conv)

    // Direct recursion in all three increments.
    const delta = (f, h) => x => mul(f(x+h), star(f(x)))
    function mixed(j, origin, f) {
      if (j === 0) return mean(I, origin)
      return mean(I, h => mixed(j-1,
        x => mul(origin(x), star(f(x+h))), x => mul(f(x), star(f(x+h)))))
    }

    const ft = (f, k) => mean(I, x => mul(f(x), wave(-k*x/p)))
    const fourth = total(I, k => norm(ft(F, k))**4)
    const eighth = mixed(3, F, F)
    const direct = mixed(3, B, F)
    equal(eighth, [eighth[0], 0])
    atMost(0, eighth[0])
    equal(mixed(2, F, F), [fourth, 0])

    const side = (origin, h, k) => mean(I, x => mul(
      mul(origin(x), star(F(x+h))), mul(star(F(x+k)), F(x+h+k))))
    const split = mean(I, h => mean(I, k => mul(side(B, h, k), star(side(F, h, k)))))
    equal(direct, split)
    const sideEnergy = average(I, h => average(I, k => norm(side(B, h, k))**2))
    equal([sideEnergy, 0], mean(I, z => mixed(2, delta(B, z), delta(F, z))))
    atMost(norm(direct)**2, sideEnergy*eighth[0])

    const bill = total(I, k => Math.max(...I.map(z => norm(ft(delta(B, z), k))))**2)
    for (const z of I) {
      const BF = delta(B, z)
      const FF = delta(F, z)
      const dual = sum(I, k => scale(mul(ft(BF, k), star(ft(FF, k))), norm(ft(FF, k))**2))
      equal(mixed(2, BF, FF), dual)
    }
    atMost(norm(direct)**4, bill*fourth*eighth[0]**3)

    // Evaluate the folded expression with three independent slopes.
    const half = I.find(t => mod(2*t+1) === 0)
    const twoThirds = I.find(t => mod(3*t+2) === 0)
    const folded = (x, y, u, v) => {
      const second = 2*(y+half*x)
      const third = 3*(y+twoThirds*x)
      const one = star(mul(mul(F(y), F(y+u)), F(y+v)))
      const two = mul(mul(F(second+u), F(second+v)), F(second+u+v))
      return mul(mul(one, two), star(F(third+u+v)))
    }
    const fromProducts = mean(I, u => mean(I, v => sum(A, i => sum(D, j =>
      mul(mul(a(i), b(j)), mean(I, y => folded(i*j, y, u, v)))))))
    equal(mixed(3, V, F), scale(fromProducts, 1/p))

    const tau = 1.3 + uniform()
    const scaled = mixed(3, x => scale(V(x), 1/tau**2), x => scale(F(x), 1/tau))
    equal(mixed(3, V, F), scale(scaled, tau**9))
    const peak = Math.max(...I.map(k => norm(ft(F,k))))
    const sup = Math.max(...I.map(x => norm(F(x))))
    atMost(fourth, peak**2 * sup**2)

    const C = x => add(F(x), add(B(x), G(x)))
    const insertC = mixed(3, C, F)
    equal(insertC, add(eighth, add(mixed(3, G, F), direct)))
    const T = Math.max(norm(insertC)**(1/8), (bill * fourth)**(1/8),
      norm(mixed(3, G, G))**(1/8))
    atMost(norm(eighth)**(1/8), 2*T)
  }
  return {rounds, checks, error}
}

// Check the powers of X exactly. The common denominator need not be minimal.
function checkExponents() {
  const scale = 10n**13n * 600n * 2500n * 5948292n * 75264n
  function fraction(n, d) {
    if (scale % d !== 0n) throw Error('Inexact denominator')
    return n * (scale / d)
  }
  const gamma = fraction(1n, 5n)
  const kappa = fraction(1n, 2500n)
  const delta = kappa / 5948292n
  const beta = fraction(1n, 600n)
  const zeta = kappa / 4n
  const eta = zeta / 75264n
  const eps = fraction(1n, 10n**13n)
  const alpha = 82n * eps
  const c = fraction(8n, 10n**12n)
  const costs = [
    [23176696n*delta, gamma], [5948292n*delta, kappa],
    [4n*(kappa+eps), beta], [10n*eps + 8n*alpha, delta],
    [6n*zeta + eps + 8n*alpha, 4n*kappa], [alpha + eps, eta]
  ]
  if (costs.some(([x, y]) => x > y) || c >= alpha || delta <= 0n || eps <= 0n ||
      eta*75264n !== zeta || zeta*4n !== kappa || delta*5948292n !== kappa)
    throw Error('Insufficient saving')
  return {checks: costs.length+6, exponent: Number(c)/Number(scale)}
}

console.log(checkInsertions())
console.log(checkExponents())
