// Exact arithmetic for the specialization of §§4 and 12.
// Run with node scripts/check-prime-scale.mjs
import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

const src = p => readFileSync(new URL('../' + p + '.lean', import.meta.url), 'utf8')
const local = f => src('KloostermanComplements/' + f)
const prime = f => src('Conjectures/Goldbach/Bfi1987FixedResidueAverageBeyondSqrtLogPower/' + f)
const frame = local('FrameBound')
const central = prime('FinalCentral')
const weights = prime('FinalWeights')
const fixed = local('PrimeFixed')
const result = local('PrimeConclusion')
const divUp = (a,b) => (a+b-1n)/b
const max = (a,b) => a > b ? a : b
const scale = 10n**18n
const rank = 5n*scale
const d = 284n
const radius = 137n
assert(frame.includes('frameDegree : ℕ := ' + rank))
assert(frame.includes('frameDelta : ℝ := ' + d + ' /'))
assert(weights.includes('rank : ℕ := ' + rank))
assert(central.includes('narrow : ℝ := ' + radius + '/' + scale))

// Powers of the small parameter r when x = r^(2k) and t ≤ narrow/100.
const denom = 100n*scale
const qLower = divUp(rank*radius,denom)
const qUpper = 2n*rank*radius/scale
assert.equal(qUpper*scale,2n*rank*radius)
const mLower = qUpper + divUp(6n*rank*radius,denom)
const mUpper = qUpper + divUp(5n*rank*radius,denom)
const width = max(mLower,mUpper)
assert.deepEqual([qLower,qUpper,mLower,mUpper],[7n,1370n,1412n,1405n])
assert(central.includes('rank-' + width))
assert(central.includes('rank+' + width))
const level = width + 2n
const middle = 5n*d
assert(level + 6n <= middle)
for (const sign of ['-','+']) {
  assert(weights.includes('rank'+sign+level))
  assert(weights.includes('rank'+sign+middle))
  assert(frame.includes('frameDegree'+sign+middle))
}
const zmin = 1400000n, zmax = 1420000n
assert(zmin + 1n <= zmax)
assert(7n*zmax*10n**12n <= 2n*rank)
assert.equal(zmax*16n*10n**9n,22720000000000000n)

// Required uniformity and saving in the raw sum.
assert(492800n*d*7n*4n**4n*16n <= rank)
assert(492800n*d <= 140000000n)
assert.equal(140000000n - 492800n*d,44800n)
assert.equal(11n*d - 3000n,124n)
assert(weights.includes('2*rank-3000'))
assert(frame.includes('2*frameDegree-' + 11n*d))

// Strict inequality is essential when the endpoints are chosen separately.
assert(fixed.includes('fixedLevel : ℝ := 1/2 + narrow*21/22'))
const limit = radius*21n
const unit = 22n*scale
assert(result.includes(' + '+limit+'/'+unit))
const oldGain = 10n
const factor = (limit-1n)/(22n*oldGain)
assert.equal(factor,13n)
assert.equal(limit-22n*oldGain*factor,17n)
assert(result.includes(' + '+factor+'/'+(scale/oldGain)))
console.log('Verified exact exponents. The gap above the chosen level is 17/(22 × 10^18).')
