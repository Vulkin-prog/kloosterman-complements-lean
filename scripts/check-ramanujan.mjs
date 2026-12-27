// Independent finite checks for the arithmetic normalizations in Section 9.
import { strict as assert } from "node:assert"

const gcd = (a,b) => b ? gcd(b,a%b) : a
const divisors = n => Array.from({length:n}, (_,j) => j+1).filter(d => n%d === 0)
function mobius(n) {
  let res = 1
  for (let d=2; d<=n; ++d) {
    if (n%d) continue
    n /= d
    if (n%d===0) return 0
    res *= -1
  }
  return res
}
const cis = x => [Math.cos(2*Math.PI*x), Math.sin(2*Math.PI*x)]
const add = ([a,b],[c,d]) => [a+c,b+d]
const mul = ([a,b],[c,d]) => [a*c-b*d,a*d+b*c]
const scale = (u,[a,b]) => [u*a,u*b]
const sum = vs => vs.reduce(add,[0,0])

let cases = 0
for (const [d,gen] of [[1,0],[3,2],[4,3],[5,2],[7,3],[9,2],[11,2],[13,2],[25,2],[27,2]]) {
  const phi = Array.from({length:d},(_,i) => i).filter(i => gcd(i,d)===1).length
  const chi = new Map()
  for (let i=0, h=1%d; i<phi; ++i, h=h*gen%d) chi.set(h,cis(i/phi))
  assert.equal(chi.size,phi)
  const val = i => chi.get(i%d) || [0,0]
  const bar = i => [val(i)[0],-val(i)[1]]
  const gauss = (q,n) => sum(Array.from({length:q},(_,h) =>
    gcd(h,q)===1 ? mul(bar(h),cis(h*n/q)) : [0,0]))
  const tau = gauss(d,1)
  assert.ok(Math.abs(Math.hypot(...tau)**2-d)<1e-9)
  for (let r=1;r<=16;r++) for (let n=0;n<=2*d*r;n++) {
    const trace = sum(divisors(r).filter(l => n%l===0).map(l =>
      scale(l*mobius(r/l),mul(bar(r/l),val(n/l)))))
    const diff = add(gauss(d*r,n),scale(-1,mul(tau,trace)))
    assert.ok(Math.hypot(...diff)<1e-8)
    ++cases
  }
}

let pairs = 0
for (let w=1;w<=48;w++) {
  const ds = divisors(w)
  for (let u=1;u<=75;u++) for (let v=1;v<=57;v++) {
    const hit = ds.filter(d => u%d===0 && v%(w/d)===0 && gcd(u/d,w/d)===1)
    assert.deepEqual(hit, u*v%w===0 ? [gcd(u,w)] : [])
    ++pairs
  }
}
console.log("Shifted Gauss sums", cases, "Divisibility partitions", pairs)
