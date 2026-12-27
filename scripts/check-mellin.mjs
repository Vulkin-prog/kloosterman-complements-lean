// Finite checks for the real and arithmetic parts of Lemma 13.1.
// Run with node scripts/check-mellin.mjs

function checkMellin() {
  const I = n => Array.from({length: n}, (_, i) => i)
  const mod = (x, p) => ((x % p) + p) % p
  const e = t => [Math.cos(2*Math.PI*t), Math.sin(2*Math.PI*t)]
  const add = ([a,b], [c,d]) => [a+c, b+d]
  const star = ([a,b]) => [a, -b]
  const sub = ([a,b], [c,d]) => [a-c,b-d]
  const mul = ([a,b], [c,d]) => [a*c-b*d, a*d+b*c]
  const abs = z => Math.hypot(z[0], z[1])
  const scale = ([a,b], x) => [a*x, b*x]
  const sum = (A, f) => A.reduce((s, j) => add(s, f(j)), [0, 0])
  const total = (A, f) => A.reduce((s, j) => s+f(j), 0)

  const zero = [0,0]
  let checks = 0, error = 0, transfers = 0, differences = 0
  function le(a,b) {
    ++checks
    if (!Number.isFinite(a+b) || a>b+2e-10) throw Error([a,b])
  }
  function same(x,y) {
    const err = abs(sub(x,y))
    le(err,0)
    error = Math.max(error,err)
  }
  const jump = f => total(I(f.length),i => abs(sub(f[(i+1)%f.length],f[i])))
  const square = (H,F,h,k,x) => {
    const p = H.length
    const f = x => F[mod(x,p)]
    return mul(mul(H[x],f(x+h+k)),star(mul(f(x+h),f(x+k))))
  }
  function mixed(H,F) {
    const p = H.length
    const J = I(p).filter(x=>abs(H[x])+abs(F[x]) > 0)
    const max = Math.max(0,...J)
    if (max*2 >= p) throw Error('support')
    const R = I(2*max+1).map(i=>i-max)
    const side = (G,h,k) => sum(J,x => square(G,F,h,k,x))
    return scale(sum(R,h => sum(R,k => mul(side(H,h,k), star(side(F,h,k))))),p**-4)
  }
  const U = f => Math.pow(abs(mixed(f,f)),1/8)
  const chi = {
    1:[1], 3:[0,1,-1], 4:[0,1,0,-1],
    5:[0,1,-1,-1,1], 8:[0,1,0,-1,0,-1,0,1]
  }
  for(const p of [97,128,175]) for(const l of [1,2,3,4,5]) for(const d of [1,3,4,5,8]) {
    if (8*l*d>p) continue
    const t = l-2.345, m = d*Math.floor(p/(l*d))
    const smooth = n => n>0 && n*8<p ? scale(e(n**2/p),0.15+0.78*Math.sin(8*Math.PI*n/p)) : zero
    const other = n => n*8<p ? scale(e((n+1)**3/37),0.62+0.32*Math.cos(n)) : zero
    const value = n => n%l || !n ? zero : scale(mul(smooth(n),e(t*Math.log(n))),chi[d][(n/l)%d])
    const H = I(p).map(value), F = I(p).map(other)
    const subWeight = I(m).map(x => mul(smooth(l*x),e(t*Math.log(l))))
    const compressed = I(m).map(x => !x ? zero :
      scale(mul(subWeight[x],e(t*Math.log(x))),chi[d][x%d]))
    for(const x of I(m)) same(value(l*x),compressed[x])
    le(jump(subWeight),jump(I(p).map(smooth)))
    const raw = mixed(H,F), reduced = mixed(I(l*m).map(value),I(l*m).map(other))
    same(raw,scale(reduced,(l*m/p)**4))
    le(abs(raw),((l*m/p)**4)*U(compressed)/l)
    ++transfers
  }

  for(const h of [-17,-3,1,6,16]) for(const k of [-12,-2,1,9,23])
    for(const t of [-5.91,-0.71,0.5,3.8]) {
      const corners = x => [x,x+h+k,x+k,x+h]
      const D = x => t*(Math.log(x)+Math.log(x+h+k)-Math.log(x+k)-Math.log(x+h))
      const derivative = x => t*(1/x+1/(x+h+k)-1/(x+h)-1/(x+k))
      const shape = x => (1/x+1/(x+h+k))/(x+h)/(x+k)
      const side = x => corners(x).map(a => e(t*Math.log(a))).map((z,i)=>i<2?z:star(z)).reduce(mul)
      let delta = Infinity
      for(let x=45;x<=180;++x) {
        const d = D(x+1)-D(x)
        same(e(D(x)),side(x))
        le(Math.abs(derivative(x)-t*h*k*shape(x)),0)
        le(shape(x+1),d/(t*h*k))
        le(d/(t*h*k),shape(x))
        le(Math.abs(d),delta===Infinity ? 1 : delta)
        delta=Math.abs(d)
        ++differences
      }
    }
  return {checks,transfers,differences,error}
}
console.log(checkMellin())
