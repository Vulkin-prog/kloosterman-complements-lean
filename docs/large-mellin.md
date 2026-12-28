# Large conductors and large Mellin frequencies

In [Lemma A.1](https://doi.org/10.5281/zenodo.25686544) the saving is $Z^{-1/75264}$. For the same range, the following argument gives $Z^{-1/128}$. It also gives an estimate with exponent $1/16$ when the large part is inserted at one vertex of a mixed cube.

## Statement and scope

The declaration [`Mellin.smooth_high`](../KloostermanComplements/HighModel.lean) treats an arbitrary fixed compactly supported $C^1$ function $\Psi:\mathbb R\to\mathbb C$ vanishing outside $[1/2,5]$. Work with representatives $0\le n<p$ and $4000X\le p\le8000X$. Put $R=X^{1/600}$ and $T=X^{1/300}$. For $1\le l\le R$ let the finite list of indices $i$ carry primitive characters $\chi_{li}$ of conductors $d_{li}$ with $ld_{li}\le R$. Repetitions are permitted. Let $b_{li}$ be integrable on $[-T,T]$. For any $1\le Z\le T$ consider

$$
 G(n)=\Psi(n/X)\sum_{\substack{l\le R\\l\mid n}}\sum_i
     \int_{S_{li}} b_{li}(t)\chi_{li}(n/l)e(t\log n)\,dt .
$$

The sets $S_{li}\subset[-T,T]$ may be any measurable sets on which $\max(d_{li},|t|)\ge Z$. The cutoff makes the value at zero unambiguous. For each $\varepsilon>0$ there is a $\theta>0$ such that, for all sufficiently large $X$, the implication

$$
 \max_l\sum_i\int_{-T}^T |b_{li}(t)|\,dt\le X^\theta
 \quad\Longrightarrow\quad
 \|G\|_{U^3(\mathbb Z/p\mathbb Z)}\le X^\varepsilon Z^{-1/128}
$$

holds, together with the original bound. This includes conductor one and also works for composite $p$. As in the statement in Appendix A, the mass estimate is a hypothesis. Constructing the coefficients from the convolution is part of §9.

## Expand one vertex

Normalize the cutoff by a fixed constant so that its modulus and Lipschitz constant are at most one. Multiply the coefficients by the same constant. A sampled weight $V$ now has total variation at most $8000$, is supported on $8n<p$, and is zero for $n<p/16000$.

Use the mixed cubic moment with $G$ at the origin and a single function $F$ at the other seven vertices. Require $F$ to vanish unless $8n<p$, and let $|F|\le B$. Keep these seven factors intact and expand only the first one. Consider an atom

$$
 H(n)=V(n)e(t\log n)\mathbf1_{l\mid n}\chi(n/l).
$$

For the conductor $d$ of $\chi$ put $m=d\lfloor p/(ld)\rfloor$. Then $p/2\le lm\le p$. All contributing vertices lie in a block of length $l\lfloor p/(4l)\rfloor$. Passing from order $p$ to order $lm$ changes the normalized mixed moment by the factor $(lm/p)^4$. This is at most one. The restriction of the initial point to the subgroup of multiples of $l$ costs $1/l$. Average each direction over translates by this subgroup before applying Gowers–Cauchy–Schwarz. This gives

$$
 |I(H;F)|\le \frac{B^7}{l}\|W(x)e(t\log x)\chi(x)\|_{U^3(\mathbb Z/m\mathbb Z)},\qquad
 W(x)=V(lx)e(t\log l).
$$

See [the exact change of group](../KloostermanComplements/SubsampleIdentity.lean). Subsampling preserves the variation bound. The new weight is still supported inside $[m/A,m/2)$ with $A=16000$.

## Separate one period

Write $J$ for total variation, $K$ for a bound on $J(W)$, and $U(x)=W(x)e(t\log x)$. By [the character estimate and the period average](quadratic-fibers.md),

$$
 \|U\chi\|_{U^3}^8\le
 \min\left(\|U\|_{U^3}^8,\frac{\tau(d)}{\sqrt d}\right)+
 \frac{8d}{m}J(U),\qquad J(U)\le K+7A|t|.
$$

Here $d\mid m$. The last bound follows from $\log(1+1/x)\le1/x$ on the support. The periodic endpoint is included.

## The real phase on the lattice

The cubic moment equals the average over $h,k$ of the squared modulus of a square mean. Use signed representatives for the two increments. In a nonzero product all four arguments are in the first half, so adjacent differences retain these representatives. For nonzero $h,k,t$ the real phase of the square is

$$
 f(x)=t(\log x+\log(x+k+h)-\log(x+k)-\log(x+h)),
 \qquad f'(x)=thk\,\frac{x^{-1}+(x+k+h)^{-1}}{(x+k)(x+h)}.
$$

On an active unit interval the positive factor after $thk$ is decreasing, between $1/(4m^3)$ and $2A^3/m^3$. For the derivative comparison only, clamp every argument to $[m/A,2m]$. This extends the decreasing factor everywhere. Choose the point given by the mean value theorem on each active interval and its midpoint elsewhere. The resulting differences $u_i$ agree with $f(i+1)-f(i)$ wherever the weight is nonzero. They have constant sign, nonincreasing absolute value and

$$
 \delta=\frac{|thk|}{4m^3}\le |u_i|<\frac12
 \quad\text{if}\quad 4|t|A^3<m.
$$

This construction also covers weights with gaps. For $r(u)=(e(u)-1)^{-1}$ the chord estimate and the Lipschitz bound for $e$ give
$|r(v)-r(u)|\le7(|v|^{-1}-|u|^{-1})$ when $u,v$ have the same sign and $0<|v|\le|u|<1/2$. Multiply the weight by $r(u_i)$ and telescope. The square weight has variation at most $4K$. Including the endpoints gives a bound $(9+4K)/(m\delta)$ for the normalized square mean. Use the trivial bound one for the other factor in its squared modulus. The zero increments contribute at most $2/m$, and summing the reciprocals of the nonzero increments gives

$$
 \|U\|_{U^3}^8\le\frac{2}{m}+
 \frac{16(9+4K)(1+\log m)^2}{|t|}.
$$

See [the first difference test](../KloostermanComplements/FirstDifference.lean) and [the cubic moment](../KloostermanComplements/LogCube.lean). The oscillatory estimate is only needed when $|t|\ge Z$.

## Summation and the powers of the cutoff

Let $Q$ majorize $A,K,1+\log p$, all divisor counts up to $p$, and the absolute mass for each $l$. With $8R\le p$, $2R^2 T^2\le p$, $8RTA^3<p$, the preceding estimate for the weighted character gives a bound $3Q Z^{-1/16}$ for its norm. Integrate and sum in the single expanded vertex. The mass and the harmonic sum each cost at most $Q$. Thus

$$
 |I(G;F)|\le 3 Q^3 Z^{-1/16} B^7 .
$$

Taking $F=G$ is legitimate since $|G|\le Q^2$ by the divisor bound. Taking the eighth root yields $\|G\|_{U^3}\le 2Q^3 Z^{-1/128}$. The final passage to $X^\varepsilon$ uses the uniform divisor estimate from BilinearSampling. All these estimates precede the choice of the measurable subsets.

## Reproduction

```sh
node scripts/check-mellin.mjs
lake build KloostermanComplements.HighModel
```

The numerical checks compare the four logarithms and the signed derivative, the change in normalized moments, subsampling, and the subgroup estimate. They include composite moduli and even conductors.
