# Quadratic fibers and a subgroup estimate for Appendix A

The local and subgroup estimates below are proved in Lean 4.37.1. The [proof of Lemma A.1](large-mellin.md) combines them with the estimate for the real phase.

## A single estimate for all conductors

Use normalized Fourier coefficients. For a multiplicative function $f$ on $\mathbb Z/q\mathbb Z$ bounded by one, set $\nu=\max_\xi|\widehat f(\xi)|$. The estimate is

$$
\|f\|_{U^3}^8\le \frac{\nu}{q}\sum_{a\bmod q}\gcd(a,q)\le \nu\,\tau(q).
$$

For a primitive Dirichlet character the Gauss sum gives $\nu\le q^{-1/2}$, including modulus one. The resulting exponent is $1/16$, compared with $1/336$ in the local estimate of the first edition. The proof works at composite moduli directly. It avoids the Weil bound at primes and polynomial interpolation at prime powers.

To see the reduction, write the eighth power as the mean over $h,k$ of the squared modulus of the average of $f(x)f(x+h+k)\overline{f(x+h)f(x+k)}$. Fix $d=k-h$ and set $r(z)=z(z+d)$. With $z=x+h$ the two products of arguments are $r(z)-r(h)$ and $r(z)$. This identity includes nonunits.

Let $K(t)$ count the roots of $r(z)=t$, and put $A(t)=\mathbb E_z f(r(z)-t)\overline{f(r(z))}$. The normalized transform of $A$ is $\widehat f(-\xi)$ times the transform of $K\overline f$. Hence $\|A\|_2\le\nu\|K\|_2$. Since $|A|\le1$, Cauchy's inequality gives

$$
\mathbb E_h|A(r(h))|^2
=\mathbb E_t K(t)|A(t)|^2
\le \|K\|_2\|A\|_2\le\nu\,\mathbb E_t K(t)^2.
$$

The collision equation is $(z-h)(z+h+d)=0$. Averaging over $d$ leaves the number of ordered pairs with product zero divided by $q$. Each pair belongs to a rectangle of the form $b\mid x$, $q/b\mid y$ for $b\mid q$, of size $q$. The five files from [ShiftMatrix](../KloostermanComplements/ShiftMatrix.lean) to [PrimitiveCube](../KloostermanComplements/PrimitiveCube.lean) implement this argument.

## Keep the divisor density at the origin

Let $\phi:H\hookrightarrow G$ be an injection of finite abelian groups. Suppose the origin function $F_0$ is supported on $\phi(H)$, and all other vertices of a mixed cube of order $j$ are bounded by $B$. For a cube of positive order, the mixed estimate is

$$
|\mathcal M_G(F_\omega)|\le \frac{|H|}{|G|}
  \|F_0\circ\phi\|_{U^j(H)} B^{2^j-1}.
$$

Write the origin as $\phi(x)$ and translate each increment $h_i$ by an independent $\phi(k_i)$. At fixed $h$ the resulting average over $x,k$ is a mixed cube on $H$. Its origin function is the restriction of $F_0$, so Gowers–Cauchy–Schwarz gives the bound.

For an atom supported on multiples of $l$ with conductor $d$, put $m=d\lfloor p/(ld)\rfloor$. Then $p/2\le lm\le p$ in the range of [the application](large-mellin.md). The supported cube sum is unchanged on an interval shorter than half either period. In order three the normalized moment on the original group is $(lm/p)^4$ times the moment on the new group. This factor is at most one. Apply the subgroup estimate to $x\mapsto lx$ to obtain $1/l$ before taking any roots. Only one vertex has to be expanded into atoms. This avoids summing over divisors on the other seven vertices.

## One period of smoothing

For $d\mid m$, a primitive character $\chi$ modulo $d$ and a function $V$ of modulus at most one on $\mathbb Z/m\mathbb Z$, one gets

$$
\|V\chi\|_{U^3}^8 \le
\min\{\|V\|_{U^3}^8,\tau(d)/\sqrt d\}
 +8d\,\mathbb E_x |V(x+1)-V(x)|.
$$

At fixed $h,k$ average the square correlation over one period of the character. Freezing the four other factors costs at most four times the length of the period times the mean variation. Passing to squared moduli costs another factor two. See [PeriodCube](../KloostermanComplements/PeriodCube.lean) and [SingleAtom](../KloostermanComplements/SingleAtom.lean). The [real phase and integration steps](large-mellin.md) use the same normalized moments.

## Checks

```sh
node scripts/check-quadratic-fibers.mjs
node scripts/check-subgroup.mjs
lake build KloostermanComplements.SingleAtom
```

The first script compares both expressions for the cube for all 308 characters of moduli 1 through 31, including 197 primitive characters. The second uses unrelated complex functions at the eight vertices and seven different subgroup configurations. Both scripts check identities in floating point. The build command checks the Lean proofs independently of the numerical examples.
