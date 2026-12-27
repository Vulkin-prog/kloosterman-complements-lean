# Quadratic fibers and a subgroup estimate for §13

**Work in progress.** These Lean files are drafts for Lean 4.37.1. The root target is unchanged. The two numerical checks below exercise finite identities. Kernel verification is pending, and Lemma 13.1 as a whole remains open.

## A single estimate for all conductors

Use normalized Fourier coefficients. For a multiplicative function $f$ on $\mathbb Z/q\mathbb Z$ bounded by one, set $\nu=\max_\xi|\widehat f(\xi)|$. The proposed estimate is

$$
\|f\|_{U^3}^8\le \frac{\nu}{q}\sum_{a\bmod q}\gcd(a,q)\le \nu\,\tau(q).
$$

For a primitive Dirichlet character the Gauss sum gives $\nu\le q^{-1/2}$, including modulus one. The resulting exponent is $1/16$, compared with $1/336$ in the local estimate of the first edition. This argument uses neither the Weil bound at primes nor polynomial interpolation for prime powers.

To see the reduction, write the eighth power as the mean over $h,k$ of the squared modulus of the average of $f(x)f(x+h+k)\overline{f(x+h)f(x+k)}$. Fix $d=k-h$ and set $r(z)=z(z+d)$. With $z=x+h$ the two products of arguments are $r(z)-r(h)$ and $r(z)$. This identity includes nonunits.

Let $K(t)$ count the roots of $r(z)=t$, and put $A(t)=\mathbb E_z f(r(z)-t)\overline{f(r(z))}$. The normalized transform of $A$ is $\widehat f(-\xi)$ times the transform of $K\overline f$. Hence $\|A\|_2\le\nu\|K\|_2$. Since $|A|\le1$, Cauchy's inequality gives

$$
\mathbb E_h|A(r(h))|^2
=\mathbb E_t K(t)|A(t)|^2
\le \|K\|_2\|A\|_2\le\nu\,\mathbb E_t K(t)^2.
$$

The collision equation is $(z-h)(z+h+d)=0$. Averaging over $d$ leaves the number of ordered pairs with product zero divided by $q$. Each pair belongs to a rectangle of the form $b\mid x$, $q/b\mid y$ for $b\mid q$, of size $q$. The five files from [ShiftMatrix](../KloostermanComplements/ShiftMatrix.lean) to [PrimitiveCube](../KloostermanComplements/PrimitiveCube.lean) implement this argument.

## Keep the divisor density at the origin

Let $\phi:H\hookrightarrow G$ be an injection of finite abelian groups. Suppose the origin function $F_0$ is supported on $\phi(H)$, and all other vertices of a mixed cube of order $j$ are bounded by $B$. The proposed mixed estimate is

$$
|\mathcal M_G(F_\omega)|\le \frac{|H|}{|G|}
  \|F_0\circ\phi\|_{U^j(H)} B^{2^j-1}.
$$

Write the origin as $\phi(x)$ and translate each increment $h_i$ by an independent $\phi(k_i)$. At fixed $h$ the resulting average over $x,k$ is a mixed cube on $H$. Its origin function is the restriction of $F_0$, so Gowers–Cauchy–Schwarz gives the bound.

For an atom supported on multiples of $l$, change the ambient group to order $lm$ with $lm$ between the original period and twice that period. The supported cube sum is unchanged on an interval shorter than half either period. The normalized change costs at most $16$ in order three. Apply the subgroup estimate to $x\mapsto lx$ to obtain $1/l$ before taking any roots. Only one vertex has to be expanded into atoms. This avoids summing over divisors on the other seven vertices.

## One period of smoothing

For $d\mid m$, a primitive character $\chi$ modulo $d$ and a function $V$ of modulus at most one on $\mathbb Z/m\mathbb Z$, the target is

$$
\|V\chi\|_{U^3}^8 \le
\min\{\|V\|_{U^3}^8,\tau(d)/\sqrt d\}
 +8d\,\mathbb E_x |V(x+1)-V(x)|.
$$

At fixed $h,k$ average the square correlation over one period of the character. Freezing the four other factors costs at most four times the length of the period times the mean variation. Passing to squared moduli costs another factor two. See [PeriodCube](../KloostermanComplements/PeriodCube.lean) and [SingleAtom](../KloostermanComplements/SingleAtom.lean). The remaining steps include the oscillatory estimate at large Mellin frequency and integration of the mixture.

## Numerical checks and intended Lean targets

```sh
node scripts/check-quadratic-fibers.mjs
node scripts/check-subgroup.mjs
lake build KloostermanComplements.SingleAtom
```

The first script compares both expressions for the cube for all 308 characters of moduli 1 through 31, including 197 primitive characters. The second uses unrelated complex functions at the eight vertices and seven different subgroup configurations. Both scripts check identities in floating point. The build command is the intended check for the draft, independently of other sections.
