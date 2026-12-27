# An envelope with a cubic cost in the cutoff

In [§10 of the paper](https://doi.org/10.5281/zenodo.25686544), bounding each residue class separately gives $\mathcal M\ll X^{o(1)} Z^6$. One can keep the cancellation of each primitive character when the two divisibility conditions are combined. This gives a bound of order $X^{o(1)}Z^3$. Here is a finite version, with all constants.

## Statement

On $\mathbb Z/p\mathbb Z$, use normalized Fourier coefficients and the representatives $0,\ldots,p-1$. The modulus $p>0$ need not be prime. A short weight $w$ has modulus at most one, vanishes unless $2x<p$, and satisfies $\sum_x |w(x+1)-w(x)|\le K$. A typical atom of index $l$ is

$$
w(x)\,\mathbf 1_{l\mid x}\,\chi(x/l),\qquad \chi\text{ primitive of conductor }d,\quad
ld\le R,\quad d\le Z.
$$

More generally we use a periodic factor of period $q\le R$ divisible by $l$, with normalized Fourier coefficients bounded by $\sqrt Z/q$. For each $1\le l\le R$ take a mixture $W_l$ of such atoms, of total absolute mass at most $M$. The definition of `Mixture` tests against every linear form on the finite cyclic group, allowing arbitrary sums or integrals subject to the same bounds. Write $B=\sum_l W_l$. Set $H=R^2$, $J=2+2K$, and assume $R\ge1$, $K,M,Z\ge0$, $JH^6\le p$ and $\tau(m)\le D$ up to $H$.

There is one nonnegative function $A$ such that, simultaneously for every shift $z$,

$$
 |\widehat{B(\cdot+z)\overline B}(\xi)|\le A(\xi),\qquad
 \sum_\xi A(\xi)^2\le
 128 Z^2 M^4 D^4 J\big((1+\log H)^3+1\big).
$$

See `Peaks.covers_sum` and `Peaks.envelope_bill` in [PeriodBill.lean](../KloostermanComplements/PeriodBill.lean). The two statements keep the dependence on $K$ explicit. In the application $K=O(1+Z)$, $Z\ge1$ and both $M,D$ have subpower size.

## Pairing the periods

For the displayed atom the coefficient on $\mathbb Z/(ld)\mathbb Z$ is $1/l$ times a normalized coefficient of the primitive character on $\mathbb Z/d\mathbb Z$. The Gauss sum therefore gives the stated bound. When two periods $q,r$ meet, lift both periodic functions to $m=\operatorname{lcm}(q,r)$. Multiplying them, with a shift on the first and a conjugation on the second, gives a Fourier convolution. The two support conditions on the summation index $\eta$ are

$$
 q\eta=0,\qquad r(\eta-\xi)=0\pmod m.
$$

Subtracting any one solution leaves the kernel of multiplication by $\gcd(q,r)$. There are at most $\gcd(q,r)$ terms. Each costs at most $Z/(qr)$, so the resulting coefficient is at most $Z/m$. This step uses no coprimality assumption on $q,r$.

Both weights are supported in the first half of the cyclic group. In any nonzero product the shift in integer representatives is thus fixed. Summation by parts against the product weight gives the majorant $2 k_J(\xi/p-b/m)$ for a single frequency, where

$$
 k_J(t)=\frac{J}{J+p\|t\|_{\mathbb R/\mathbb Z}}.
$$

The linear test for each mixture costs $M$ per factor. There are at most $\tau(m)^2$ possible pairs of indices $l,l'$ dividing a given $m$. We may take

$$
 A(\xi)=2 Z M^2 D^2 \sum_{m\le H}\frac{1}{m}
                 \sum_{0\le b<m} k_J(\xi/p-b/m).
$$

## Squaring the envelope

Split at distance $1/(4H^2)$ from a rational. In the near part two peaks meet only when their centers coincide. Each peak has sum of squares at most $16J$, by comparison with a telescoping sum on the signed lattice. For periods $m,n$ there are $\gcd(m,n)$ coincident pairs and

$$
 \sum_{m,n\le H}\frac{\gcd(m,n)}{mn}
 \le \sum_{d\le H}d\left(\sum_{\substack{m\le H\\d\mid m}}\frac{1}{m}\right)^2
 \le (1+\log H)^3 .
$$

The far part of the unscaled sum is at most $4JH^3/p$ pointwise. Its sum of squares is at most $16J$ under the stated size condition. Combining the two parts by $(a+b)^2\le2a^2+2b^2$ proves the claim. The single power of $J$ in the square sum is important for the exponent of $Z$.

## Checks

```sh
node scripts/check-peaks.mjs
lake build KloostermanComplements.PeriodBill
```

The finite tests check periodic Fourier products, rational coincidences and the sum of squares. They are independent of the Lean proofs.
