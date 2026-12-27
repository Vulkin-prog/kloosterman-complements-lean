# The two expansions in §9

The argument gives the coefficient mass and the full pointwise assertion, including restrictions of the Mellin integrals. These parts require no Fourier estimate for the error.

## Resolving the two Ramanujan factors

Write $j=rd$ and use a primitive $\chi\bmod d$. The Gauss sum is taken with $\chi^{-1}$. Its formula reads

$$
F_{rd,\chi^{-1}}(n)
=\tau(\chi^{-1})\sum_{l\mid(r,n)}
 l\mu(r/l)\chi^{-1}(r/l)\chi(n/l).
$$

[The Lean identity](../KloostermanComplements/InducedTrace.lean) includes $n=0$, conductor one and shared prime divisors of $r$ and $d$. It uses the character lifting and Möbius inversion from *Numerators*. Orthogonality on the units and the conductor decomposition from *Variance* apply to the product with the conjugated factor at $y$. Each input can have its own index, so the two summation variables of the convolution can be retained. [The integral formula](../KloostermanComplements/MellinSlot.lean) follows by distributing finite sums.

## From the discrete grid to the continuous integral

Let $I \subset (L,2L]$, $R \ge 1$ integral, $J \ge 128T$ a positive integer and $C_0=4096\exp(2\pi)^2$. For any coefficients $c_n$,

$$
\sum_{d\le R}\ \sum_{\chi\bmod d}^{*} \int_{-T}^T
\left|\sum_{n\in I}c_n\chi(n)e(-t\log n)\right|^2\,dt
 \le \frac{C_0}{128}(JR^2+2L)\sum_{n\in I}|c_n|^2 .
$$

The [local sieve](../KloostermanComplements/FamilySieve.lean) is obtained from the hybrid grid in *Variance*, with the common factor set to one. For each translation $x$ put the phases $e(x\log n)$ into the coefficients. Apply the grid inequality at $x+j/128$ for $-J\le j\le J$. The [adjacent intervals](../KloostermanComplements/GridIntegral.lean) cover $[-T,T]$ after reflection. Only a finite sum and an integral over $0\le x\le 1/128$ have to be interchanged.

For $T\ge1$ and $L\ge R^2T$, the choice $J=\lceil128T\rceil$ gives the simpler constant $2C_0L$. For $c_n=a_n/n$ and $|a_n|\le B$ the [second moment](../KloostermanComplements/BlockEnergy.lean) is at most $4C_0 B^2$.

## An explicit uniform bound

Suppose $U,V\ge R^3 T$, $|a_u|, |b_v|\le B$, $|W_0|\le H$, $D\ge \max_{1\le w\le R}\tau(w)$ with $\tau(w)$ now denoting the divisor count. For fixed $w\mid r$ write $d_1=(u,w)$ and $d_2=w/d_1$. The conditions $d_1\mid u$, $d_2\mid v$ and $(u/d_1,d_2)=1$ are [disjoint and exhaustive](../KloostermanComplements/DivisorPartition.lean) for $w\mid uv$. Each new length is at least $R^2 T$. Bounding the product of the two rescaled transforms by the sum of their squared norms yields $8 C_0 B^2 \tau(w)/w$ after summing and integrating.

The [resulting bound](../KloostermanComplements/CoefficientMass.lean) on the coefficient mass at **each** $l$ is

$$
8 C_0 H B^2 D^3 \sum_{j=1}^R \frac1j .
$$

It holds with absolute values before collecting equal primitive characters. The last summation uses $l\sum_{r\le R,\,l\mid r}1/r\le\sum_{j\le R}1/j$. This proves [subpower growth](../KloostermanComplements/SubpowerMass.lean) at the paper's scales. The pointwise conclusion allows [independent restrictions](../KloostermanComplements/ModelMaximum.lean) on each coefficient integral.

[`Model.reduce_to_fourier`](../KloostermanComplements/ActualModel.lean) now takes the Fourier estimate for the actual smoothed convolution as its only remaining analytic input for the cubic bound. The gain is $8\cdot 10^{-12}$, which also implies the published conclusion. The [small arithmetic tests](../scripts/check-ramanujan.mjs) can be run with `node scripts/check-ramanujan.mjs`.
