# The two frequency variables in §8

**Draft for Lean 4.37.1.** Kernel verification of these files is pending. The checked root module is unchanged. The statements below describe targets for this branch.

## The fourth power

Fix the increment $h$. Let $A_{m,\xi}$ and $B_{m,\xi}$ be the two Fourier coefficients in the expansion of $L_{m,h}$ in the last proof of §8. The sum of the squares of the absolute values in either row is at most one. Dilating the three functions by $c_3-c_2$ and translating the base point lets us take $d=1$.

After expanding the fourth moment, the geometric sum has modulus at most $N/(2S)$ if the two frequencies are separated by more than $S/N$ on the circle. This part uses $\sum_\xi|A_{m,\xi} B_{m,\xi}|\le1$.

On the remaining pairs write $i=(m,\xi)$ and $j=(m',\xi')$. Use

$$
2|A_i B_i A_j B_j|\le |A_i|^2|B_j|^2+|A_j|^2|B_i|^2.
$$

Exchanging $i$ and $j$ preserves the window and both averaging measures. The two sums on the right coincide. For fixed $i$, the average over $m'$ of the sum of $|B_j|^2$ in that window is bounded by the largest window mass for this $h$. The remaining sum over $\xi$ is at most one. Thus the loss is the window mass itself. In the first edition, Cauchy's inequality at a fixed primed frequency gives its square root.

The targets [TwinFrequencies](../KloostermanComplements/TwinFrequencies.lean), [TwinSum](../KloostermanComplements/TwinSum.lean) and [TwinAverage](../KloostermanComplements/TwinAverage.lean) implement this calculation. [FourthMean](../KloostermanComplements/FourthMean.lean) transfers it back to the original fourth moment using the lengths of both dyads. Dilation invariance and all three placements of the small norm are treated separately.

## Choosing the powers

Use $S=X^{4\delta}$. The powers of $S$ below distinguish the two auxiliary scales in the argument.

| Quantity | Exponent | Reason |
|---|---:|---|
| $D$ | 512 | $D^{-1/2}$ passes through a power $1/256$ |
| $Z_7$ | 15,366 | $D^{30}S^6$ for the three independent steps |
| $Q$ | 569,054 | $DZ_7^{37}$ caps the denominators |
| $B$ | 15,368 | $D^{30}S^8$ absorbs the averaged derivative energy |
| $Z_8$ | 61,472 | $B^4$ for the parallelogram count |
| Minimum $M$ | 5,794,174 | $Q B^{340}$ |
| Minimum reciprocal $U^2$ norm | 1,487,073 | $(Q^2 B^{313})^{1/4}$ |

The long and short averages use the divisors of the integer product only for a nonzero increment. For the zero increment use the total Fourier mass of the row. When translating the correlation by $nm$, the phase across the support of the tent stays within $1/16$ of the center after multiplication by $n$. Taking the real part preserves a fixed proportion of its mass.

The intended conclusion is a saving $X^{-\delta}$ whenever $23\,176\,696\delta\le\gamma$ and $5\,948\,292\delta\le c$. In particular the proposed saving for $0<c\le\gamma/4$ is $X^{-c/5\,948\,292}$. The original hypotheses give $0<c\le\gamma/8$ and the original conclusion saves $X^{-c/16\,000\,000}$.

## Independent finite examples

```sh
node scripts/check-edges.mjs
lake build KloostermanComplements.ThreeSlopes
```

The numerical test uses 40 examples over eight prime fields, with signed shifts, nonintegral endpoints and separately chosen complex functions. It compares the original and normalized expressions, both ways to expand the fourth power bound, the Fourier expansion and the two close pair contributions. It tests the finite inequalities on small fields. Such examples do not test the asymptotic thresholds. The Lean build is the intended check for the proof.
