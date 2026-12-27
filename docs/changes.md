# Changes and scope

## Source checks

[Seed.lean](../KloostermanComplements/Seed.lean) ports the 20 algebraic checks by Brice Pouly from Lean 4.35.0. The mathematical hypotheses and conclusions are unchanged. The original source and its license are identified in [NOTICE](../NOTICE). The build uses the module system of Lean 4.37.1.

## §2 · Prescribed residue classes

Let $v$ be primitive. A Bézout relation gives a column $u$ with determinant one against $v$. Starting with any representative $β$ in the required class, add $(D-\det(v,β))u$. This proves existence with no condition on the size of the entries. The same Bézout coefficients show that every difference between two lifts is a multiple of $dv$. The algebraic description even works for $d=0$ if congruence is read as equality. The phase assertion requires $d\ne0$.

Both positions in the paper arise from $l(w)/l(v)$ for a linear functional $l$ with integral coefficients and $l(v)\ne0$. Taking $l$ to be a coordinate or the dot product with $v$ gives the two cases. This unifies the well-definedness argument. It does not extend the claimed exponential sum estimate to arbitrary positions.

The original finite identities, determinant lifts, phase independence and the complete rectangular average in §2 are checked. The 17 numbered estimates remain open. The published article is unchanged.

## §2 · Separating the two axes

On a finite field $K$ take a primitive additive character $\psi$ and $c\ne 0$. The kernel equals $\psi(c/(xy))$ for $xy\ne0$ and zero otherwise. Take independent uniform samples, $j>0$ translating the first variable and $m>0$ translating the second. Multiply by a product of complex weights bounded by one, each missing its own sample. Several weights missing the same sample can be combined.

The absolute value of this mean raised to $2^{m+j}$ is at most $(2\cdot2^j+2^{m+2})/|K|$. For $m=j=r$ this is $6\cdot 2^r/|K|$ at power $4^r$. The proof keeps the phase through iterated Cauchy–Schwarz, using the box inequality credited in [NOTICE](../NOTICE). Each independent pair of samples becomes a base and a difference. After treating the first block a pole makes the entire slice zero. Off the poles the slice is a single reciprocal phase with coefficient $c$ times an alternating sum of inverses. The probability of a zero alternating sum and the uniformity moment for each nonzero coefficient are bounded using the results of [BilinearSampling](https://github.com/Vulkin-prog/bilinear-sampling-lean/tree/777aaf2d00b02f57bdf23c3f2cc244663a3a67af). This gives an explicit bound without evaluating the second exceptional set anew.

The estimate here concerns the finite field average. The translation to the integer sum has a boundary cost.
