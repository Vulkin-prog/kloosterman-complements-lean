# The level for primes in one fixed residue class

[Theorem 1.2 and the two improvements](../KloostermanComplements/PrimeConclusion.lean) · [The elementary exponent check](../scripts/check-prime-scale.mjs) · [Sources of the analytic inputs](ports.md)

## Quantifiers and main terms

Fix a **signed nonzero integer** $a$. Both estimates hold for each $A>0$ with a constant depending on $a$, $A$ and the chosen exponent $e$. For $X\ge3$ sum over all positive $q\le X^e$ coprime to $a$. For each such $q$, take the supremum for real $2\le y\le X$ of the absolute value of

$$
\pi(y;q,a)-\frac{\pi(y)}{\varphi(q)}
\quad\text{or}\quad
\psi(y;q,a)-\frac{y}{\varphi(q)}.
$$

Each sum is at most $C X/(\log X)^A$. The choice of $y$ may depend on $q$. The residue $a$ stays fixed throughout the sum.

| Lean declaration in `Complements.FixedPrime` | Exponents |
| --- | --- |
| `theorem_1_2` | $e=1/2+10^{-17}$ |
| `theorem_1_2_thirteen` | $e=1/2+13\cdot10^{-17}$ |
| `theorem_1_2_stronger` | $0\le e<1/2+(2877/22)\cdot10^{-18}$ |

The multiplier thirteen refers to the excess over one half. The last upper endpoint is strict.

## From the raw estimate to a prime product

The formal proof of this step goes through [§4](../KloostermanComplements/PowerRaw.lean). It gives an alternative to passing the particular central sums through the general three-weight theorem of §11. The latter is proved separately for the paper.

Write $k=5\cdot10^{18}$, $Y=r^k$ and $x=Y^2$. Apply the power estimate with $\delta=284/k$. The allowed half-width in powers of $r$ is $5\cdot284=1420$. The bound on the cubic norm used in the decomposition is $Y^{-140000000/k}$. This suffices since $492800\cdot284=139955200$. The result saves $11\cdot284=3124$ powers of $r$ against the 3000 requested. The residue constraint $|a|\le r$ holds eventually.

Take $b=137\cdot10^{-18}$ and $0<t\le b/100$. The central range has

$$
 x^{1/2-t/2}\le Q\le x^{1/2+b},
 \qquad x^{1-3t}/Q\le M\le x^{5t/2}Q.
$$

The exponents in base $r$ obey the following outward bounds.

| Quantity | Lower | Upper |
| --- | --- | --- |
| $Q$ | $k-7$ | $k+1370$ |
| $x^{1-3t}$ | $2k-42$ | $2k$ |
| $x^{5t/2}$ | $0$ | $35$ |
| $M$ | $k-1412$ | $k+1405$ |

In particular the symmetric half-width 1412 suffices for $M$. The relation $MN\asymp x$ allows 1414 for either product at large $r$. The enlargement of the individual prime intervals then fits in 1420. The independent small sieve parameter $z$ is chosen between $r^{1400000}$ and $r^{1420000}$, so $z^{10^{12}}\le x^{1/7}$.

[PrimeSignal](../KloostermanComplements/PrimeSignal.lean) applies the estimate to the two groups of prime factors. [SingleEngines](../Conjectures/Goldbach/Bfi1987FixedResidueAverageBeyondSqrtLogPower/SingleEngines.lean) supplies the remaining ranges. This proof uses a nonvanishing input for Dirichlet $L$-functions. The input is provided by the Lean proof `New.zeros_on_line New.grh`. The [imported sources](ports.md) and their credit lines are part of the proof dependencies.

## Fixed and variable endpoints

The passage from the dyadic estimate to the fixed upper endpoint keeps $21/22$ of the excess $b$. Thus [PrimeFixed](../KloostermanComplements/PrimeFixed.lean) gives $1/2+(2877/22)\cdot10^{-18}$. [PrimeMaximal](../KloostermanComplements/PrimeMaximal.lean) uses a logarithmic grid and partial summation to reach every smaller nonnegative exponent. In particular

$$
\left(\frac{2877}{22}-130\right)10^{-18}=\frac{17}{22}\cdot10^{-18}>0.
$$

The computation can be repeated independently of the Lean proof by running `node scripts/check-prime-scale.mjs`. It uses integer arithmetic throughout. The level for the interval comparison in Lemma B.1 is a separate estimate. Its wider range only concerns the rough boxes.
