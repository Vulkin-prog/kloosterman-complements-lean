# Kloosterman fractions with weights on linear forms and primes in a fixed residue class

[Zenodo v1](https://doi.org/10.5281/zenodo.25686544) · [Hexagon v1](https://hexagonmath.org/2612.09287v1) · [Published TeX sources](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/b86ba3ac0c0ad2b59309dcff569898f524e62cd8/publications/sources/complements-sources.zip)

PDF SHA-256 · `2836d674cb6aa0b7163d06e31dd1a78a2842995e682736e6acc0690441a27fa0`

[Compared statements](ComplementsChallenge.lean) · [Proofs](ComplementsSolution.lean) · [Statement map](docs/statements.md) · [Formalization metadata](formalization.yaml)

## Lean 4.37.1

All 17 numbered results are proved in Lean 4.37.1. The proof library includes the analytic inputs for §12 and Appendix B.

[Theorem 1.2](KloostermanComplements/PrimeConclusion.lean) gives both maximal estimates at level $1/2+13\cdot10^{-17}$ for a fixed nonzero signed class. More generally, [the calculation of the level](docs/prime-level.md) gives every nonnegative exponent strictly below $1/2+(2877/22)\cdot10^{-18}$. The proof uses the Dirichlet nonvanishing result supplied by the [pinned Lean sources](docs/ports.md).

[Lemma B.1](KloostermanComplements/BoxConclusion.lean) holds without the restriction $x^{0.41}$ on the side lengths and up to $Q=x^{0.500001}$ for any subfamily of the dyadic moduli. This larger level concerns the rough intervals only.

[The coefficient bound in §9](docs/hybrid-mass.md) and the uniform pointwise estimate now hold, including separate restrictions of each height integral. [The finite Fourier estimate](docs/discrete-fourier.md) holds at every real frequency. [Proposition 9.1](KloostermanComplements/ConvolutionApproximation.lean) also holds after restriction to an arbitrary interval, with no logarithmic loss at the published cubic exponent.

[Theorem 11.1](KloostermanComplements/CentralTheorem.lean) holds on three independent ranges with the same conductor threshold. For $\eta=10^{-17}$ the new bound is $\min(Y^{2-15\eta},MN\,Y^{-\eta})$ in the wider box $Y^{1-7\eta}\le M,N,Q\le Y^{1+7\eta}$.

[Corollary 11.2](KloostermanComplements/CentralCorollary.lean) holds for the same independent scales, with a bound of $MN/(\log Y)^A$ and [one explicit sufficient input precision](docs/changes.md) on any one of the three factors.

The prime estimates in Theorem 1.2 concern **one fixed nonzero residue class**. For each positive modulus $q$ coprime to that class, take the supremum of the absolute error over real endpoints $2\le y\le X$, then sum over $q$. The supremum is attained for $\pi$. For $\psi$ it can fail to be attained, as [the example with $q=1$ and $X=3$](docs/changes.md) shows. The original level is $1/2+10^{-17}$.

Theorem 1.1 and Proposition 2.1 allow arbitrary weights of modulus at most one on nonzero integral linear forms $a_i x+b_i y$. At scale $Y$ each form satisfies $\max(|a_i|,|b_i|)\le Y^{1/12}$. This restriction holds in [all six versions of the inverse and primitive-column estimates](docs/statements.md).

For $R=4^{-r}$ the power saving in Theorem 1.1 increases from $R/7$ to $R/5$, while the range of $|k|$ increases to $Y^{2-13R/64}$. This works for arbitrary convex restrictions and any choice of the inverse. The argument for Proposition 2.1 retains both residue conditions and gives a saving $4R/25$ with $|kD|\le Y^{2-41R/200}$. These are results about the sums on columns. The [power estimate](KloostermanComplements/FrameBound.lean) used for primes holds with all three scales within a factor $r^{1420}$ of $Y=r^{5\cdot 10^{18}}$.

For four rational forms in Lemma 3.1, the saving increases from $c/16$ to $7c/32$ up to an arbitrarily small loss in the exponent. The published exponent $c/16$ also holds without that loss for each fixed $c>0$.

In Proposition 4.1 the new argument keeps both original moduli at all three squares. At the same $U^3$ threshold it allows the range $Y^{1\pm125\eta/44}$ and saves $25\eta/4$ in the exponent, with $\eta=10^{-17}$. It also allows the nonzero right-hand side to grow with $Y$.

In Lemma 5.1 the common denominator still satisfies $q\le Z^{37}$. The error decreases to $Z^{47}/M^2$, and the result holds already for $M\ge Z^{49}$.

In Proposition 7.1 the factor $S^4$ decreases to $S^3$. For any integer $12\le j\le32$ one may also replace $D^{-32}$ under the square root by $D^{-j}$ and limit the denominators to $D^{1+37j}$.

In Theorem 1.3 the [argument with paired frequencies](docs/paired-frequencies.md) allows $0<c\le\gamma/4$ and saves $X^{-c/5\,948\,292}$. The first edition assumes $0<c\le\gamma/8$ and saves $X^{-c/16\,000\,000}$.

For Appendix A the [quadratic fiber argument](docs/quadratic-fibers.md) gives $\|\chi\|_{U^3}\le \tau(q)^{1/8}q^{-1/16}$ for primitive Dirichlet characters of any conductor $q$. The [full estimate in Lemma A.1](docs/large-mellin.md) holds with exponent $1/128$ in place of $1/75264$ for any measurable restriction of the parameters as in the paper.

See the [proof map](docs/proof-map.md) and the [record of changes and limitations](docs/changes.md).

## Reproduce the checks

Use Lean 4.37.1 and the Mathlib revision recorded in [lake-manifest.json](lake-manifest.json).

```sh
lake exe cache get
bash scripts/check.sh
node scripts/check-prime-scale.mjs
node scripts/check-ports.mjs
```

There are 38 targets for a single Palomar comparison. All 38 placeholders in `ComplementsChallenge.lean` correspond to these targets. This file imports only Mathlib. The solution uses the proof library and does not import the challenge. The script compares the statements and definitions in both views of the compiled modules, checks the axioms and reports transitive dependencies. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. For a separate comparison of the exported proofs use `lake comparator` on a supported Linux system.

A fresh build of the whole graph is substantial. The adapted analytic sources and the pinned dependencies emit style and deprecation warnings. The [source map](docs/ports.md) describes the adaptations.

Brice Pouly. Prepared with substantial assistance from OpenAI Codex (GPT-6). New Lean code is licensed under Apache-2.0. See [NOTICE](NOTICE) for the adapted material and dependency credits.
