# Two estimates for a mixed cube in §10

These are working notes for §10 of [the paper](https://doi.org/10.5281/zenodo.25686544). The files through `WindowPowers` have been checked with Lean 4.37.1. The last statement uses hypotheses on the model, including its Fourier error, the bound for the envelope, and the large-parameter estimate.

## Keeping the powers of the unknown norm

Take $F=V-(B+G)$, where $V$ is the convolution, $B$ is the small-parameter term and $G$ is the remaining part of the model. Write $I(H)$ for the mixed cubic moment with $H$ at the origin and $F$ at each of the other seven vertices. Set $x=\|F\|_{U^3}$, $u=\|F\|_{U^2}$. With the normalized Fourier transform let

$$
A(\xi)\ \ge\ \max_z |\widehat{\Delta_z B}(\xi)|,\qquad
\mathcal M=\sum_\xi A(\xi)^2.
$$

Splitting the cube into two squares and applying Cauchy in the two common directions gives

$$
|I(B)|^2 \le x^8 \, \mathop{\mathbb E}_{h,k}
 \left|\mathop{\mathbb E}_{y} B(y)\overline{F(y+h)F(y+k)}F(y+h+k)\right|^2.
$$

Open the square and sum in the difference $z$ of the two base points. The resulting inner mean is the mixed square with functions $\Delta_z B$ and $\Delta_z F$. Fourier inversion bounds this expression in absolute value by the sum of $A(\xi)|\widehat{\Delta_z F}(\xi)|^3$. For the two factors in Cauchy's inequality one has

$$
\mathop{\mathbb E}_z\sum_\xi A(\xi)^2|\widehat{\Delta_z F}(\xi)|^2\le\mathcal M u^4,
\qquad
\mathop{\mathbb E}_z\sum_\xi|\widehat{\Delta_z F}(\xi)|^4=x^8.
$$

The first estimate is the bound for a single frequency from §8. The second follows from the derivative identity. Thus

$$
 |I(B)|^4 \le \mathcal M u^4 x^{24},
 \qquad |I(G)|\le \|G\|_{U^3} x^7.
$$

Keep both powers of $x$ when using $x^8=I(V)-I(B)-I(G)$. If $T\ge0$ satisfies $|I(V)|\le T^8$, $\mathcal M u^4\le T^8$, and $\|G\|_{U^3}\le T$, then

$$
 x^8 \le T^8 + T^2 x^6 + T x^7,\qquad x\le 2T.
$$

Indeed $x>2T$ would give $1\le 2^{-8}+2^{-2}+2^{-1}$ after division by $x^8$. This retains the full saving from the high term in the estimate of $x$.

## The convolution

Let $MN=X$. At a product $mn$ change variables from the three increments to $y=mn+h_1$, $u'=h_2-h_1$ and $v'=h_3-h_1$. The vertices of weights one, two and three give the slopes $0,-1/2,-2/3$. They are distinct in characteristic at least five. The top vertex alone retains the $U^2$ norm. Interchanging $m,n$ first lets the shorter interval occupy the first position in the estimate from [§8](paired-frequencies.md).

If the two sequences and $F$ are bounded by $L\ge1$, divide each by $L$. Restoring the original factors costs $L^9$. The change of averages costs $MN/p$. When $X/C\le p\le CX$, $X^\gamma\le\min(M,N)$ and $u\le X^{-\kappa}$, the §8 result gives

$$
 |I(V)|\le L^9 C\,K(C)\,X^{-\delta},\qquad
 23176696\,\delta\le\gamma,\quad 5948292\,\delta\le\kappa.
$$

Here $K(C)$ is the constant in the three-slope estimate.

## A choice with slack

Use $L=X^\varepsilon$, $\varepsilon=10^{-13}$ and $C=8000$. For sufficiently large $X$, $C K(C)\le X^\varepsilon$. Set

$$
 \gamma=1/5,\quad \beta=1/600,\quad \kappa=1/2500,\quad
 \delta=\kappa/5948292,\quad \zeta=\kappa/4,\quad
 \eta=\zeta/75264,\quad \alpha=82\cdot10^{-13}.
$$

With $\|\widehat F\|_\infty\le X^{\varepsilon-\beta/2}$, Parseval gives $u^4\le X^{4\varepsilon-\beta}\le X^{-4\kappa}$. Assume $\mathcal M\le X^{6\zeta+\varepsilon}$ and $\|G\|_{U^3}\le X^{\varepsilon-\eta}$ as in the two estimates needed from the model. The required inequalities for $T=X^{-\alpha}$ are

$$
 10\varepsilon+8\alpha\le\delta,\qquad
 6\zeta+\varepsilon+8\alpha\le4\kappa,\qquad
 \alpha+\varepsilon\le\eta .
$$

This yields $x\le 2X^{-\alpha}\le X^{-8\cdot10^{-12}}$ for large $X$, conditional on those estimates. The paper uses $3\cdot10^{-12}$. The change in the numerical exponent comes from §8. Retaining the powers of $x$ gives additional room for the two model estimates.

## Checks

```sh
node scripts/check-insertions.mjs
lake build KloostermanComplements.WindowPowers
```

The finite tests compare the full mixed cube with the two-face identity, the Fourier expansion, the grouping into slopes and the rescaling formula. They use primes 5, 7, 11 and 13, with both quadratic phases and complex functions of nonconstant magnitude. The powers are checked separately by integer arithmetic. The twenty-five checks of the proof dependencies use only the standard axioms of Lean.
