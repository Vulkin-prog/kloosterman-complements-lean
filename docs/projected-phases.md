# Projecting a rational twist in §11

Let $q\sim Q$, $(a,q)=1$, $n\sim N$, and put $c=a\bmod q$. Take a real conductor cutoff $W\ge 1$. For $0\le j<q$ write $r(j)=q/(q,j)$, and define
$$
 P_j=\frac1{\varphi(q)}
 \sum_{\operatorname{cond}\chi\le W}
  \overline{\chi(c)}\chi(n)\sum_{x\bmod q}\chi(x)e_q(jx).
$$
All characters in this formula are at level $q$. Put $B_j=e_q(cj\bar n)$ if $(n,q)=1$, and $B_j=0$ otherwise. Both $B_j$ and $P_j$ vanish in the latter case. Additive inversion of the discrepancy in $m$ uses $(B_j-P_j)/q$ against $e_q(-jm)$.

## One estimate for both projections

By [the denominator slice in Numerators](https://github.com/Vulkin-prog/kloosterman-numerators-lean/blob/10eb0438cc093ea16e70c6c03ead90046f72bcfa/FreeNumerator/Leak.lean), the sum of $|P_j|^2$ on $r(j)=r$ is at most $W^3/\varphi(r)$. Indeed at most $W^2$ characters occur, and their coefficients have absolute value at most one. Since $r/\varphi(r)\le\tau(r)\le\tau(q)$, we get
$$
 \sum_{j<q} r(j)|P_j|^2\le\tau(q)^2W^3,
 \qquad
 \sum_{j<q}\frac1{r(j)}\le\tau(q).
$$
[The weighted Cauchy inequality](../KloostermanComplements/ProjectedEnergy.lean) gives an $\ell^1$ bound of $\tau(q)^2 W^2$ after rounding up the exponents. With a uniform bound $L$ on the Fourier transform on the interval, the projection then costs at most $L\tau(q)^2 W^2/q$ per $q,n$.

## The structured part

For the weight $e_d(hm)$ on an interval $J$, $d\le W$, choose the lift $j'$ with $\ell=dj'-hq$ of absolute value at most $dq/2$. When $\ell=0$, $r(j)\mid d$. The Gauss transform of every character of conductor greater than $W$ vanishes here. Thus $B_j=P_j$ [exactly](../KloostermanComplements/ProjectedModes.lean). This includes $j=0$ when it gives a zero mode.

When $\ell\ne0$, the interval coefficient $H_j=q^{-1}\sum_{m\in J}e((h/d-j/q)m)$ has size at most $d/|\ell|$. Also $(j,q)\mid\ell$, giving $q\le r(j)|\ell|$. The nonzero $\ell$ are distinct. Consequently
$$
 \sum_{\ell\ne0}\frac{|H_j|^2}{r(j)}
 \le \frac{d^2}{q}\sum_{\ell\ne0}\frac1{|\ell|}.
$$
For $X\ge dQ$ use the common window $0<|\ell|\le X$. Let $Z$ be the logarithmic allowance in `FreeNumerator.Logs X Z`. [The projection error](../KloostermanComplements/RationalExpansion.lean) is bounded by $d Z\tau(q)W^2/\sqrt q$ per $q,n$. **This is weaker than the boundary estimate in the article** for the large moduli of interest. It uses no expansion of coprimality in this step. The square-root saving in $q$ is sufficient.

For each $\ell$, polar decomposition places all $q$-dependent tests and interval coefficients in one bounded weight after taking out $d/|\ell|$. A coherent lift of $(q,n)$ with determinant $-1$ gives $w_1\equiv\bar n\bmod q$ and
$$
 e_q(aj\bar n)=e_d(ah w_1)e\!\left(\frac{a\ell}{d}\frac{w_1}{q}\right).
$$
[This identity](../KloostermanComplements/LiftedTwist.lean) has no condition on $(d,q)$. [The two-coordinate estimate](../KloostermanComplements/TwistedColumns.lean) uses the improved saving $1/100$ from Proposition 2.1 for $|\ell a|\le Y^{2-41/3200}$. See [the combined bound](../KloostermanComplements/MajorEntry.lean) for one phase and a common interval, including the cost of the projected terms.
