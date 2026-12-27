# The Fourier error from integer displacements

The [finite estimate](../KloostermanComplements/QuantitativeFourier.lean) is uniform in the real frequency. Let $X=UV\ge4$, $1\le R\le\min(U,V)$ with $R$ integral, $R^2\le T<X$, $4R^3\le X$, $T^2R^5\le X$ and $p\ge4000X$ integral. The parameter $p$ need not be prime. Suppose $|\alpha|,|\beta|\le A$. Take $W_0$ Schwartz supported on $[-1,1]$ with $W_0(0)=1$. Take $\Psi$ supported on $[1/2,5]$, equal to one on $[1,4]$, with supremum and Lipschitz bounds $B\ge1$. Let $C\ge1$ control the Fourier transform $g=\widehat{W_0}$ and its first derivative, both bounded by $C(1+6|t|)^{-4}$. Such a $C$ [always exists](../KloostermanComplements/KernelDecay.lean).

Writing $C_0$ for the convolution to distinguish it from a constant, `Data.fourier` gives
$$
\left|\widehat C_0(\xi)-\widehat G(\xi)\right|
 \le \big(16e^{2\pi}(1+120BC)+568BC\big)
       \frac{XA^2}{\sqrt R}\big(1+2(1+\log p)\big).
$$
The estimates below use $C$ in the convention of `Decay`, so $|g(t)|,|g'(t)|\le C/(1+r)^4$ whenever $0\le r\le6|t|$.

## Exact decomposition

[Expand the Ramanujan sums](../KloostermanComplements/ResponseRange.lean) as a sum over reduced points $a/d$, $0\le a<d\le R$, including $0/1$. For a product $y=uv$ put $h=y-n$ and $\theta=\xi-a/d$. The [contribution of this fraction](../KloostermanComplements/ModelTransform.lean) is the transform of $C_0$ weighted by
$$
 H_y(\theta)=\sum_{h\in\mathbb Z}
 \Psi((y-h)/X)\frac T y
 g\!\left(T(\log y-\log(y-h))\right)e(h\theta).
$$
The summand vanishes unless $X/2\le y-h\le5X$. This also explains the sign of the kernel with the negative sign convention in the Fourier transform.

## Three estimates for the same sum

* Compare the summand at $\theta=0$ to $(T/y)g(Th/y)$. This is the only expression requiring [Poisson summation](../KloostermanComplements/LinearKernel.lean). Its sum is exactly one because $y/T>1$. Let $r=(T/X)|h|$. The [linearization error](../KloostermanComplements/Linearization.lean) is at most $(5BC/T)(T/X)/(1+r)^2$. The [mesh majorant](../KloostermanComplements/SummableMesh.lean) has sum at most four by telescoping. Including the phase costs at most $32X|\theta|BC/T$. Hence $|H_y(\theta)-1|\le52BC/R$ if $\|\theta\|_{\mathbb T}\le R/X$.
* For every frequency, move $y$ and $n$ by one simultaneously. The phase stays fixed. The [difference estimate](../KloostermanComplements/ResponseVariation.lean) bounds $|H_{y+1}(\theta)-H_y(\theta)|$ by $24BC/X$, and bounds the terminal value by $24BC$. This is enough for partial summation using the moving prefixes on the minor arcs.
* Moving $h$ alone gives a [transverse difference](../KloostermanComplements/DistantResponse.lean) bounded after summation by $90BCT^2/X$. This bounds $|e(\theta)-1|\,|H_y(\theta)|$. If $\|\theta\|_{\mathbb T}>1/(4R^2)$ we obtain $|H_y(\theta)|\le90BCT^2R^2/X$.

## Collecting the errors

At most one fraction is within $1/(4R^2)$ of $\xi$ on the circle. If a fraction is within $R/X$, the first estimate applies to it. Otherwise [the minor arc bound](changes.md) applies, including the second estimate if a central fraction occurs. There are at most $R^2$ remaining fractions. The third estimate and the mass bound $4XA^2$ give at most $360BCA^2 T^2R^4\le360BCA^2 X/R$ for all of them. [The bookkeeping](../KloostermanComplements/ResponseSums.lean) is valid for any finite series on the source band with a uniform prefix estimate on minor arcs.

This replaces the arbitrary-order integration by parts and the derivative of the continuous oscillatory integral in the published proof of the Fourier assertion in Proposition 9.1. No assertion about that derivative is needed for this proof.
