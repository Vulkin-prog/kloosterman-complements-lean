# Changes and scope

## Source checks

[Seed.lean](../KloostermanComplements/Seed.lean) ports the 20 algebraic checks by Brice Pouly from Lean 4.35.0. The mathematical hypotheses and conclusions are unchanged. The original source and its license are identified in [NOTICE](../NOTICE). The build uses the module system of Lean 4.37.1.

## §2 · Prescribed residue classes

Let $v$ be primitive. A Bézout relation gives a column $u$ with determinant one against $v$. Starting with any representative $β$ in the required class, add $(D-\det(v,β))u$. This proves existence with no condition on the size of the entries. The same Bézout coefficients show that every difference between two lifts is a multiple of $dv$. The algebraic description even works for $d=0$ if congruence is read as equality. The phase assertion requires $d\ne0$.

Both positions in the paper arise from $l(w)/l(v)$ for a linear functional $l$ with integral coefficients and $l(v)\ne0$. Taking $l$ to be a coordinate or the dot product with $v$ gives the two cases. This unifies the well-definedness argument. It does not extend the claimed exponential sum estimate to arbitrary positions.

All 17 numbered results are proved in Lean 4.37.1. The proof library includes the analytic inputs for §12 and Appendix B. The published article is unchanged.

## §2 · Separating the two axes

On a finite field $K$ take a primitive additive character $\psi$ and $c\ne 0$. The kernel equals $\psi(c/(xy))$ for $xy\ne0$ and zero otherwise. Take independent uniform samples, $j>0$ translating the first variable and $m>0$ translating the second. Multiply by a product of complex weights bounded by one, each missing its own sample. Several weights missing the same sample can be combined.

The absolute value of this mean raised to $2^{m+j}$ is at most $(2\cdot2^j+2^{m+2})/|K|$. For $m=j=r$ this is $6\cdot 2^r/|K|$ at power $4^r$. The proof keeps the phase through iterated Cauchy–Schwarz, using the box inequality credited in [NOTICE](../NOTICE). Each independent pair of samples becomes a base and a difference. After treating the first block a pole makes the entire slice zero. Off the poles the slice is a single reciprocal phase with coefficient $c$ times an alternating sum of inverses. The probability of a zero alternating sum and the uniformity moment for each nonzero coefficient are bounded using the results of [BilinearSampling](https://github.com/Vulkin-prog/bilinear-sampling-lean/tree/777aaf2d00b02f57bdf23c3f2cc244663a3a67af). This gives an explicit bound without evaluating the second exceptional set anew.

The estimate here concerns the finite field average. The translation to the integer sum has a boundary cost.

## §2 · Returning to an integer region

The finite result applies to any set of integer points inside $[-L,L]^2$ containing all integer points of every segment joining two of its elements. This includes the intersection of the box with an arbitrary convex region. Each horizontal or vertical section has at most one outgoing endpoint under a unit step. A shift with coordinates at most $D$ in absolute value costs at most $12LD$ for $L\ge1$. There is no perimeter regularity assumption.

For two independent residue rows $u,v$ and two families of $r$ linear weights with integer coefficients of absolute value at most $R$, assume that the rows in each family reduce to nonzero multiples of one of the two directions. An integer step perpendicular to its row and divisible by $d$ can induce any prescribed displacement in the other coordinate over the field. Its size in each coordinate is at most $pdR$. The proof chooses the residue of the required scalar directly, so the complete averages use the desired uniform coordinates from the start. All weight functions and the extra factor modulo $d$ have modulus at most one, and $p$ does not divide $d$.

The off-diagonal sum is bounded by $9L^2(6\cdot 2^r/p)^{1/4^r}+24rLpdR$. This is a finite inequality. In the application the rows and directions still have to be produced by the two integer bases.

## §2 · Short columns and parallel pairs

One can dispense with choosing a shortest vector. For a fixed line the determinant map on pairs in $[0,\lfloor\sqrt p\rfloor]^2$ has a collision. The resulting difference is nonzero modulo $p$ and remains in the same line after division by the gcd. This gives a primitive column $b$ with $m=|b|_\infty\le\sqrt p$. After completion to determinant $p$, reduce the other column along the coordinate where the maximum is attained. The determinant controls its remaining entry, giving $m|c|_\infty\le2p$. If the selected column is too short, that column alone determines the line to discard.

For two such bases whose rows span the same line modulo $p$, write each row of the second in the first row basis. The two determinants in each coordinate formula are divisible by $p$. When all entries are bounded by $2J\sqrt p$ each integer coefficient is bounded by $8J^2$. The four coefficients determine the entire basis, giving at most $331776 J^8$ possibilities per fixed basis for $J\ge1$. This bound also holds when one of the original rows reduces to zero.

## §2 · A finite partition

For $W\ge1$ and $Z=W^n$, use the first $0\le i\le n$ such that $\sqrt p\le W^i |b|_\infty$. At $J=W^i$ each group contains at most $9W^2p/J^2$ bases. The argument allows a fixed number of ranges independent of $Y$. In all, at most $r+9p/Z^2$ lines are charged before the partition, provided each original row is nonzero modulo $p$.

## §2 · Periods of the integer correction

The lifted column $w$ already exists, so we can recover $z$ from $p w(Bh)=Bw(h)+z Bh$ by primitivity. Congruence of $h$ modulo $d$ determines $z$ modulo $d$ on the retained inputs. The proof cancels $Bh$ with Bézout coefficients. It then identifies $z$ modulo $p$ by projecting onto a nonzero row. For extra inputs of the completed square, an explicit field vector of determinant $D$ suffices whenever $h$ is nonzero modulo $p$. At either pole the product is exactly zero.

More generally, observe the progression with any nonzero integral row $o=o(v)$ satisfying $|v|_\infty\ge T>0$ and $|o\cdot v|\ge T|o|_\infty$. Both coordinates under the appropriate separation condition and the projection $o=v$ are covered. The position error for a basis of size $2J\sqrt p$ is at most $32J^2|D|/T^2$, hence the phase error is at most $64\pi |kD|J^2/T^2$. The dependence on $J$ is retained here.

## §2 · Sum the phase errors inside each group

A line contains at most $36S^2/p$ points of the original box of radius $S\ge p$. Multiplying this by $9W^2p/J^2$ lines and the error $64\pi |kD|J^2/T^2$ per point cancels both $p$ and $J^2$. The loss in each group is at most $20736\pi |kD|W^2 S^2/T^2$. Keeping this estimate avoids charging the largest value of $J$ at every input.

The parallel and nonparallel contributions per group are at most $248832 W J^5 S^2/\sqrt p$ and $432 W^2 S^2 V$, respectively. For coefficient bound $U$ one may take any nonnegative $V$ satisfying
$$
  V^2 \ge 9(6\cdot 2^r/p)^{1/4^r}+24rdUp^2/S .
$$
The second summand retains the full translation cost. These estimates are combined in `Data.envelope` with the excluded lines.

## §2 and Theorem 1.1 · Choice of powers

Put $R=4^{-r}$. Write $d\le Y^b$, $H=Y^h$, $|kD|\le Y^{2-\kappa}$ and seek a bound by a constant times $Y^{2-\sigma}$. The theorem `power_range` permits $0\le b,h\le1/12$ and any $\sigma>0$ satisfying
$$
  \kappa>\sigma+4h,\qquad
  2(2+R)(2h+\sigma)< R(11/12+h-b).
$$
Choose $a=(11/12+h-b)/(2+R)$. Repeated use of Bertrand's postulate yields a prime $Y^a<p\le64Y^a$ avoiding $kD$ for large $Y$. Indeed $|kD|<(Y^a)^6$, and each obstructed step divides the remaining integer by the obstructing prime. The proof covers $1\le Y<4096$ by the size of the box.

Take $W=Y^w$ with $w=(h+\sigma/2)/n$ for a sufficiently large fixed integer $n$. The loss from the discarded short columns is absorbed at equality. The nonparallel pairs require $2w+2h+\sigma\le aR/2$, and the translation cost requires $b+1/12+2a+aR\le1+h$. The first inequality implies the parallel estimate since $R\le1/4$. The summed phase error requires $2w+4h+\sigma\le\kappa$. No logarithm or limiting constant depends on $Y$.

In Proposition 2.1 take $b=1/12$ and $h=\sigma/16$. This gives
$$
  \sigma<\frac{40}{216\cdot4^r+105},\qquad \kappa>5\sigma/4 .
$$
For instance, take $\sigma=4R/25$ and $\kappa=41R/200$. The lifted position may be chosen locally, including prescriptions specified only on the support. The compatible extensions off the support use a single choice per residue class.

Theorem 1.1 takes $h=b=0$, $D=-1$, and the first coordinate in the box of radius $2Y$. Then
$$
  \sigma<\frac{11}{24(2\cdot4^r+1)},\qquad \kappa>\sigma .
$$
The choice $\sigma=R/5$, $\kappa=13R/64$ improves both exponents of the published theorem ($R/7$, $5R/14$). The original exponents are also checked directly. Neither limiting endpoint is asserted.

## §3 · A single Fourier expansion for the whole box

For a field of $p$ elements a complete four-form correlation with a linear character has modulus bounded by $p^2\|f_1\|_{U^3}$. The first form must be independent of each of the others. Any two independent rows among the last three absorb the character. The proof of the untwisted estimate applies to any number of rows.

For a real linear wave on an integer interval $[-S,S]$, $S\ge1$, the normalized Fourier coefficients modulo $p$ have total absolute value at most
$$
  3S/p+4(1+2(1+\log p)).
$$
The nearest frequency costs the length divided by $p$. At every other frequency the chord estimate and the geometric sum suffice, with no bound on the number of periods in the interval. This avoids partitioning the two-dimensional box into injective rectangles. A linear congruence costs one, while an additional integer cut on a row of absolute value at most $M$ costs at most $1+2(1+\log(2M+1))$.

### §3. Heights after factoring out the content

For a row with coefficients $m_i/q_i$ of heights at most $H_1$, take $(m_1q_2,m_2q_1)$ and denominator $q_1q_2$. Multiplying the input by its content $h$ multiplies the two numerators by $h$ and leaves the denominator alone. Hence the new bounds are $hH_1^2$ and $H_1^2$. Independence follows over the field already when $2h^2H_1^4<P_0$. The exact strict interval and the zero value on nonintegers are included in the conversion.

### §3. Cost of a periodic coefficient

For a fixed residue of the second column, the coefficient on the first column can be any function on $(\mathbb Z/d\mathbb Z)^2$ of modulus at most one. The normalized Fourier coefficients have total absolute value at most $d$ by Parseval. All phases they introduce are covered by the same uniform test. Thus its cost is at most $d$, even for composite moduli, compared to $d^2$ for the direct sum over residue pairs of the first column.

### §3. The finite constant term

In a square of radius $S\ge1$ with $n$ cuts, suppose the region excludes zero. With $L(m)=3+2\log m$, $R$ a common upper bound for the sizes of the cleared rows and denominators, and $M$ an integer bounding $4RS$ and the sizes of the linear observations on their respective domains, the bound is
$$
 A d L(2M+1)^{n+8} (3S+4P_0 L(P_0))^2 \|f_1\|_{U^3}+18S^2/A .
$$
Here $A$ can be any positive real number. Use the harmonic estimate up to $A$ in the Möbius expansion and count multiples directly above $A$. The latter term therefore has no cost from the periodic coefficient. For a fixed residue of the first column the factor $d$ can also be dropped from the first term by using the two congruences directly.

### §3. Alternative to majorants and minorants

Sample the squared geometric sum at $t/T$ for $0\le t<T$, with normalization $T^{-2}$. Its total mass on this grid is exactly one for every translate. Outside circular distance $\delta$ from a sample point its value is at most $1/(T^2\delta^2)$. For a single grid point the constant Fourier coefficient is $1/T$ and the remaining coefficients have total absolute value at most one. A uniform estimate $B$ for the nonzero frequencies $|k|<T$ thus gives discrepancy at most $B$, including complex weights. These are finite identities and inequalities.

### §3. Sampling the second column

Fix a compatible class and one lift $w_0$. Write $x=(v\cdot w_0)/(d|v|^2)$ and take nodes $n+t/T$ with $n$ integral. The complement for this node is $w_0+d(n-\operatorname{round}(x-t/T))v$. For each $t$ this lists every contributing complement once if $|n|\le K$, $|v|_\infty\ge L$, $|w|_\infty\le R$ on the support and $K\ge 2+2R/(dL)$. Averaging over $t$ with the positive kernel preserves the sum exactly. Only the subsequent replacement in the inequalities introduces an error.

### §3. Joint boundary count without a divisor estimate

A face with second normal $b=0$ cannot move. Otherwise, among first columns in the square of radius $S$, the condition $|b\cdot v|\le P$ allows at most $9SP$ columns by retaining one coordinate and the integral value $b\cdot v$. For each other column two grid labels meeting the same strip of half-width $W$ differ by at most $2TW/(dP)$. Thus for $L\ge 2TW/(dP)$, with $S,P,K,L\ge1$, the total number of column and grid pairs in the strip is at most $27SPKT+27S^2L$. This counts projected pairs directly. It avoids a separate arithmetic estimate for matrices meeting a fixed hyperplane.

### §3. Summing the main term over second residues

Take the constant mode before applying the triangle inequality over the second residue. Its region is the same for every such residue. At a primitive first column at most $d$ second residues are compatible, because the exact lifts differ by an integral multiple of the first column. Normalize their sum by $d$ and extend the new function by zero to residues which have no primitive lift. Its modulus is at most one. This costs $d$ in front of the constant-mode estimate, while the error terms can be added over all $d^2$ residues.

### §3. Shape of the support

The finite reduction uses sup norms. The assumptions $|v|_\infty\ge Y/(2H_1)$, $|v|_\infty,|w|_\infty\le H_1Y$ are sufficient on the nonzero terms of determinant $D$. This includes the stated Euclidean restrictions. The partition uses four successive cuts on signed coordinates, assigning ties to the first successful cut. A content $h$ changes the two bounds for the first column by the exact factor $1/h$.

### §3. Saving in Lemma 3.1

Write $U=Y^{c/32}$ and $H=H_1$. The hypothesis gives $H\le U^2$, $U^{512}\le Y^{\rho_4}$ and $U^{1024}\le Y$. For each positive content $h$ use
$$
S=HY/h,\quad L=Y/(2Hh),\quad K=8hH^2/d,\quad T=\lceil U^{192}\rceil,\quad
\delta=U^{-64},\quad A=U^{15}/h.
$$
The strip has half-width $8H^3Y/U^{64}$ and the cutoff for the value of its second normal is $Y/U^{32}$. Use $16TH^3/(dU^{32})$ as the label bound for the other columns. The finite estimate is in `Input.finite` with loss $V^{J+15}$, where $V\ge1$ dominates the divisor count of $|D|$ and the two logarithmic completion factors. For example, after the sum over compatible residues, the two terms in the constant mode cost at most an absolute multiple of
$$
 V^{J+14}Y^2 \left(H^4d\,U^{-17}+H^4U^{-15}\right).
$$
Both terms save $U^7$ and the other terms are smaller. Thus the bound holds with exponent $2-7c/32+\varepsilon$ for every $\varepsilon>0$, at the original heights and for the full stated interval of $c$. Taking $\varepsilon=5c/32$ removes the loss at the original exponent $2-c/16$ for fixed $c$. This improvement concerns the column lemma. It does not by itself change the asserted distribution level for primes.

### §4. Direct tests with unreduced moduli

Use the original positive moduli $q,Q$ and denote the second argument by $t$. Redefine $r$ by $rn=qp-Q\ell$. For $mn\equiv a\bmod q$ put $b=pm-r((mn-a)/q)$. Then $qb=Q\ell m+ar$. If $tn\equiv a\bmod Q$ with $(a,Q)=1$, the integer $Q$ divides $q(pt-b)$ and therefore $rn(pt-b)$. Since $(n,Q)=1$, the quotient $k=r(pt-b)/Q$ is integral. Conversely, when the two displayed relations for $b$ and $k$ hold, the identities
$$
r(mn-a)=q(pm-b),\qquad r^2(tn-a)=Q(qk+r\ell(m-t))
$$
give exact tests modulo $r$ and $r^2$ for the original congruences, for every $r\ne0$. They apply regardless of the common factors of $q$ and $Q$.

Take $\Delta=mb'-m'b$ with the common prime $\ell$. At $\Delta\ne0$ the two relations for $b,b'$ are equivalent to
$$
\Delta q=a(r'm-rm'),\qquad \Delta\ell Q=a(r'b-rb').
$$
The second arguments become rational linear forms on $(b,b')$. Their numerator determinant is nonzero exactly when $rp't'\ne r'pt$. Thus the calculation needs neither Bézout coordinates for the reduced moduli nor division of the column determinant by $a$. The price is a larger parameter $k$.

Use the entire pool $L<p\le64L$ for every $n$. The factor multiplying the original sum is then exactly its cardinality. The first square pairs samples with the same $n$ and the same residue of $qp$ modulo $n$. With $x=Y^{\eta/2}$ and $L=x^{1024}$, the bounds on the resulting integer parameters include $|r|\le x^{11}L$ and $|k|\le x^{22}L^2$. No pair has yet been discarded in the inequality for the original sum.

Take $H=x^{90}$. In the first square remove pairs with equal products, equal auxiliary primes, $p\mid Q$, $\ell\mid q$, $|r|<L/H$ or $\gcd(m,r)>H$. The total number removed is at most $Y^2 L^2/x^{38}$. For the last two conditions first fix $q,m,n,\ell$. A short $r$ or a large common divisor leaves at most $x^{15} L/H$ choices. Given $r$, the prime $p$ is determined modulo $\ell$, so $Q$ is then recovered once $p$ is chosen. The second Cauchy inequality keeps $q,Q,\ell$ fixed. These estimates do not require a separate cutoff on $\gcd(q,Q)$.

In the second square the true determinant satisfies $|\Delta|\le x^{23}L$. At fixed first link and fixed $\Delta$, two values of $r'$ differ by a multiple of $r/\gcd(r,m)$. Distinct values therefore have spacing at least $L/H^2$. The deleted part with $|\Delta|\le L/H^4$ contains at most $Y^2 L^3/x^{107}$ ordered pairs of links. For the parallel case $rp't'=r'pt$, the prime $p'$ divides $pt$, since $p'\nmid r'$. The union of the two discarded sets has cardinality at most $Y^2 L^3/x^{106}$.

For the third square, a fixed $(m,m')$ of content $h$ allows $O(x^{23}L/h)$ nonzero determinants and $O(Lh)$ choices of $(b,b')$ per determinant. The content cancels and the number of matrices is at most $Y^2 x^{36}L^2$. If two representations share a direction, a prime of the second representation divides the nonzero product of $bb'$ and the two evaluations of the first numerator rows. Fixing this prime also limits its corresponding $r$ by $r\mid pm-b\ne0$. At fixed $r$, the two recovery equations imply
$$
\Delta\mid a^2\gcd(m,r)(r'_1-r'_2).
$$
This gives spacing at least $L/(H^5x^2)$ in $r'$. The total number of terms with coincident directions across the two representations is at most $Y^2L^3 x^{737}$. The three squares now give $S\le Y^2/x^{11}$ **provided** the sum on four distinct directions satisfies the same upper bound in modulus as this last counting bound.

Use the eight linear coordinates $m,m',q,Q,n,n',t,t'$ for each representation. Allow the denominator to have either sign and multiply the two interval tests by its square. A period for one representation is the absolute value of
$$
(\Delta\ell pp'rr')\,(a\ell pp'r^2(r')^2).
$$
The first factor clears every denominator. The second preserves the integrality tests modulo $r,r^2,r',(r')^2$, the common divisor tests and the exclusions involving the primes. For a pair of representations use the product of their periods. On the determinant surface the resulting residue condition together with the interval cuts is equivalent in both directions to membership in the original set of terms with this label.

### §4. Final bounds and broader range

Write $K=x^{1100}$. The product period is at most $K^{28}$. There are at most 32 faces, including those for the two copies of each repeated argument, and at most $K^{20}$ labels. Put the positive weight from the first representation first, so that the required norm is exactly that of the given function. Interchanging the columns in the column lemma changes the prescribed determinant from $\Delta$ to $-\Delta$. The four-distinct-direction sum is bounded by $Y^2$, which completes the three-square argument above.

More generally, let $x=Y^\delta$ with $0<492800\delta\le\rho_4/16$. Use $U=x^{15400}$ and height $K^{28}=U^2$. The column estimate costs at most $x^2Y^2/U^7$ per label for sufficiently large $Y$. The elementary losses are then uniform for all integers $0<|a|\le x$. The result is
$$
Y^{1-5\delta}\le M,N,Q\le Y^{1+5\delta},\qquad
\|F\|_{U^3}\le Y^{-492800\delta}
\quad\Longrightarrow\quad
S\le Y^{2-11\delta}.
$$
The field function may be any 1-bounded extension agreeing with $F$ on the dyad and obeying the norm bound. The prime field range is unchanged. For the published threshold $c=280000\eta$ take $\delta=25\eta/44$. This increases the admissible half-width from $5\eta/2$ to $125\eta/44$ and the saving from $2\eta$ to $25\eta/4$. The proof uses the column estimate of §3 with its uniform constants. No improvement to the level of distribution is asserted here.

### §5. Linear recurrence

Let $D$ be the reciprocal density. For at least $M/D$ hits of $\|un+v\|_{\mathbb T}\le w$ on $|n|\le2M$ assume $M\ge12D$ and $4096Dw\le1$. Dirichlet approximation gives a reduced fraction $p/q$ with $q\le16M$ and $|qu-p|\le1/(16M)$. The integer $pn-q\,{\rm round}(un+v)$ ranges over an interval of length at most $1/4+2qw$. Hits at the same value are spaced by multiples of $q$. Counting these levels gives $q\le1024D$, so the interval contains just one occupied integer. The hits span at least $Mq/(12D)$, giving
$$
\|qu\|_{\mathbb T}\le 24Dw/M.
$$
This saves a factor of $D$ in the error. Integer translation gives the same estimate on an interval of length $4M$ with integral centre.

### §5. Quadratic recurrence

For $D\ge1$ assume $M\ge10^7D^4$, $0\le w\le10^{-18}D^{-7}$ and at least $M/D$ hits in the dyadic interval. The simultaneous bound is
$$
1\le q\le10^{16}D^7,\quad
\|q\lambda\|_{\mathbb T}\le 10^{16}D^7 w/M^2,\quad
\|q\mu\|_{\mathbb T}\le 10^{16}D^7 w/M.
$$
The denominator exponent is unchanged. The two error exponents fall from 13 and 14 to 7, and the hypotheses on the length and width weaken. After selecting common differences of density at least $1/(4D^2)$ and one common multiplier, the leading coefficient costs $D^6$. A final application of the linear bound costs just one more factor of $D$.

### §5. Lemma 5.1

For a fixed constant $C\ge1$ put $B=CZ$. Assume both errors are at most $B/M$ and the number of pairs is at least $M^2/B$. Use both selections on rows of degree at least $M/(4B)$. Counting very close pairs against the **actual degree** gives a lower gap $L/(400B)$ at scale $L$. Use $L=400B$ first and $L=M/B^8$ second. At least $M/(10^7B^5)$ rows remain. The improved affine recurrence prevents wrapping at the second scale. It gives an affine approximation to $r f(y)$ with error at most $320000 B^{11}/M^2$. The quadratic window has width $10^6B^{11}/M$. For $B\ge10^{100}$ and $M\ge B^{48}$ the resulting denominator and error are at most $10^{68}B^{36}$ and $10^{73}B^{46}/M^2$.

For all sufficiently large $Z$ depending on $C$, one may thus replace $M\ge Z^{100}$ with $M\ge Z^{49}$ and $Z^{87}/M^2$ with $Z^{47}/M^2$ simultaneously. The same denominator works throughout the selected subset. Frequencies are arbitrary real lifts and \`Near\` expresses distance from an integer, so these assertions descend to the circle.

### §5. Corollary 5.2

Independent choices may be removed one row at a time. For a nonnegative test the row average is bounded by the value at some admissible frequency, even if the total mass is less than one or vanishes. After the first choice, commute the finite row sum with the second discrete integral and make the second choice. This avoids forming a product probability space. The proof uses summable nonnegative weights on arbitrary index sets, allows repeated frequencies and works for three different families of laws. For every fixed $\varepsilon>0$ the excluded mass is at most $\varepsilon M^3/Z$ for sufficiently large $Z$, already at $M\ge Z^{49}$, with the smaller exclusion radius $Z^{47}/M^2$. The denominator threshold is unchanged.

### §5. Corollary 5.3

The hypothesis $N\ge M\ge Z^{170}$ can be relaxed to $N\ge M\ge Z^{85}$. The final error can be taken to be $Z^{41}/(MN)$ in place of $Z^{43}/(MN)$, with the same $Q\le Z^{37}$. These changes hold simultaneously. For a count of at least $M^3/(CZ)$, put $B=100C$ with $C\ge1$. The excluded triples cost at most $32M^3/(BZ)$, including both gaps below $M/(BZ)$. For the tails $s_i$ retain the denominator in $|q_i s_i|\le Z^{47}/M^2$. If $e_i$ denotes the signed window error then $\gamma_i=i s_i-e_i$ satisfies $q_i(\gamma_i-b)\in\mathbb Z$ and $|q_i\gamma_i|\le3 Z^{47}/M$. Thus each difference multiplied by both denominators is integral and has modulus at most $6Z^{84}/M$. This identifies all four real lifts. With the product of the four denominators, each scaled tail has size at most $Z^{158}/M^2$. The parallelogram relation for the tails therefore holds over the reals. The reciprocal gap gives $|\gamma|\le40 B^2 Z^3/N$ and then $|q_a s_a|\le41 B^2 Z^{40}/(MN)$. The entire argument uses only one row denominator in the conclusion.

### §6. Lemma 6.1

The two separations work on any finite abelian group. The first entry may be an arbitrary indexed family $X_n$. The sheared family is $B(t)-L(nt)$ with arbitrary additive maps from the integers to the group. For positive integers $R\le T$, take any real $U\ge2RT$ and let $E_U$ be the average over the **integers** $|y|\le U$ of the three independent boxes on $\Delta_{L(y)} V$. Then
$$
\mathcal B_2(V)^{64}\le R^{-2}+\sqrt{23328\,U E_U/(TR)} .
$$
For $U=2RT$ the coefficient of $\sqrt{E_U}$ is 216. No injectivity of either map or primality of a modulus is required. The published window $8MR$ and $T=\lfloor M/400\rfloor$ give the explicit coefficient 12219 for $M\ge800$.

For the fourth entry, group the four samples by the **integer** $v=t_0-t_2-t_1+t_2'$ before Cauchy. There are at most $6T$ labels. A pair with a common label gives a horizontal integer $y$ of modulus at most $2RT$, even when its image wraps in the group. Once the first sample quadruple is fixed, at most $6T^2/H$ second quadruples can give any such $y$ when the primitive direction has height at least $H$. This gives the local cost $108U/(TH)$. For fixed third index at most $1+54HR$ pairs remain exceptional. To see this, fix the larger signed primitive coordinate. Its absolute value bounds the other coordinate and divides the range for the common factor. Their product costs at most $9R$. The proof uses a free positive $H$ and also covers $E_U=0$.

### §§7–8. Finite cutoffs

Use the normalized overlap of a segment of $\lfloor 3rp/2\rfloor$ grid points with a translate of itself. Its spectrum is a nonnegative squared modulus with total mass one. For $10\le rp$ and $r\le1/4$, shifting the tent to the grid point nearest an arbitrary real centre gives a multiplier at least $1/6$ in radius $r$ and zero beyond $2r$. The filter applies to any integral multiple of the frequency. This uses only finite Fourier inversion, also for the translated windows of §8. The constant $1/6$ replaces $1/2$ at the inner edge and does not change the powers.

### §7. Positive horizontal replacement

It suffices to Fourier transform in the horizontal variable. Each mode contributes a nonnegative amount to the average by the square identity. With the mode fixed, sum over the slope shift first. The vertical correlation costs at most the energy of the mode by Cauchy. If the remaining geometric mean exceeds $1/D_i$, apply the linear recurrence estimate on the segment of length $T$. This forces $q\le 2048D_i$ and $\|q\xi/p\|_{\mathbb T}\le 48 D_i^2/(TR)$. Thus the exponent of $D_i$ in the cutoff falls from three to two. The argument does not require the vertical Fourier variable or any assumption on its frequency. The exact hypotheses of the finite replacement are in `Spectrum.Ready`.

### §7. Counting completions

Order the first tetrahedron as $000,100,010,001$ and the second as $111,011,101,110$. Write $c(A)=A_0-A_1-A_2-A_3$. The exact relation is $c(A)=c(B)$. Up to sign the three frequencies of the steps are $A_j+B_j+c(B)$ for $1\le j\le3$. The same formulas hold with $A$ and $B$ interchanged. Fix the three denominators $q_j$, without choosing the numerators. Once $B$ is fixed there are at most $144q_j C S$ possibilities for $A_j$ when $p\le CMN$, $C,S\ge1$ and the arc radii satisfy the hypotheses of `Spectrum.Faces`. Group the candidates by the nearest integer to the dilated phase, then use the row window on differences to sharpen the arc to radius $8S/(MN)$. The exact charge already fixes $A_0$. This saves a factor $S$ in the Cauchy bound for the graph. The three denominators are retained, and the projected square sum still tests existence of a completion.

### §7. Testing one opposite face

For each denominator of the first step, take the three independent row measures of masses $|\widehat U_m(\xi)|^2$ at the phases $q_1\xi/p$. The opposite face and the window at $x+y-a$ imply the fourth test with error $4Mr_1+4q_1S/N$. A successful approximation of the last phase has error at most $Z^{47}/M^2$. Multiplication by its row height makes the error at most $1/2$. Lifting the row window now costs exactly $4qS/(MN)$ with the new denominator. Corollary 5.2 bounds the excluded part. The four row probabilities cost at most $1/(|H|T^3)$ each, since three starting indices and the base determine the three terminal indices.

### §7. Proposition 7.1

Take $p/(MN)$ between $1/C$ and $C$, $1\le S\le D$, $D\ge\max(C,10^{10})$, and $D^{1568}\le M\le N$. With the lengths in the paper the estimate holds uniformly in the slope, even for composite $p$. One can take $12\le j\le32$ integral and use the detection scale $Z=D^j/2048$. The two terms in the bound, up to a single explicit constant depending only on $C$, are
$$
D^{-1}+D^{14}S^3\left(D^{-j}+\mathcal E_{D^{1+37j}}(U)\right)^{1/2}.
$$
Here the subscript specifies the denominator cap in the paper's definition of the energy. The choice $j=32$ retains the published cap and saves a factor $S$ in the second term. Lean also verifies the continuous tradeoff in `Spectrum.optimized`, the original $S^4$ bound in `Spectrum.proposition_7_1`, and the lengths including rounding in `Spectrum.at_paper_scales`.

### §8. Minor packets

In the two Cauchy steps, it suffices to check each invariance separately on the support of the initial function. Once the first square has been taken, a nonzero product certifies that both rows are in that support. This gives a direct check of wraparound on the cylinder. For a packet of radius $r$ in $q\xi/p$ use the contractive filter of §7. A nonzero inner product of two differences requires a common Fourier mode. Its two possible centres differ by at most $8r$ modulo one. Under the hypotheses of `Products.minor_total`, including $Z=B^4$, $M'\ge Z^{85}$ and exclusion of approximations to accuracy $Z^{41}/(M'N)$, the sum of the packet masses is at most $6600M'/B$.

### §8. Count common frequencies before summing over divisors

Write $Q$ for the denominator cap in §7 and $Z=B^4$ for the packet scale. For a regular difference with denominator $w$ in row $m$, the two nearest integers determine the same rational distance since $12QS<N$. Bézout's identity gives a valid denominator $\gcd(w,m)$.

For fixed $\alpha$ in the row, first put all exceptional partners $\beta$ into a single set. Take the union over positive integers $k\le QZ^{37}$ of the arcs $\|k\beta/p\|_{\mathbb T}\le 2Z^{41}Q/(MN)$. It has at most $6CQ^2 Z^{78}$ grid points for primes $QZ^{37}<p\le CMN$. This uses the sharper window in Corollary 5.3 and $4S\le Z$. Sum over the admissible **differences** at fixed $\alpha$ by the injection $\xi\mapsto\alpha-\xi$. Now the common set costs its Fourier mass only once, without the divisor factor in the published proof. Only the minor packets incur a sum over denominators, and their total over all rows costs at most $6600M(1+\log Q)/B$.

### §8. The translation average

For $1\le U$, $M\le U$ and $32U\le p$, use the weights $|\sum_{j<k} e_p(jy)|^2/(kp)$ with $k=\lfloor p/(16U)\rfloor$. They have mass one and are at least $1/(128U)$ on $|y|\le U$. They replace the absolute geometric kernel in the mean square. Two frequencies interact only if their difference lifts to an integer of modulus at most $k$. Inside a moving window, multiplying that short difference by the row height removes the ambiguity by an integer. The neighbours of any frequency lie within $4S/(MN)$ of it, so there are at most $24CS$. The average of the squared Fourier coefficient of a horizontal difference is therefore bounded by $3072CS$ times the convolution of the squared coefficients. This removes $\log(2M)$ from that step.

### §8. Averaging over products

For a fixed nonzero multiplier the nonzero fibers of the map $(i,j)\mapsto \ell ij$ in the two integer windows have at most $48CS$ elements. The argument counts integer representatives of a residue and the divisors of each nonzero representative. At zero we use the total spectral mass directly. With $Q^2 B^{313}\|g\|_{U^2}^4\le 1$, the mean of the energy of the regular modes is at most $10^8 C^4 S^2/B$ under the window and packet hypotheses of §8. The center of a row may depend on its index.

### §8. Lemma 8.1

The translated tent has real part at least half the captured mass after correction by the phase of its center. The powers in the next two Cauchy estimates give the exponent $256$ in the moving-window inequality. With $D=S^{512}$ choose $Z=S^{15366}$ for the independent increments, $Q=S^{569054}$ and $B=S^{15368}$. The finite estimate assumes $S\ge\max(10^{10},10C)$, $M\ge S^{5794174}$ and $\|g\|_{U^2}\le S^{-1487073}$. Its conclusion is uniform over all real centers, one for each increment. See `Products.lemma_8_1`.

### Appendix A. Primitive characters and a single vertex

The [quadratic fiber argument](quadratic-fibers.md) gives the bound $\|f\|_{U^3}^8\le\tau(q)\|\widehat f\|_\infty$ for all multiplicative functions on $\mathbb Z/q\mathbb Z$ bounded by one. In the primitive character case this improves the local exponent from $1/336$ to $1/16$ by a single argument for every conductor. A separate mixed cube estimate preserves the full density of the subgroup supporting the function at the origin. Averaging over one period separates the two factors of a weighted character with an explicit error controlled by total variation. The remaining steps are given in [the proof of Lemma A.1](large-mellin.md).

### §8. Theorem 1.3

For the close pairs in the fourth moment, apply the arithmetic–geometric mean inequality to the *two* frequencies before summing over the primed row. The two crossed terms have identical sums by symmetry. This gives the full window mass where the first edition uses its square root. With the new packet scales, `Products.three_slopes` saves $X^{-\delta}$ for $23\,176\,696\delta\le\gamma$ and $5\,948\,292\delta\le c$. See the [power table and proof](paired-frequencies.md). In particular `Products.strong_bilinear` covers $0<c\le\gamma/4$ and `Products.theorem_1_3` recovers the published result. The estimate treats every position of the small $U^2$ norm. Both dyadic normalizations, by the cardinalities and by $MN$, are explicit.

### §10. Two insertions in the cubic moment

The proof of the bound for the convolution uses the three slopes of §8. The proof for the model retains both powers of the unknown norm. Write $x=\|F\|_{U^3}$ and $u=\|F\|_{U^2}$. The insertion of the low part costs at most $\mathcal M^{1/4}u x^6$ and that of the high part costs at most $\|G\|_{U^3}x^7$. Absorption leaves the full saving of the high part in the bound for $x$. See [the calculation and the numerical choices](insertions.md). With the three estimates on the model as hypotheses, the verified composition permits $8\cdot10^{-12}$ in place of $3\cdot10^{-12}$. The proof of Proposition 9.1 still requires the model estimates.

### §10. Periodic envelope

For the small-parameter term the square sum of the common envelope costs $Z^3 X^{o(1)}$ in the range of the paper. The estimate in §10 costs $Z^6 X^{o(1)}$. This uses the Gauss bound before multiplying the two characters and a square-sum estimate for the translated kernels, retaining one power of the variation in the final bound. The precise hypotheses include an absolute mass bound for each divisor. See [the finite statement and proof](periodic-envelope.md). The construction of the model from the original convolution is a separate step.

### Appendix A. Large conductors or large Mellin frequencies

The full saving becomes $Z^{-1/128}$, compared with $Z^{-1/75264}$ in the first edition. Expand only the vertex at the origin. A change of ambient modulus preserves the factor $1/l$ and gives a multiple of the conductor on the subgroup. This avoids a common period for eight characters and the large common divisor case. The real estimate uses monotone finite differences on the actual cyclic group. The resulting bound for the eighth power costs $(1+\log m)^2/|t|$ and an endpoint term for the two zero increments. See [the full statement and proof](large-mellin.md).

### §10. Reassembly

[`Model.raw_transfer`](../KloostermanComplements/FromMellin.lean) removes the two insertion hypotheses in the preliminary calculation. It requires the coefficient formula with its mass bound and the Fourier estimate from §9. These are explicit inputs. Both $8\cdot10^{-12}$ and the original $3\cdot10^{-12}$ are retained. The bound covers cyclic intervals with the explicit loss $1+2(1+\log p)$.

### §9. Exact conductor decomposition

[`Model.induced_gauss`](../KloostermanComplements/InducedTrace.lean) treats an arbitrary output frequency, including zero. The translation by $d$ in the sum of length $ld$ kills the terms with $l\nmid n$. The other terms consist of $l$ full periods. The proof uses the character inverse in the Gauss sum so that the resulting primitive character occurs directly on $n/l$.

[`Model.smooth_model`](../KloostermanComplements/MellinSlot.lean) works with any finite collection of inputs, with repetition. It needs continuity of $W_0$ and takes the numerical mass bound as an explicit input to the coefficient structure. For each fixed $(l,\chi)$ we keep the finite set of contributing quotients $r$ separate. Summing absolute values before collecting those terms only increases the required mass bound. The support constraint is exactly $ld\le rd\le R$. The next step establishes the mass estimate.

### §9. Hybrid sieve and coefficient estimate

The [new argument](hybrid-mass.md) replaces the use of continuous Plancherel by an integral of translates of the finite grid from *Variance*. It applies to arbitrary subsets of the dyad. The mass before collecting common characters is at most $8C_0 H B^2D^3(1+\log R)$, with the constants defined in the linked note. The pointwise assertion is checked on all nonnegative integers. The Fourier assertion is still needed for Proposition 9.1.

### §9. Direct minor-arc bound

Let $X=UV$, $1\le R\le \min(U,V)$, and suppose $|\xi-a/d|>R/X$ for every $a\in\mathbb Z$ and $1\le d\le R$. We can assume $U\le V$. Partition the circle into $\lceil4V\rceil$ equal intervals. Every cell contains at most $12U/R$ points $\{u\xi\}$, counting multiplicity.

Indeed, if all differences of distinct indices in this cell have absolute value at least $R$, spacing suffices. Otherwise fix one nonzero difference $m$ with $|m|\le R$. For any other difference $n$, there are integers $a,b$ with $|m\xi-a|,|n\xi-b|\le1/(4V)$. The integer $an-bm$ has absolute value at most $2U/(4V)<1$. Hence $|n|\,|\xi-a/m|=|n\xi-b|$ and $|n|\le U/R$. The indices lie in a short interval.

[The grid sieve](../KloostermanComplements/MinorSieve.lean) and Cauchy's inequality give $16\exp(2\pi) X AB/\sqrt R$ for the complete rectangle, with coefficient bounds $A,B$. With $p>2\max(U,V)$, [any moving prefix](../KloostermanComplements/MovingPrefix.lean) of the larger variable costs at most $1+2(1+\log p)$ by finite Fourier inversion. This includes $uv\le w$ for every $w$. [The formal bound](../KloostermanComplements/MinorControl.lean) also allows a weight in $uv$ of controlled variation. The proof uses no rational approximation theorem.

## §9. The discrete response

[The new proof](discrete-fourier.md) works with integer displacements. Poisson summation normalizes one linearized expression exactly. Simultaneous translation of input and output keeps the phase fixed. A single difference in the displacement handles all the distant fractions. [The resulting Fourier bound](../KloostermanComplements/QuantitativeFourier.lean) is uniform in the real frequency and keeps the parameters free under the displayed inequalities.

## §§9 and 10. Proposition 9.1

[The transfer to the cycle](../KloostermanComplements/CircleFourier.lean) keeps the unnormalized transform on real frequencies distinct from the normalized transform on the finite field. The latter is a sample divided by the modulus. [Expanding the interval](../KloostermanComplements/IntervalCircle.lean) costs at most $1+2(1+\log p)$ for the continuum estimate. The integer cutoff is $\lfloor X^{1/600}\rfloor$, while the height remains $X^{1/300}$. [The rounding estimates](../KloostermanComplements/FourierScale.lean) cover both parameters.

[The conclusion](../KloostermanComplements/ConvolutionApproximation.lean) takes any $\varepsilon>0$ and supplies a positive coefficient exponent. At all sufficiently large scales it gives the supremum and Fourier bounds with the requested $\varepsilon$ loss. It proves the cubic bound with exponent $8\cdot10^{-12}$, and the same bound times the interval cost on every cyclic interval, even one crossing zero. In particular the interval bound at the published exponent $3\cdot10^{-12}$ needs no logarithmic factor. The cut-off $\Psi$ need only be continuously differentiable. [Explicit smooth functions](../KloostermanComplements/ModelWindows.lean) meet the original support and plateau conditions.

## §11. A common estimate for the projection

[Weight the square of each projected mode by its reduced denominator](projected-phases.md). This gives both the Fourier estimate for the small projection and the boundary error for a rational phase. The zero mode cancels exactly by support of the Gauss transform. The new error on the other modes saves a square root of the modulus, weaker than the boundary estimate in the paper. We retain the stronger exponent $1/100$ for the remaining sum of reciprocal phases.

## §11. Transferring the estimates

For a fixed input $y$, bound the change in the output coordinate by the sum of the [two adjacent mesh majorants](../KloostermanComplements/TransverseDecay.lean). On any subset of the central band the variation is bounded by $40BCT/M$, including the factor $1/y$ in the model. [A common dual sequence](../KloostermanComplements/DualDiscrepancy.lean) preserves the order of the absolute values over the moduli. Thus partial summation needs a bound on common intervals only.

For $1\le D$, $0<W\le D$ and $DW\le\min(M,N)$, the [change of conductor cutoff](../KloostermanComplements/BandSquare.lean) costs at most $2Z^7AMN/W$, assuming squared masses at most $AM,AN$. Here $Z$ is a logarithmic allowance as in [Numerators](https://github.com/Vulkin-prog/kloosterman-numerators-lean/blob/10eb0438cc093ea16e70c6c03ead90046f72bcfa/FreeNumerator/FactorSums.lean). This is the range used here. The proof uses the induced-character large sieve there.

## §11. Wider periodic range

Put $\eta=10^{-17}$. For sufficiently large $Y$ the [strong estimate](../KloostermanComplements/CentralTheorem.lean) is
\[
  \min(Y^{2-15\eta},MN\,Y^{-\eta})
\]
for the sum of absolute values over $q$ in Theorem 11.1. Here $M,N,Q$ independently belong to $[Y^{1-7\eta},Y^{1+7\eta}]$, the absolute value of the residue can grow up to $Y^{3\eta/2}$ and the conductor removed is still $M^{1/6000}$. As in the paper the residue is nonzero and $UV=M$ with both factors at least $M^{1/5}$. Only the lower bounds for $M$ and $N$ are needed to deduce the second estimate from the first. In particular, there is no comparability condition on $MN$.

The proof also accepts weights of modulus at most $Y^{10^{-22}}$ in [the independent estimate](../KloostermanComplements/IndependentBox.lean). Divisor-bounded inputs satisfy this eventually. The raw estimate uses $\delta=3\eta/2$, so the threshold $492800\delta$ is below $8\cdot10^{-12}$, even after converting the scale from $M$ to $Y$. The two dyads of the product fit in the box of half-width $5\delta$. The slack between $11\delta$ and $15\eta$ covers the finite normalization factors.

[The budget](../KloostermanComplements/TotalCost.lean) uses $Z=Y^{10^{-20}}$. The smooth contribution on one dyad is at most $Y^{2-1/1000}$. Moving the conductor threshold costs at most $Y^{2-1/10000}$ there. The uniformity term, including the projection of the uniform residual, is at most $Y^{2-16\eta}$. Both endpoints and both dyads are included in the final bound.

## §11. Coprime average

[Corollary 11.2](../KloostermanComplements/CentralCorollary.lean) holds on the same independent box as the improved Theorem 11.1. The error is at most $MN/(\log Y)^A$ for sufficiently large $Y$. The proof uses the progression form of Siegel–Walfisz as stated in the paper. It suffices to assume it on one of the three factors at the single precision given below. The factor may vary across instances.

Write $k$ for the power of the divisor majorant and $B$ for the exponent on the extra coprimality parameter. We may take both to be nonnegative integers. Put

$$
 T(k)=5+2^{4k+2},\qquad
 \ell=10+2T(k)+T(B),\qquad
 j=\ell+\lceil A\rceil_++1.
$$

Here $\lceil A\rceil_+$ is the nonnegative ceiling. One sufficient input exponent, without any effort to minimize it, is $8j+1$ on the factor's own scale. Set $Z=(\log Y)^2$ and $W=Z^j$. The conductor band above $W$ costs at most $MN Z^\ell/W$. Below $W$ use the primitive character with extra coprimality parameter $q$ itself. Cancellation removes the mean, the number of characters is at most $W^2$ and each costs at most $W$ times the progression error. Averaging $\tau(q)^B$ over the whole dyad costs only a fixed logarithmic power. The relative precision $1/W^4$ thus gives the same cost as for the upper band.

The proof reuses [the divisor recurrence](https://github.com/Vulkin-prog/bilinear-sampling-lean/blob/777aaf2d00b02f57bdf23c3f2cc244663a3a67af/BilinearSampling/DivisorMoments.lean) and [the nonprincipal primitive lift](https://github.com/Vulkin-prog/bilinear-sampling-lean/blob/777aaf2d00b02f57bdf23c3f2cc244663a3a67af/BilinearSampling/SmallTwists.lean) from *Sampling* and the principal-character identity from *Numerators*.

### Section 12. Amplification on the prime scales and the centre of each sum

For the auxiliary scale $r$ write $Y=r^k$ with $k=5\cdot 10^{18}$. The
local §4 bound applies with $\delta=284/k$. On $r^{k-1420}\le M,N,Q\le
r^{k+1420}$, it gives a bound of $r^{2k-3124}$ for $0<|a|\le r$ if the
Gowers norm of the first factor is at most $Y^{-140000000/k}$. Indeed
$492800\cdot284=139955200$ and $11\cdot284=3124$. The new half-width uses the full allowance $5\cdot284=1420$. The proof uses the
actual congruence sum of §4 and the same model on a prime cyclic group.

The reduced-class means of $\theta$ and $\psi$ lie between
$\theta(X)-\log q$ and $\psi(X)$. For the lower bound, every omitted
prime divides $q$, so the omitted weight is at most
$\sum_{d\mid q}\Lambda(d)=\log q$. This gives one argument for changing
both main terms to $X/\varphi(q)$. The proof uses the two global bounds
in `FixedPrime.MainTerms` and the estimate
$\sum_{q\le X}1/\varphi(q)\le(1+\log X)^2$. It does not require an
individual estimate for prime powers in each progression.

The proof separates the distribution of the centred sums from
the choice of endpoints for individual moduli.

### Section 12. Endpoints that depend on the modulus

`FixedPrime.maximal_of_centred` accepts fixed-end estimates at **any**
exponent $b\le1$ and proves both maximal estimates at every
$0\le e<b$. It uses the two global estimates of `MainTerms`. The
centred estimates for $\theta$ and $\psi$ are still inputs at this stage.

For a loss $(\log X)^{-A}$ set $D=(\log X)^{A+2}$ and use the mesh
$\min(X,jX/D)$ with $0\le j\le\lfloor D\rfloor+1$. The last point
covers $y=X$ even when $D$ is an integer. Every positive point $t$
satisfies $t\ge\sqrt X$ and $t^b\ge X^e$ for large $X$. Bracketing $y$
between consecutive points costs at most $X/(D\varphi(q))$ in addition
to the sum of the absolute errors at the positive mesh points. This
majorant is independent of $y$ before summation over $q$.

For $\pi$ the proof first replaces $y$ in the centre of $\theta$ by
$\theta(y)$. Summation by parts with $1/\log(\max(2,n))$ costs only
$1/\log 2$ for the whole family of prefixes. The two suprema run over
real endpoints and are taken inside the modulus sum. Separate elementary
bounds on compact ranges extend the conclusions to every real $X\ge3$.

**Endpoint correction to Theorem 1.2.** For $\pi$ there are only finitely many values on $[2,X]$, so the supremum is a maximum. For $\psi$ the analogue uses a supremum. Take $q=1$ and $X=3$. On $2\le y<3$ the absolute error is $y-\log 2$, whereas at $3$ it is $3-\log 6$. Its supremum $3-\log 2$ is never attained. This distinction leaves the estimate unchanged. The proof bounds all the endpoints for each modulus by a single quantity before taking the supremum.

## Appendix B. Short divisor sums on rectangular products

The first reduction uses a uniform comparison of two reduced residue
classes on three intervals. The precise input, `RoughBox.Comparison`,
has error $C N^{493/1000}$ for $q\le N^{101/200}$ whenever the product
of the upper endpoints is at most $N$. The planned source of this
estimate is [Goldbach Proofs, TauExponents](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/9477d40ea322195b6f33fc5c2c8621e7e97704b9/Conjectures/Goldbach/FriedlanderIwaniec1985Tau3Ap58over115/TauExponents.lean).
The reduction is independent of the proof of that input.

For a fixed signed residue $a$ coprime to $q$, a nonunit multiplier
annihilates both terms in the discrepancy. A unit sends $a$ to one
other reduced class. Averaging the class comparisons over the units
bounds the discrepancy by the same error. This also covers $q=1$.

Each of the three variables can now carry two divisor sums of length
$Y\le x^{1/2000}$, with arbitrary complex coefficients of modulus at
most one. Dividing the two endpoints by the divisor is exact on
half-open intervals. With $N=\lceil 16x\rceil$ the total cost over
any subset of the coprime moduli $q\le x^{501/1000}$ is at most
$17C x^{997/1000}$, since
$501/1000+6/2000+493/1000=997/1000$.
There is no lower bound for a side length. This calculation accounts
for the six truncated sums. The changes of sifting limit and their
errors are separate steps.

## Appendix B · Errors in divisor expansions

For $Y\le x$ a divisor lift with coefficients bounded by one
multiplies the bound for the mean absolute value on every initial
interval by at most $1+\log x$. This follows by counting multiples
before summing the harmonic series. After two lifts the bound is
$(1+\log x)^2$. If the inner approximation has mean absolute error
at most $(1+\log x)^{-E-5}$, the error after the outer lift, multiplied
by either of the other two weights on the two remaining sides,
costs at most $16x/(1+\log x)^E$ in total absolute mass. This is
a bound on triples before the summation over moduli.

## Section 12 · Closing the proof of Theorem 1.2

[PrimeConclusion](../KloostermanComplements/PrimeConclusion.lean) supplies the fixed-end estimates and the main terms used above. Both maximal bounds now hold for $0\le e<1/2+(2877/22)\cdot10^{-18}$. There is an explicit statement for $e=1/2+13\cdot10^{-17}$. The higher level follows from the wider balanced sum in §4 and a fresh estimate of the two product lengths. See the [complete calculation](prime-level.md).

The route to primes in Lean applies the §4 estimate directly to the central products of primes. The proof of the general three-factor result in §11 is independent of this application. The remaining analytic steps use a port of the prime decomposition and a proved nonvanishing statement. The [source map](ports.md) describes where each input comes from. These inputs are part of the proof of the final result.

## Appendix B · Removing the side-length restriction

[Lemma B.1](../KloostermanComplements/BoxConclusion.lean) allows either an interval of integers above one with all prime factors exceeding $x^{4/25}$ or a singleton $\{1\}$ in a missing coordinate. Only the supported products need to lie in $(x,2x]$. There is no upper bound $x^{0.41}$ on the three sides. The estimate holds for every subfamily of the coprime moduli in $(Q,2Q]$ for

$$
\frac{\sqrt{x}}{2(\log x)^B}\le Q\le x^{1/2+10^{-6}}.
$$

This upper bound is specific to the interval estimate. The prime theorem uses the smaller range just described.

1. Empty support has zero discrepancy. Otherwise, keeping two coordinates fixed shows that the largest element of each side is strictly less than twice the smallest. [BoxHull](../KloostermanComplements/BoxHull.lean) recovers a dyadic description from the extremal elements of the support. A nontrivial side has scale at least $x^{4/25}$.
2. If a live side has scale at most $x^{33/200}$, all its supported integers are prime for large $x$. Indeed $2x^{33/200}<x^{8/25}$. Fold the other two sides into a divisor-bounded weight on two neighbouring dyads and apply the estimate for a short factor. [BoxShort](../KloostermanComplements/BoxShort.lean) implements the reduction.
3. Otherwise [BoxBuchstab](../KloostermanComplements/BoxBuchstab.lean) expands the sifting limit of each live side. The three changes are made one at a time. [BoxIncrement](../KloostermanComplements/BoxIncrement.lean) controls the increments. [BoxModel](../KloostermanComplements/BoxModel.lean) bounds the remaining model, including the error of the divisor approximation after summing over moduli.
4. The comparison used in the model follows from the [uniform unweighted estimate](../KloostermanComplements/BoxComparison.lean) for two reduced classes. [BoxJoin](../KloostermanComplements/BoxJoin.lean) combines the alternatives. [BoxSifted](../KloostermanComplements/BoxSifted.lean) and [BoxConclusion](../KloostermanComplements/BoxConclusion.lean) transport the result back to the intervals and supply the analytic inputs.
