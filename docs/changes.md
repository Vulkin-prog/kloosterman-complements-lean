# Changes and scope

## Source checks

[Seed.lean](../KloostermanComplements/Seed.lean) ports the 20 algebraic checks by Brice Pouly from Lean 4.35.0. The mathematical hypotheses and conclusions are unchanged. The original source and its license are identified in [NOTICE](../NOTICE). The build uses the module system of Lean 4.37.1.

## §2 · Prescribed residue classes

Let $v$ be primitive. A Bézout relation gives a column $u$ with determinant one against $v$. Starting with any representative $β$ in the required class, add $(D-\det(v,β))u$. This proves existence with no condition on the size of the entries. The same Bézout coefficients show that every difference between two lifts is a multiple of $dv$. The algebraic description even works for $d=0$ if congruence is read as equality. The phase assertion requires $d\ne0$.

Both positions in the paper arise from $l(w)/l(v)$ for a linear functional $l$ with integral coefficients and $l(v)\ne0$. Taking $l$ to be a coordinate or the dot product with $v$ gives the two cases. This unifies the well-definedness argument. It does not extend the claimed exponential sum estimate to arbitrary positions.

The 20 initial identities and the lift and phase assertions of §2 are checked. The 17 numbered estimates remain open. The published article is unchanged.
