# Proof map for complements

The table follows the section order and source labels of [the published article](https://doi.org/10.5281/zenodo.25686544).
An open section may contain checked intermediate results. Its full statement is still pending.

| Section | Subject | Article labels | Status |
| --- | --- | --- | --- |
| 1 | Which weights can a modular inverse carry? | `th:inverse`, `th:primes`, `th:bil` | Open |
| 2 | Completing an integer column | `prop:complement` | Open |
| 3 | Four forms on a column | `lem:column` | Open |
| 4 | Balanced products and the three squares | `prop:raw` | Open |
| 5 | A rational approximation test on three rows | `lem:incidence`, `cor:triple`, `cor:para` | Open |
| 6 | Separating two directions with a common shift | `lem:shifts` | Open |
| 7 | Two tetrahedra of frequencies | `prop:tetra` | Open |
| 8 | Three slopes at a product spacing | `lem:spread` | Open |
| 9 | A model for a convolution | `prop:model` | Open |
| 10 | Two insertions in a cube of order three | Supporting argument | Open |
| 11 | The same complement in the periodic model | `th:central`, `cor:sw` | Open |
| 12 | From central products to primes | Supporting argument | Open |
| 13 | Large conductors or large Mellin frequencies | `lem:high` | Open |
| 14 | The estimates with at most three intervals | `lem:intervals` | Open |

## Checked ingredients

- [Seed](../KloostermanComplements/Seed.lean) contains the original 20 finite checks. The coordinate identities, two unimodular maps and field calculations are auxiliary results.
- [Lift](../KloostermanComplements/Lift.lean) proves `Complements.lifts`, an exact parametrization for any compatible residue vector and primitive column.
- [Position](../KloostermanComplements/Position.lean) proves `Complements.phase_independent`, `Complements.projection_independent` and `Complements.inverse_coordinate`. The sign of the latter comes from determinant $-1$.

The 20 initial identities and the lift and phase assertions of §2 are checked. The 17 numbered estimates remain open.
- [RectangleCS](../KloostermanComplements/RectangleCS.lean), [Strands](../KloostermanComplements/Strands.lean) and [TwoAxes](../KloostermanComplements/TwoAxes.lean) express the full Cauchy–Schwarz moment as an average of one-variable uniformity moments.
- [ProductPole](../KloostermanComplements/ProductPole.lean) proves `Complements.Rectangles.balanced_cancellation` for every positive number of steps along each axis and every primitive additive character on a finite field.
- [WeightedKernel](../KloostermanComplements/WeightedKernel.lean) proves `Complements.Plane.interlaced_sum`, including arbitrary periodic coefficients and the cost of the boundary. [IntegerSquare](../KloostermanComplements/IntegerSquare.lean) and [Transfer](../KloostermanComplements/Transfer.lean) state the geometric comparison.
