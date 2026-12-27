# Proof map for complements

The table follows the section order and source labels of [the published article](https://doi.org/10.5281/zenodo.25686544).
An open section may contain checked intermediate results. Its full statement is still pending.

| Section | Subject | Article labels | Status |
| --- | --- | --- | --- |
| 1 | Which weights can a modular inverse carry? | `th:inverse`, `th:primes`, `th:bil` | 1.1 checked. 1.2 and 1.3 open |
| 2 | Completing an integer column | `prop:complement` | 2.1 checked |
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

- [RectangleCS](../KloostermanComplements/RectangleCS.lean), [Strands](../KloostermanComplements/Strands.lean) and [TwoAxes](../KloostermanComplements/TwoAxes.lean) express the full Cauchy–Schwarz moment as an average of one-variable uniformity moments.
- [ProductPole](../KloostermanComplements/ProductPole.lean) proves `Complements.Rectangles.balanced_cancellation` for every positive number of steps along each axis and every primitive additive character on a finite field.
- [WeightedKernel](../KloostermanComplements/WeightedKernel.lean) proves `Complements.Plane.interlaced_sum`, including arbitrary periodic coefficients and the cost of the boundary. [IntegerSquare](../KloostermanComplements/IntegerSquare.lean) and [Transfer](../KloostermanComplements/Transfer.lean) state the geometric comparison.
- [LineCount](../KloostermanComplements/LineCount.lean) and [ShortDirection](../KloostermanComplements/ShortDirection.lean) bound the size of one line and construct a short primitive vector.
- [ColumnReduction](../KloostermanComplements/ColumnReduction.lean), [IndexBasis](../KloostermanComplements/IndexBasis.lean), [IndexPrimitive](../KloostermanComplements/IndexPrimitive.lean) and [IndexSize](../KloostermanComplements/IndexSize.lean) give an oriented basis, the precise inverse image and the primitivity equivalence.
- [ParallelRows](../KloostermanComplements/ParallelRows.lean) proves `Complements.Plane.Frame.parallel_count` by recovering both rows from four bounded integers.
- [Families](../KloostermanComplements/Families.lean) and [GroupLines](../KloostermanComplements/GroupLines.lean) partition the primitive points and charge all excluded lines.
- [Prescribed](../KloostermanComplements/Prescribed.lean), [PrimeCorrection](../KloostermanComplements/PrimeCorrection.lean), [PhaseSplit](../KloostermanComplements/PhaseSplit.lean) and [Observation](../KloostermanComplements/Observation.lean) handle both congruences, including the case $d=1$, and the real error. Main steps are `offset_prime`, `offset_congr`, `twist_pair` and `phase_loss` in `Complements.Plane.Frame`.
- [FiniteBound](../KloostermanComplements/FiniteBound.lean) gives `Complements.Plane.Data.finite_complement` for an arbitrary admissible prime and number of groups. It uses [ExtendedWeight](../KloostermanComplements/ExtendedWeight.lean) to sum the error over each group and [PairedSignals](../KloostermanComplements/PairedSignals.lean) for the nonparallel pairs.
- [AvoidPrime](../KloostermanComplements/AvoidPrime.lean) and [PowerRange](../KloostermanComplements/PowerRange.lean) choose the prime and give the full range of parameters with an explicit uniform estimate for $Y\ge 1$.
- [ColumnBound](../KloostermanComplements/ColumnBound.lean) proves `Complements.Plane.proposition_2_1`, `proposition_2_1_stronger` and `proposition_2_1_range`. The factor 2 allowed on the original radius is harmless, and the separation hypothesis still uses $Y/H$. The two coordinate observations and the orthogonal projection can be chosen separately at each input. `full_rule` and `extend_rule` in [LocalRule](../KloostermanComplements/LocalRule.lean) supply the lifts.
- [ModularInverse](../KloostermanComplements/ModularInverse.lean) proves `Complements.Plane.theorem_1_1`, `theorem_1_1_stronger` and `theorem_1_1_range`. The domain equality `mem_pairs` fixes the strict lower endpoint and the weak upper endpoint. `inverse_valid` gives a concrete representative using the first Bézout coefficient of $(n,q)$.
- [FourLines](../KloostermanComplements/FourLines.lean), [SquareHarmonics](../KloostermanComplements/SquareHarmonics.lean) and [FilterCost](../KloostermanComplements/FilterCost.lean) give the constant-mode estimates on the field and the integer square, including restrictions by individual inequalities or congruences. These are parts of §3.
- [PlaneRegion](../KloostermanComplements/PlaneRegion.lean) tracks convexity and cost for a family of cuts. [RationalForms](../KloostermanComplements/RationalForms.lean), [Heights](../KloostermanComplements/Heights.lean) and [FourWeights](../KloostermanComplements/FourWeights.lean) clear denominators, test the exact support and identify each allowed value over the prime field. See `clear_value`, `clear_det` and `Quad.field_eq` in `Complements.Plane.Columns`.
- [FormSupport](../KloostermanComplements/FormSupport.lean) gives `Quad.region`, paying for the eight strict bounds but no factor for the four congruences. [ResidueCost](../KloostermanComplements/ResidueCost.lean) gives `Periodic.test` by orthogonality and Parseval on the product of two cyclic groups.
- [FirstColumn](../KloostermanComplements/FirstColumn.lean), [ReciprocalTail](../KloostermanComplements/ReciprocalTail.lean) and [ConstantMode](../KloostermanComplements/ConstantMode.lean) prove the estimate for the constant Fourier mode in §3. The finite form is `Complements.Plane.Columns.Quad.constant`, for any real cutoff $A>0$.
- [PositiveGrid](../KloostermanComplements/PositiveGrid.lean) and [GridDiscrepancy](../KloostermanComplements/GridDiscrepancy.lean) give the discrete kernel, its exact mass, a tail bound and discrepancy for complex weights under a bound on the nonzero modes. See `Grid.mass` and `Grid.Modes.error`.
- [GridCells](../KloostermanComplements/GridCells.lean) and [RoutedColumns](../KloostermanComplements/RoutedColumns.lean) sum over compatible second columns exactly, including ties in the nearest integer. [NormalProjection](../KloostermanComplements/NormalProjection.lean) quantifies the displacement in a linear observation. [NonzeroMode](../KloostermanComplements/NonzeroMode.lean) applies Proposition 2.1 to bound the interior and mass on each convex boundary region.
- [ColumnFaces](../KloostermanComplements/ColumnFaces.lean) treats both conventions for a real threshold and gives the exact integer inequalities after projection. [BoundaryBands](../KloostermanComplements/BoundaryBands.lean) and [BandIncidence](../KloostermanComplements/BandIncidence.lean) isolate and count possible changes, including the zero normal on the second column. The counting result is `Complements.Plane.Columns.total_bands`.
- [CellError](../KloostermanComplements/CellError.lean), [CompatibleAverage](../KloostermanComplements/CompatibleAverage.lean), [CellMain](../KloostermanComplements/CellMain.lean) and [StageBound](../KloostermanComplements/StageBound.lean) combine the estimates on a separated region. [FixedContent](../KloostermanComplements/FixedContent.lean) proves the exact sum identity and the resulting estimate `Complements.Plane.Columns.fixed_content`.
- [SeparatedPieces](../KloostermanComplements/SeparatedPieces.lean), [ContentSum](../KloostermanComplements/ContentSum.lean) and [FullColumns](../KloostermanComplements/FullColumns.lean) give the disjoint four-piece decomposition and sum exactly over positive divisors of $|D|$. The reduction `split_bound` includes the effect of content on the radius, support, determinant, periodic coefficient and four weights.
- [ColumnScales](../KloostermanComplements/ColumnScales.lean), [ContentScales](../KloostermanComplements/ContentScales.lean), [ColumnData](../KloostermanComplements/ColumnData.lean), [GridCosts](../KloostermanComplements/GridCosts.lean), [MeanCosts](../KloostermanComplements/MeanCosts.lean), [CombinedCosts](../KloostermanComplements/CombinedCosts.lean) and [FiniteColumn](../KloostermanComplements/FiniteColumn.lean) choose all parameters and check the powers. The result with explicit losses is `Complements.Plane.Columns.Input.finite`.
- [ColumnLoss](../KloostermanComplements/ColumnLoss.lean) and [FourOnColumn](../KloostermanComplements/FourOnColumn.lean) prove `Complements.Plane.Columns.lemma_3_1` and `lemma_3_1_stronger` for rational linear forms with height in lowest terms, both Euclidean length conditions, an arbitrary coefficient modulo $d$ and at most $J$ half-spaces. The prime field functions are read through `readCentered`. In this application $P_0>2$ already follows from the numerical bounds.
- [DirectLifts](../KloostermanComplements/DirectLifts.lean) and [DirectMinor](../KloostermanComplements/DirectMinor.lean) give the congruence tests and reconstruction with unreduced moduli. [KeyPairs](../KloostermanComplements/KeyPairs.lean) gives the finite Cauchy inequality and ordered-pair expansion for a general grouping map. These are parts of §4.
