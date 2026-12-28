# Source map for the analytic inputs

The library uses two proofs with large external inputs. The first is the distribution of primes for a fixed class in §12. The second is the comparison of rough boxes in Appendix B. Both use the same local build of Lean 4.37.1 and the Mathlib revision in [the manifest](../lake-manifest.json).

## Sources

The [file inventory](ports.tsv) lists all 578 modules under [Conjectures](../Conjectures/), each with an original path, the Git blob identifier at the pinned revision and the SHA-256 digest of the adapted file. There are 570 distinct source files. Eight of the adaptations extract further arguments from that same set of files. The addresses in the second column are relative to the root of [Goldbach Proofs at 9477d40](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/9477d40ea322195b6f33fc5c2c8621e7e97704b9). This is an Apache-2.0 project. [NOTICE](../NOTICE) identifies the additional sources. Individual headers preserve more detailed acknowledgments.

Only Lean source in the import graph is included. This project supplies its own Lake configuration. Source files from the original distribution have been checked against the Git tree for the pinned commit. The following command checks the paths and hashes of the local versions.

```sh
node scripts/check-ports.mjs
```

## Port to Lean 4.37.1

* The modules use explicit public imports and declarations. The power estimates need to unfold several definitions across files. The port gives these definitions the corresponding visibility. Old directives sealing instances of the real numbers have been removed where the current API makes the operations opaque.
* The port revises names of lemmas, structure projections and tactic calls for the pinned Mathlib. For example, the spectral norm inequality now bounds a spectral value directly by the operator norm. Two arguments in `BlueKloostermanModulationV2/Pack05.lean` use that form. The updates to four files on Picard–Vessiot theory follow the PaperLib revision in [NOTICE](../NOTICE).
* Some proofs are divided into smaller lemmas to control memory consumption. The changes preserve the mathematical interfaces used here. Upstream style and deprecation warnings are visible during compilation.
* The arithmetic side of the prime proof uses the cube norm and interval estimates from the pinned [BilinearSampling](https://github.com/Vulkin-prog/bilinear-sampling-lean/tree/777aaf2d00b02f57bdf23c3f2cc244663a3a67af) dependency. The nonvanishing input is discharged by `New.zeros_on_line New.grh` from the pinned [PrimeVariance](https://github.com/Vulkin-prog/prime-variance-lean/tree/ee507c1dca1c2d8ad825ade691d9069d1abea1ce/AffineGRH) sources. The proof of the global estimates for the von Mangoldt function comes through the [common-window project](https://github.com/Vulkin-prog/elliott-halberstam-windows-lean).
* The upstream work already draws on this series of papers. To keep the dependency direction explicit, the prime decomposition takes the power estimate directly from [PowerRaw](../KloostermanComplements/PowerRaw.lean), with the application in [PrimeSignal](../KloostermanComplements/PrimeSignal.lean). The decomposition proves a conditional implication from an amplification bound. This project supplies that bound before applying the implication. The import graph is acyclic.

## Keeping a power symbolic

In [Pack07](../Conjectures/Goldbach/BlueKloostermanModulationV2/Pack07.lean), `sieveDimension_ge_26` bounds $26 \cdot 2^{16000000}$ below by $26$. A proof by arithmetic normalization placed a 16,000,005-bit numeral in an auxiliary proof term. Exporting it requires a decimal string with more than 4.8 million digits. The direct proof uses positivity of the power and monotonicity of multiplication. It leaves the exponent symbolic and preserves the statement.

## Changes to the mathematics

[FinalWeights](../Conjectures/Goldbach/Bfi1987FixedResidueAverageBeyondSqrtLogPower/FinalWeights.lean) and [FinalCentral](../Conjectures/Goldbach/Bfi1987FixedResidueAverageBeyondSqrtLogPower/FinalCentral.lean) carry the new powers in the central estimate. [SingleEngines](../Conjectures/Goldbach/Bfi1987FixedResidueAverageBeyondSqrtLogPower/SingleEngines.lean) combines the five estimates for the other ranges, nonvanishing and the central estimate. The [level calculation](prime-level.md) gives the arithmetic.

The eight `Rough*.lean` files use the decomposition into short factors and a lower sifting limit with cutoffs adapted to Appendix B. They are used in conjunction with the unweighted comparison of two classes in `FriedlanderIwaniec1985Tau3Ap58over115`. The [box proof](../KloostermanComplements/BoxConclusion.lean) then treats one, two or three live factors. See the [changes by section](changes.md) for the comparison with the published proof.

The repository uses the preceding results through proved Lean theorems. Local lemmas may take hypotheses for these inputs so that the dependence is visible. The final statements about fixed residue classes and rough intervals have no unproved analytic assumption.
