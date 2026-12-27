# Kloosterman fractions with weights on linear forms and primes in a fixed residue class

[Zenodo v1](https://doi.org/10.5281/zenodo.25686544) · [Hexagon v1](https://hexagonmath.org/2612.09287v1) · [Published TeX sources](https://github.com/Vulkin-prog/liouville-chowla-c0/blob/b86ba3ac0c0ad2b59309dcff569898f524e62cd8/publications/sources/complements-sources.zip)

PDF SHA-256 · `2836d674cb6aa0b7163d06e31dd1a78a2842995e682736e6acc0690441a27fa0`

## Formalization in progress

The lift and phase identities, complete rectangular average, nonparallel integer estimate, partition of lines and two-period correction in §2 are checked. The 17 numbered estimates remain open. No Palomar submission has been made for this work.

The main estimates concern arbitrary bounded weights on integral linear forms, a bilinear average of three finite-field translates, and the level $1/2+10^{-17}$ for primes in **one fixed nonzero residue class**. In the last estimate the maximum is over the endpoint. The modulus may be any positive integer coprime to that class within the indicated range.

See the [proof map](docs/proof-map.md) and the [record of changes and limitations](docs/changes.md).

## Reproduce the checks

Use Lean 4.37.1 and the Mathlib revision recorded in [lake-manifest.json](lake-manifest.json).

```sh
lake exe cache get
lake build
```

Brice Pouly. Prepared with substantial assistance from OpenAI Codex (GPT-6). New Lean code is licensed under Apache-2.0. See [NOTICE](NOTICE) for the adapted material and dependency credits.
