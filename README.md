# Machine-checked proofs of OEIS conjectures (Lean 4)

Nishanth Ulhas Nair · ORCID [0000-0002-8832-0329](https://orcid.org/0000-0002-8832-0329)

Each folder holds one result: a paper (PDF) with a plain-language summary, the full human-readable proof, credits and references, and a self-contained Lean 4 project that anyone can compile to re-check the proof. The permanent, citable copies are on Zenodo. This repository mirrors them for easy browsing.

| Folder | Result | Zenodo DOI |
|---|---|---|
| [`a005685`](a005685) | Proof of Plouffe's generating function for Twopins positions (OEIS [A005685](https://oeis.org/A005685)) | [10.5281/zenodo.25343086](https://doi.org/10.5281/zenodo.25343086) |
| [`a121065`](a121065) | The conjectured recurrence for OEIS [A121065](https://oeis.org/A121065) is false: counterexample at n = 50 | [10.5281/zenodo.25343090](https://doi.org/10.5281/zenodo.25343090) |
| [`a005777`](a005777) | Self-contained proof of Kotesovec's generating function for OEIS [A005777](https://oeis.org/A005777) | [10.5281/zenodo.25343093](https://doi.org/10.5281/zenodo.25343093) |
| [`a348484`](a348484) | Machine-checked proof of Yang Hong's formulas for OEIS [A348484](https://oeis.org/A348484) (non-attacking dabbabas; solution due to G. P. Jelliss) | [10.5281/zenodo.25391056](https://doi.org/10.5281/zenodo.25391056) |

Each DOI above is for version 1. For the first three records, the DOIs 10.5281/zenodo.25343085 (A005685), 10.5281/zenodo.25343089 (A121065) and 10.5281/zenodo.25343092 (A005777) always point to the latest version.

## Credits

These results build on the work of many people, credited in full in each paper: R. K. Guy, S. Plouffe, G. P. Jelliss, Yang Hong, N. J. A. Sloane, E. G. Whitehead Jr., V. Kotesovec, Chai Wah Wu, R. G. Opao and the other OEIS contributors; the Left to Solve project and its contributors (including pramakaisar, marcusbuffett, bigdegenenergy, agi2029 and ccsi010); and the Lean, Mathlib and formal-conjectures communities. The A005777 formula also follows from Whitehead (1979), as ccsi010 pointed out first, and agi2029 gave the first accepted formal proof on Left to Solve. The papers set out who did what, and when.

## Checking a proof

Install [elan](https://github.com/leanprover/elan), then in a `lean-project` folder run:

```
lake exe cache get
lake build
```

The build ends by printing the axioms the theorem depends on, which must be only `[propext, Classical.choice, Quot.sound]`. Details are in each folder's README.

## AI use

Prepared with substantial assistance from Claude Opus 5.5 (Anthropic). The author directed the work and is responsible for it. Correctness of the formal results rests on the Lean kernel.

## License

Papers (PDF): [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Lean code: Apache-2.0 (see [LICENSE](LICENSE)). The statement files are from the [Left to Solve](https://github.com/lefttosolve2/open-math-agents) repository, also Apache-2.0.
