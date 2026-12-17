# Plouffe's generating function for Twopins positions (OEIS A005685): Lean 4 project

This folder lets anyone re-check the formal proof independently.

- `OMAStatements/S_oeis_a005685.lean`: the formal statement of the problem, written by Nishanth Ulhas Nair (Left to Solve PR #123332), used unchanged. Its theorem `main` ends in `sorry` because it is the claim itself. The proof uses only its type.
- `Proof.lean`: the proof, ending in `theorem OMA.solution : ...`.
- `Check.lean`: prints the axioms the final theorem depends on.

## How to check

1. Install elan, the Lean version manager: https://github.com/leanprover/elan
2. In this folder run:

   ```
   lake exe cache get    # downloads prebuilt Mathlib (a few GB)
   lake build
   ```

3. The build must end with:

   ```
   'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
   ```

   These are Lean's three standard axioms. No `sorryAx` means nothing is assumed without proof.
   One warning, "declaration uses `sorry`", in the statement file is expected (see above).

Versions: Lean 4 v4.33.1 (`lean-toolchain`), Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474 (`lakefile.toml`, `lake-manifest.json`).
These are the versions pinned by the Left to Solve checker (formal-conjectures commit 9097e2f).

The human-readable proof is in `A005685-paper.pdf`, in the same Zenodo record.

## License

Apache License 2.0 (see `LICENSE`), as for the Left to Solve repository (https://github.com/lefttosolve2/open-math-agents), from which the statement file comes.
