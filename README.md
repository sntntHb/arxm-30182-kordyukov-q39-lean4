# Resolution of Question 3.9 (`q:seq1`) of Kordyukov (`arXiv:math/0601093v2`)

[![Verify Lean 4](https://github.com/sntntHb/arxm-30182-kordyukov-q39-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/arxm-30182-kordyukov-q39-lean4/actions/workflows/verify.yml)

Machine-checked, standalone **Lean 4** (`leanprover/lean4:v4.36.0`, zero external dependencies, `Init`-only, standard axioms `[propext, Classical.choice, Quot.sound]` only) formalization (`KordyukovQ3_9.lean`).

See [REPORT.md](REPORT.md) for the complete mathematical report and literature audit.

## Verification
```bash
lean -o KordyukovQ3_9.olean KordyukovQ3_9.lean
python3 verify_all.py
```
