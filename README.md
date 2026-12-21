# Resolution of Question 3.9 (`q:seq1`) of Kordyukov (`arXiv:math/0601093v2`)

[![Verify Lean 4](https://github.com/sntntHb/arxm-30182-kordyukov-q39-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/arxm-30182-kordyukov-q39-lean4/actions/workflows/verify.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25473667.svg)](https://doi.org/10.5281/zenodo.25473667)

Machine-checked, standalone **Lean 4** (`leanprover/lean4:v4.36.0`, zero external dependencies, `Init`-only, standard axioms `[propext, Classical.choice, Quot.sound]` only) formalization (`KordyukovQ3_9.lean`).

See [REPORT.md](REPORT.md) for the complete mathematical report and literature audit.

## Verification
```bash
lean -o KordyukovQ3_9.olean KordyukovQ3_9.lean
python3 verify_all.py
```

## Citation & Permanent Archive
- **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.25473667`](https://doi.org/10.5281/zenodo.25473667)
- **Zenodo Concept DOI (all versions):** [`10.5281/zenodo.25473666`](https://doi.org/10.5281/zenodo.25473666)
