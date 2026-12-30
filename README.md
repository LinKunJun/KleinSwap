# KleinSwap in Lean 4

Formal proofs accompanying KleinSwap. The [theorem index](THEOREMS.md) identifies the manuscript versions by SHA-256 and links each covered result to its Lean declaration. The [assumptions register](ASSUMPTIONS.md) distinguishes imported mathematical inputs from axioms reported by the kernel.

## Build

Use Lean **4.37.1** and Mathlib **v4.37.1**. The toolchain and Mathlib revision are pinned in this directory. Run the following from the directory containing `lakefile.toml` with Elan, Lake and Git available.

```sh
lake update
lake exe cache get
lake build
```

The dependency download can be large. On a shared system, set `LEAN_NUM_THREADS` to the number of threads allocated to the build. The library root [MainResults](Proofs/MainResults.lean) imports the proof families and prints the axiom dependencies.

## Reproduce the audit

With Python 3.9 or newer, run `python3 verify.py` after obtaining the dependencies. The script checks the exact source set, runs the build and replays the Lean queries. To inspect a downloaded release without compiling, run `python3 verify.py --source-only`. SHA-256 verification assumes the distributed LF line endings.

The snapshot includes 95 Lean files and 281 selected declaration reports. [Raw output](audit/axioms.txt) and [machine-readable records](audit/results.json) are provided. These counts include supporting lemmas. They measure the scope of the audit.

## Layout

- `Proofs/` contains the complete local import closure of the selected modules.
- `Review`, `AnalysisBounds` and `SharedWalk` contain shared definitions or lemmas. Some dependencies use the other manuscript’s namespace.
- `THEOREMS.md` gives the correspondence and differences in formulation.
- `ASSUMPTIONS.md` records classical inputs.

The formal statements specify exactly what was checked. The correspondence to prose is a separate mathematical judgment. This collection covers the results listed in the index.
