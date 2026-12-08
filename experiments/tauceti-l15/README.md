# Tau Ceti bridge for Erdős 514(ii): roadmap L15

Isolated Lake experiment. The root package's toolchain
(`leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`) is unchanged.

Release: https://github.com/TauCetiProject/TauCeti/releases/tag/v4.36.0,
target commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` (the same release
the erdos-460 experiment references). Lean `leanprover/lean4:v4.36.0`;
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (pinned by Tau Ceti's
manifest; no separate Mathlib requirement is declared here).

## What it proves

* `TauL15.lean`: `Erdos514.TauL15.sublevelSimplyConnected`, i.e. roadmap
  L15 (`SublevelSimplyConnected`, copied verbatim from
  `Erdos514/ShortAscentAssembly.lean`). Proof: a component `U` of
  `{‖f‖ < B}` has no holes, because a bounded component of `Uᶜ` is cut out
  by an open `V` with compact closure and `frontier V ⊆ U`
  (`IsClosed.exists_isOpen_isCompact_closure_disjoint_frontier`); the
  maximum modulus principle gives `‖f‖ < B` on `closure V`, so the
  component of `x` in `{‖f‖ < B}` would be clopen and bounded. Tau Ceti's
  `TauCeti.isSimplyConnected_of_filledHull_subset` (Rudin, *Real and Complex
  Analysis*, Thm 13.11, as formalised in Tau Ceti) then gives simple
  connectivity.
* `TauL15End.lean`: `Erdos514.TauL15.erdos514_ii`, the conclusion of the
  root theorem `Erdos514.ShortAscent.erdos514_ii_of_sublevel` with L15
  discharged. The root chain's source files are compiled here, in place,
  with this package's toolchain (the `Erdos514` lean_lib with
  `srcDir = "../.."`); outputs stay in this package's `.lake`.
* `Audit.lean`: `#print axioms` for the three declarations.

This is a formalisation of the Lewis–Rossi–Weitsman (1984) route recorded
in `research/514ii-ROADMAP.md`. No novelty or "solved" claim; see the
roadmap for what exactly is and is not established.

## Build

    echo '[[cache.service]]' ...   # see lake-cache-config.toml
    LAKE_CONFIG=$PWD/lake-cache-config.toml lake cache get \
      --service tauceti --repo TauCetiProject/TauCeti --package TauCeti --mappings-only
    LAKE_CONFIG=$PWD/lake-cache-config.toml lake build TauL15End
    LAKE_CONFIG=$PWD/lake-cache-config.toml lake env lean Audit.lean

`lake-cache-config.toml` holds the Tau Ceti cache service from
https://taucetiproject.org/#use-it-from-lean, so `~/.lake/config.toml` need
not be edited.
