# STATUS.md — Antigravity Progress & Handoff State

* **Active Phase:** Phase 1 — Ultra-Thin Lean Core (`SpecCore` + `PyCompat`)
* **Pinned Toolchain:** `leanprover/lean4:v4.36.0`
* **Last Verification Gate Run:** Not yet run (`./scripts/verify_lean.sh`)

---

## Phase 1 Checklist

### Infrastructure & Smoke Test
- [x] `lean/lean-toolchain` pinned to `leanprover/lean4:v4.36.0`
- [x] `lean/lakefile.toml` initialized with `v4.36.0`-compatible `Plausible` (`v4.36.0`, `054b228ce0ac61d767c6e71ba73a24728f191b72`) + `testDriver = "pbt_tests"`
- [x] 10-line smoke test passed (`experimental.vcgen`, `experimental.intrinsic`, `grind`, `Plausible`, `lake check`, `lake test`)
- [x] Verified options and `Plausible` revision recorded in `AGENTS.md`

### `SpecCore` (Standalone Lean 4 — Zero `PyCompat` Imports)
- [x] `SpecCore/Order.lean` (`Sorted`, `SortedRange`, `StrictlySorted`, `Partitioned`)
- [x] `SpecCore/Bag.lean` (`Perm`, `BagEq`, `AllUnique`, `SameElems`)
- [x] `SpecCore/Frame.lean` (`EqOutside`, `SameSize`)
- [x] `SpecCore/Aggregate.lean` (`SumRange`, `MinRange`, `MaxRange`, `CountP`)
- [x] `SpecCore/Search.lean` (`ExistsInRange`, `ForallInRange`, `FirstIndexOf`)
- [x] `SpecCore/Refine.lean` (`Refines`, fixed-width `UInt64`/`USize` <-> `Int` lemmas)
- [x] `SpecCore/PBT.lean` (`Plausible` test & spec-weakness helpers)

### `PyCompat` (Thin Python Semantic Shim)
- [x] `PyCompat/Error.lean` (`PyError`)
- [x] `PyCompat/Ops.lean` (`pyDiv`, `pyMod`, `pyGet`, `pySet`, `pySlice`)
- [x] `PyCompat/Specs.lean` (`@[spec]` lemmas for `vcgen`)

### Phase 1 Benchmarks

| Benchmark | Mode | Uses `PyCompat`? | `Spec.lean` | `Impl` + `Proof` | `Plausible` | `lean_verify` |
|---|---|---|---|---|---|---|
| `isqrt` | Contract | No | [x] | [x] | [x] | [x] |
| `binary_search` | Refinement | No | [x] | [x] | [x] | [x] |
| `sort` | Contract (`Sorted` + `Perm`) | No | [x] | [x] | [x] | [x] |
| `prefix_sums` | Refinement (`Aggregate`) | No | [ ] | [ ] | [ ] | [ ] |
| `py_div_indexing` | Refinement (`UInt64` + `PyCompat`) | Yes | [ ] | [ ] | [ ] | [ ] |
| `graph_reachability` | Inductive `Prop` | No | [ ] | [ ] | [ ] | [ ] |

---

## Verification Output Log
*(Phase 1 agent: paste the final passing summary of `./scripts/verify_lean.sh` and `lean_verify` here before handoff.)*

## Next Agent Starting Point
1. Run the toolchain smoke test and initialize `lean/`.
2. Build the vertical slice (`SpecCore` basics + `isqrt` + `binary_search`) first before expanding to the remaining modules and benchmarks.