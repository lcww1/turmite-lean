#!/usr/bin/env python3
"""Compose a low-length reduction with the original finite classification.

Requires the previous FiniteProgress proof campaign as well as the specified
new reduction. Use --source-only to stage the theorem without launching Lake.
"""
import argparse
from pathlib import Path
import subprocess
from replay import BASE, HERE, ROOT, PREFIX, create, load


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("extra", nargs="+", type=int)
    parser.add_argument("--source-only", action="store_true")
    args = parser.parse_args()
    queue = load(HERE / "queue.csv")
    extra = [n for n in queue if n in args.extra and queue[n]["calibration"] == "no"]
    if len(extra) != len(args.extra) or ROOT != Path.cwd().resolve():
        parser.error("From the repository root, specify distinct non-pilot entries of queue.csv")
    serial = "_".join(map(str, extra))
    module = "LowComplete" + serial
    target = f"{PREFIX}.Blank.Finite.Low.After{serial}"
    create(BASE / f"{module}.lean", f"""import {PREFIX}.FiniteProgress
import {PREFIX}.LowAfter{serial}

/-!
# Combined classification after {5+len(extra)} new low-length proofs

The unrestricted equivalence is unconditional. The classification and
exception corollaries still require observations on the reduced list.
-/

namespace {target}

open Compression

theorem complete_iff :
    (∀ n, 7 ≤ n → HasPeriod (n-2) (predicted n)) ↔
    (∀ n ∈ pending, HasPeriod (n-2) (56*n-52)) :=
  Finite.finite_iff.trans reduced

theorem failure_location (n : Nat) (lo : 7 ≤ n) (fail : ¬ HasPeriod (n-2) (predicted n)) :
    n ∈ pending := by
  have h := Finite.failure_location n lo fail
  have p := ((remaining_spec n).mp (Finite.mem.mp h).1).2
  have eq : predicted n = 56*n-52 := by
    simp [Blank.pending] at p
    unfold predicted
    split
    · rename_i e; simp [e] at p
    · rfl
  have excluded (xs : List Nat) (done : ∀ i ∈ xs, HasPeriod (i-2) (56*i-52)) :
      n ∉ xs := fun hn => fail (eq.symm ▸ done n hn)
  have small : n ∈ pendingPilot :=
    List.mem_filter.mpr ⟨h, by simp [excluded _ pilot_proved]⟩
  exact List.mem_filter.mpr ⟨small, by simp [excluded _ proved]⟩

theorem verified (n : Nat) (lo : 7 ≤ n) (done : n ∉ pending) :
    HasPeriod (n-2) (predicted n) := by
  apply Classical.byContradiction
  exact fun fail => done (failure_location n lo fail)

def observations : Prop := ∀ r ∈ Ledger.readings, r.n ∈ pending → r.Recorded

theorem classification (observed : observations) (n : Nat) (lo : 7 ≤ n) :
    HasPeriod (n-2) (predicted n) := by
  by_cases a : n ∈ pending
  · have h : n ∈ outstanding := (List.mem_filter.mp (List.mem_filter.mp a).1).1
    have small := ((remaining_spec n).mp (Finite.mem.mp h).1).1.2
    apply single_row Ledger.checked n lo small
    intro r hr eq
    exact observed r hr (by rwa [eq])
  exact verified n lo a

theorem iff_exception (observed : observations) (n : Nat) (lo : 7 ≤ n) :
    ¬ StandardPath n ↔ n = 65 ∨ n = 143 ∨ n = 283 := by
  rw [standard_iff lo (classification observed n lo)]
  omega

end {target}
""")
    if not args.source_only:
        subprocess.run(["lake", "build", f"{PREFIX}.{module}"], check=True)
        subprocess.run(["lake", "env", "leanchecker", "--verbose", f"{PREFIX}.{module}"], check=True)


if __name__ == "__main__":
    main()
