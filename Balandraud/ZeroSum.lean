import Mathlib

/-!
# Zero-sum-free sets and subset sums

Zero-sum-free sets `ZSF` and the set of subset sums `sums S`.
-/

open Finset

namespace ZeroSum

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Zero-sum-free: no nonempty subset sums to `0`. -/
def ZSF (S : Finset G) : Prop := ∀ T ⊆ S, T.Nonempty → ∑ x ∈ T, x ≠ 0

/-- The set `Σ₀(S)` of all subset sums of `S` (including the empty sum `0`). -/
def sums (S : Finset G) : Finset G := S.powerset.image (fun T => ∑ x ∈ T, x)

lemma mem_sums {S : Finset G} {g : G} : g ∈ sums S ↔ ∃ T ⊆ S, ∑ x ∈ T, x = g := by
  simp [sums]

end ZeroSum
