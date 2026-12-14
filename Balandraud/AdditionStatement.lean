import Mathlib

/-!
# Balandraud's addition theorem in `ZMod p`

Let `p` be a prime and `A ⊆ ZMod p` a set with `A ∩ (-A) = ∅`: no `a ∈ A` has `-a ∈ A`, so in
particular `0 ∉ A`. Then:
1. the sums of the nonempty subsets of `A` take at least `min(p, |A|(|A|+1)/2)` values
   (`statement_nonempty`, about `nsums A`);
2. the sums of all subsets of `A`, the empty sum `0` included, take at least
   `min(p, 1 + |A|(|A|+1)/2)` values (`statement`, about `sums A`).

The second form is stronger when `0` is the sum of a nonempty subset of `A`.

Since `|A|(|A|+1)` is even, `/ 2` is exact. For `p = 2` the condition forces `A = ∅` (every
element of `ZMod 2` is its own negative), and both bounds are trivial. The bounds are sharp: for
odd `p` and `d(d+1)/2 < p`, the set `A = {1, …, d}` satisfies the condition, its nonempty subset
sums are `1, …, d(d+1)/2`, and equality holds in both forms.

Selfridge's conjecture, `Balandraud.statement` in `Balandraud/Statement.lean`, is a corollary.

## References

* É. Balandraud, *An addition theorem and maximal zero-sum free sets in ℤ/pℤ*,
  Israel J. Math. 188 (2012), 405–429, main theorem; erratum, Israel J. Math. 192 (2012),
  1009–1010.
* É. Balandraud, *Addition theorems in 𝔽_p via the polynomial method*, arXiv:1702.06419,
  Theorem 2 (the sums of the subsets with at least `α` elements, for every `α`).
-/

open Finset

namespace Balandraud.Addition

/-- `Σ*(A)`: the sums of the nonempty subsets of `A`. -/
def nsums {p : ℕ} (A : Finset (ZMod p)) : Finset (ZMod p) :=
  (A.powerset.filter (·.Nonempty)).image (fun S => ∑ x ∈ S, x)

/-- `Σ(A)`: the sums of all subsets of `A`, the empty sum `0` included. -/
def sums {p : ℕ} (A : Finset (ZMod p)) : Finset (ZMod p) :=
  A.powerset.image (fun S => ∑ x ∈ S, x)

/-- Balandraud's addition theorem for the sums of the nonempty subsets. -/
def statement_nonempty : Prop :=
  ∀ p : ℕ, p.Prime → ∀ A : Finset (ZMod p), (∀ a ∈ A, -a ∉ A) →
    min p (A.card * (A.card + 1) / 2) ≤ (nsums A).card

/-- Balandraud's addition theorem for the sums of all subsets, the empty sum included. -/
def statement : Prop :=
  ∀ p : ℕ, p.Prime → ∀ A : Finset (ZMod p), (∀ a ∈ A, -a ∉ A) →
    min p (1 + A.card * (A.card + 1) / 2) ≤ (sums A).card

end Balandraud.Addition
