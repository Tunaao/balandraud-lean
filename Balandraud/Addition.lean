import Mathlib
import Balandraud.AdditionStatement

/-!
# Balandraud's addition theorem

For a prime `p`, a set `A ⊆ ZMod p` with `A ∩ (-A) = ∅` and every `α ≤ |A|`, the sums of the
subsets of `A` with at least `α` elements take at least `min(p, |A|(|A|+1)/2 - α(α+1)/2 + 1)`
values (`card_sumsGE`; arXiv:1702.06419, Theorem 2). The case `α = 1` is `addition_nonempty`
(`statement_nonempty`) and the case `α = 0` is `addition` (`statement`); these two cases are the
main theorem of Balandraud's 2012 paper.

The proof follows the 2017 paper: the Combinatorial Nullstellensatz (Mathlib) on a grid built
from `A`, and a reverse Nullstellensatz on a model grid of integers for the key coefficient. No
coefficient is computed. With `d = |A|`, `L = ∑ X_i` and `V` a product of linear forms
`X_j ± X_i`:

* `RevCN`: a reverse Nullstellensatz (a polynomial of degree `≤ ∑ k_i` that vanishes at all
  but one point of a grid with sides `k_i + 1` has a nonzero `k`-coefficient) and the "same
  leading form" lemmas;
* `Grid`: bookkeeping, `deg V`, and decoding of grid points where `V ≠ 0`;
* `ClaimU`: on the integer model grid, the sum of the positive coordinates is at most `n`, with
  equality at exactly one point;
* `Model`: hence the key coefficient of `L^n · V` is nonzero mod `p`, for every `n < p`;
* `Main`: if the sums of the subsets of `A` with at least `α` elements took at most `n` values,
  then `(∏_c (L - c)) · L^(n - |C|) · V`, over the set `C` of values `∑ a/2 - t`, would vanish on
  a grid of points `±a/2`, `a ∈ A`, on which the Nullstellensatz forbids it. `card_sumsGE` takes
  `n = |A|(|A|+1)/2 - α(α+1)/2` when this is `< p`, and otherwise `n = p - 1` with a larger `α`.

The file has six parts (`Defs`, `RevCN`, `ClaimU`, `Grid`, `Model`, `Main`). The parts `Defs`,
`RevCN`, `ClaimU` and `Grid` generalize those of `Balandraud/Proof.lean` to every `α ≥ 0` (there
`α ≥ 1`), and `Model` and `Main` allow any number `n < p` of linear factors `L - c` (there
`n = p - 1`). The theorems `addition_nonempty` and `addition` at the end derive the two
statements.
-/

/- ## Part `Defs`: shared definitions and interface statements

The grid, the polynomials `L` and `V`, the `Prop`-valued statements through which the other
parts depend on one another, and the sets `sumsGE α A`. Positions are `i : Fin d`, 0-based.
Parameters `d α δ n : ℕ` satisfy `α < d`, `δ ≤ α` and `2n + α(α+1) + 2δ = d(d+1)` (`Params`);
`α = 0` is allowed. `n` is the number of linear factors `L - c` of the auxiliary polynomial:
`n = p - 1` when `|A|(|A|+1)/2 - α(α+1)/2 ≥ p`, and `n = |A|(|A|+1)/2 - α(α+1)/2` (with `δ = 0`)
otherwise. -/

namespace Balandraud.Addition

open Finset MvPolynomial

noncomputable section

/-- Parameter conditions, stated without ℕ-subtraction. -/
structure Params (d α δ n : ℕ) : Prop where
  lt : α < d
  le : δ ≤ α
  eq : 2 * n + α * (α + 1) + 2 * δ = d * (d + 1)

/-- The triangular number `d(d+1)/2`. -/
def tri (d : ℕ) : ℕ := d * (d + 1) / 2

/-- Lower bound `ℓ` at 0-based position `i < α`: `α + 1 - i` if `i < δ`, else `α - i`. -/
def ell (α δ i : ℕ) : ℕ := if i < δ then α + 1 - i else α - i

/-- Signed index set at 0-based position `i`: `[-d, -ℓ_i]` for `i < α`,
`[-d, -1] ∪ [1, i + 1]` for `i ≥ α`. -/
def I (d α δ i : ℕ) : Finset ℤ :=
  if i < α then Finset.Icc (-(d : ℤ)) (-(ell α δ i : ℤ))
  else Finset.Icc (-(d : ℤ)) (-1) ∪ Finset.Icc 1 ((i : ℤ) + 1)

/-- Exponent at position `i`: `|I_i| - 1`. -/
def kk (d α δ i : ℕ) : ℕ := if i < α then d - ell α δ i else d + i

/-- The exponent vector as a finitely supported function. -/
def kvec (d α δ : ℕ) : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => kk d α δ i

/-- Number of linear factors of `V`. -/
def EE (d α : ℕ) : ℕ := ∑ j : Fin d, if α ≤ j.val then 2 * j.val else j.val

/-- The extremal model point. -/
def ustar (α δ i : ℕ) : ℤ :=
  if i < α then -(ell α δ i : ℤ) else if i = α then (α : ℤ) + 1 - δ else (i : ℤ) + 1

/-- Sum of the positive entries. -/
def posSum {d : ℕ} (u : Fin d → ℤ) : ℤ := ∑ i, max (u i) 0

/-- `emb : ℤ → F` is good: odd, and injective on `[-d, d] ∖ {0}`. -/
structure Good (d : ℕ) {F : Type*} [AddGroup F] (emb : ℤ → F) : Prop where
  odd : ∀ u, emb (-u) = -emb u
  inj : ∀ u v : ℤ, u ≠ 0 → v ≠ 0 → |u| ≤ d → |v| ≤ d → emb u = emb v → u = v

section Poly

variable (d α : ℕ) (F : Type*) [CommRing F]

/-- `L = X_0 + ⋯ + X_{d-1}`. -/
def Lsum : MvPolynomial (Fin d) F := ∑ i, X i

/-- `V = ∏_{i<j} (X_j - X_i) · ∏_{i<j, α ≤ j} (X_j + X_i)` (0-based `j`). -/
def V : MvPolynomial (Fin d) F :=
  ∏ j : Fin d, ∏ i ∈ Finset.univ.filter (· < j),
    ((X j - X i) * (if α ≤ j.val then X j + X i else 1))

end Poly

/- ### Trivial facts about the definitions -/

lemma ell_pos {α δ i : ℕ} (hi : i < α) : 1 ≤ ell α δ i := by
  unfold ell; split_ifs <;> omega

lemma ell_le {α δ i : ℕ} : ell α δ i ≤ α + 1 := by
  unfold ell; split_ifs <;> omega

lemma mem_I {d α δ i : ℕ} {u : ℤ} :
    u ∈ I d α δ i ↔
      -(d : ℤ) ≤ u ∧ if i < α then u ≤ -(ell α δ i : ℤ) else (u ≠ 0 ∧ u ≤ (i : ℤ) + 1) := by
  unfold I
  split_ifs with h
  · simp [Finset.mem_Icc]
  · simp only [Finset.mem_union, Finset.mem_Icc]
    omega

lemma kvec_apply (d α δ : ℕ) (i : Fin d) : kvec d α δ i = kk d α δ i := rfl

lemma kvec_degree (d α δ : ℕ) : Finsupp.degree (kvec d α δ) = ∑ i : Fin d, kk d α δ i := by
  rw [Finsupp.degree_eq_sum]
  rfl

/-- Elements of the index sets are nonzero and of absolute value at most `d`. -/
lemma natAbs_mem_Icc {d α δ : ℕ} {i : Fin d} {u : ℤ} (hu : u ∈ I d α δ i) :
    u.natAbs ∈ Finset.Icc 1 d := by
  rw [mem_I] at hu
  have hi := i.isLt
  rw [Finset.mem_Icc]
  split_ifs at hu with h
  · have := ell_pos (α := α) (δ := δ) h
    omega
  · omega

/-- If `i ↦ |u i|` is injective on a point of the index grid, then `i ↦ (u i).natAbs` is a
bijection from the positions onto `{1, …, d}`: sums over positions reindex to sums over values. -/
lemma sum_natAbs_eq {M : Type*} [AddCommMonoid M] {d α δ : ℕ} {u : Fin d → ℤ}
    (hu : ∀ i : Fin d, u i ∈ I d α δ i) (hinj : Function.Injective (fun i => |u i|))
    (f : ℕ → M) : ∑ i, f (u i).natAbs = ∑ v ∈ Finset.Icc 1 d, f v := by
  have hinj' : Function.Injective (fun i => (u i).natAbs) := by
    intro i j h
    apply hinj
    simp only at h ⊢
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, h]
  have himg : Finset.univ.image (fun i => (u i).natAbs) = Finset.Icc 1 d := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      exact natAbs_mem_Icc (hu i)
    · rw [Finset.card_image_of_injective _ hinj']
      simp
  rw [← himg, Finset.sum_image (fun i _ j _ h => hinj' h)]

/- ### Interface statements -/

/-- **Reverse Nullstellensatz** on `Fin d`, over `ZMod p`. -/
def RevCNStmt (p d : ℕ) : Prop :=
  ∀ (B : Fin d → Finset (ZMod p)) (k : Fin d → ℕ) (Q : MvPolynomial (Fin d) (ZMod p))
    (b : Fin d → ZMod p),
    (∀ i, (B i).card = k i + 1) → Q.totalDegree ≤ ∑ i, k i → (∀ i, b i ∈ B i) →
    eval b Q ≠ 0 → (∀ x : Fin d → ZMod p, (∀ i, x i ∈ B i) → x ≠ b → eval x Q = 0) →
    Q.coeff (Finsupp.equivFunOnFinite.symm k) ≠ 0

/-- **Same leading form**: degree bound and coefficient identity. -/
def LeadFormStmt (p d : ℕ) : Prop :=
  ∀ (c : ZMod p) (N : ℕ) (W : MvPolynomial (Fin d) (ZMod p)) (k : Fin d →₀ ℕ), 1 ≤ N →
    (((Lsum d (ZMod p) - C c) ^ N - 1) * W).totalDegree ≤ N + W.totalDegree ∧
    (W.totalDegree + N ≤ k.degree →
      (((Lsum d (ZMod p) - C c) ^ N - 1) * W).coeff k = (Lsum d (ZMod p) ^ N * W).coeff k)

/-- **Claim U**: pure `ℤ` combinatorics, plus admissibility of `u*`. -/
def ClaimUStmt (d α δ n : ℕ) : Prop :=
  (∀ u : Fin d → ℤ, (∀ i : Fin d, u i ∈ I d α δ i) → Function.Injective (fun i => |u i|) →
    posSum u ≤ n ∧ (posSum u = n → u = fun i : Fin d => ustar α δ i) ∧
    ∑ i, u i + (tri d : ℤ) = 2 * posSum u) ∧
  (∀ i : Fin d, ustar α δ i ∈ I d α δ i) ∧
  Function.Injective (fun i : Fin d => |ustar α δ i|) ∧
  posSum (fun i : Fin d => ustar α δ i) = n

/-- **Bookkeeping**: `∑ k_i = n + E` and `deg V ≤ E`. -/
def BookStmt (p d α δ n : ℕ) : Prop :=
  ∑ i : Fin d, kk d α δ i = n + EE d α ∧ (V d α (ZMod p)).totalDegree ≤ EE d α

/-- **Decoding** for a good embedding into `ZMod p`: grid cardinalities, decoding of grid
points where `V ≠ 0`, and the converse. -/
def DecodeStmt (p d α δ : ℕ) : Prop :=
  ∀ emb : ℤ → ZMod p, Good d emb →
    (∀ i : Fin d, ((I d α δ i).image emb).card = kk d α δ i + 1) ∧
    (∀ x : Fin d → ZMod p, (∀ i : Fin d, x i ∈ (I d α δ i).image emb) →
      eval x (V d α (ZMod p)) ≠ 0 →
      ∃ u : Fin d → ℤ, (∀ i : Fin d, u i ∈ I d α δ i) ∧ (∀ i, x i = emb (u i)) ∧
        Function.Injective (fun i => |u i|)) ∧
    (∀ u : Fin d → ℤ, (∀ i : Fin d, u i ∈ I d α δ i) → Function.Injective (fun i => |u i|) →
      eval (fun i => emb (u i)) (V d α (ZMod p)) ≠ 0)

/-- **Key coefficient**: `coeff_k (L^n · V) ≠ 0`, for a general number `n` of linear factors. -/
def KeyCoeffStmt (p d α δ n : ℕ) : Prop :=
  (Lsum d (ZMod p) ^ n * V d α (ZMod p)).coeff (kvec d α δ) ≠ 0

/-- `Σ_α(A)`: the sums of the subsets of `A` with at least `α` elements. -/
def sumsGE {p : ℕ} (α : ℕ) (A : Finset (ZMod p)) : Finset (ZMod p) :=
  (A.powerset.filter (fun S => α ≤ S.card)).image (fun S => ∑ x ∈ S, x)

end

end Balandraud.Addition

/- ## Part `RevCN`: reverse Nullstellensatz and same leading form

* The grid polynomial `gridPoly B b = ∏ i, ∏ c ∈ B i \ {b i}, (X i - C c)`: its top coefficient,
  its degree and its values on the grid.
* `revCN`: the reverse Combinatorial Nullstellensatz, from Mathlib's
  `MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero`.
* `leadForm`: `((L - c)^N - 1) * W` and `L^N * W` have the same coefficients in degree
  `≥ N + deg W`; `leadProd` is the same for `(∏ j ∈ s, (L - c j)) * W` and `L^|s| * W`.

The helper lemmas are stated over an arbitrary commutative ring / field and index type. -/

namespace Balandraud.Addition

open Finset MvPolynomial

/- ### Bridges between `totalDegree`, `Finsupp.sum` and `Finsupp.degree` -/

section Bridge

variable {σ : Type*} {R : Type*} [CommRing R]

/-- A coefficient above the total degree vanishes (`Finsupp.degree` form). -/
lemma coeff_eq_zero_of_totalDegree_lt_degree {f : MvPolynomial σ R} {m : σ →₀ ℕ}
    (h : f.totalDegree < m.degree) : coeff m f = 0 :=
  coeff_eq_zero_of_totalDegree_lt h

/-- A nonzero coefficient bounds the total degree from below (`Finsupp.degree` form). -/
lemma degree_le_totalDegree_of_coeff_ne_zero {f : MvPolynomial σ R} {m : σ →₀ ℕ}
    (h : coeff m f ≠ 0) : m.degree ≤ f.totalDegree :=
  le_totalDegree (mem_support_iff.2 h)

end Bridge

/- ### Products of linear factors `X (v j) - C (c j)` -/

section LinearFactors

variable {σ : Type*} {R : Type*} [CommRing R] [Nontrivial R]

lemma totalDegree_prod_X_sub_C_le {ι : Type*} (s : Finset ι) (v : ι → σ) (c : ι → R) :
    (∏ j ∈ s, (X (v j) - C (c j))).totalDegree ≤ s.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ j ∈ s, (X (v j) - C (c j) : MvPolynomial σ R).totalDegree
      ≤ ∑ _j ∈ s, 1 :=
        Finset.sum_le_sum fun j _ => (totalDegree_sub_C_le _ _).trans (totalDegree_X _).le
    _ = s.card := by simp

lemma coeff_prod_X_sub_C {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → σ) (c : ι → R) :
    coeff (∑ j ∈ s, Finsupp.single (v j) (1 : ℕ)) (∏ j ∈ s, (X (v j) - C (c j))) = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdeg : Finsupp.degree (Finsupp.single (v a) (1 : ℕ) + ∑ j ∈ s, Finsupp.single (v j) 1)
        = 1 + s.card := by
      simp [map_add, map_sum, Finsupp.degree_single]
    rw [Finset.sum_insert ha, Finset.prod_insert ha, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul,
      ih, coeff_eq_zero_of_totalDegree_lt_degree, mul_zero, sub_zero]
    refine (totalDegree_prod_X_sub_C_le s v c).trans_lt ?_
    rw [hdeg]
    omega

end LinearFactors

/- ### The grid polynomial -/

section Grid

variable {σ : Type*} [Fintype σ] {F : Type*} [Field F] [DecidableEq F]

/-- `∏ i, ∏ c ∈ B i \ {b i}, (X i - C c)`, written as one product over a sigma finset. -/
noncomputable def gridPoly (B : σ → Finset F) (b : σ → F) : MvPolynomial σ F :=
  ∏ x ∈ (Finset.univ : Finset σ).sigma (fun i => (B i).erase (b i)), (X x.1 - C x.2)

lemma gridPoly_coeff [DecidableEq σ] (B : σ → Finset F) (b : σ → F) (k : σ → ℕ)
    (hB : ∀ i, (B i).card = k i + 1) (hb : ∀ i, b i ∈ B i) :
    coeff (Finsupp.equivFunOnFinite.symm k) (gridPoly B b) = 1 := by
  have hexp : (∑ x ∈ (Finset.univ : Finset σ).sigma (fun i => (B i).erase (b i)),
      Finsupp.single x.1 (1 : ℕ)) = Finsupp.equivFunOnFinite.symm k := by
    ext j
    rw [Finsupp.finsetSum_apply, Finset.sum_sigma, Finset.sum_eq_single j]
    · show ∑ _c ∈ (B j).erase (b j), (Finsupp.single j (1 : ℕ)) j = k j
      rw [Finset.sum_const, Finsupp.single_eq_same, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (hb j), hB j, Nat.add_sub_cancel]
    · intro i _ hij
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [hij]
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [← hexp]
  exact coeff_prod_X_sub_C (ι := Σ _ : σ, F) _ (fun x => x.1) (fun x => x.2)

lemma gridPoly_totalDegree (B : σ → Finset F) (b : σ → F) (k : σ → ℕ)
    (hB : ∀ i, (B i).card = k i + 1) (hb : ∀ i, b i ∈ B i) :
    (gridPoly B b).totalDegree ≤ ∑ i, k i := by
  refine (totalDegree_prod_X_sub_C_le (ι := Σ _ : σ, F) _ (fun x => x.1) (fun x => x.2)).trans_eq ?_
  rw [Finset.card_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_erase_of_mem (hb i), hB i, Nat.add_sub_cancel]

lemma gridPoly_eval_self (B : σ → Finset F) (b : σ → F) : eval b (gridPoly B b) ≠ 0 := by
  rw [gridPoly, _root_.map_prod]
  refine Finset.prod_ne_zero_iff.2 fun x hx => ?_
  rw [Finset.mem_sigma, Finset.mem_erase] at hx
  simpa [sub_eq_zero] using hx.2.1.symm

lemma gridPoly_eval_of_ne (B : σ → Finset F) (b : σ → F) {x : σ → F} (hx : ∀ i, x i ∈ B i)
    (hne : x ≠ b) : eval x (gridPoly B b) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  rw [gridPoly, _root_.map_prod]
  refine Finset.prod_eq_zero (i := (⟨i, x i⟩ : Σ _ : σ, F)) ?_ ?_
  · exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_erase.2 ⟨hi, hx i⟩⟩
  · simp

/-- **Reverse Combinatorial Nullstellensatz** over any field and finite index type. -/
theorem revCN_field [DecidableEq σ] (B : σ → Finset F) (k : σ → ℕ) (Q : MvPolynomial σ F) (b : σ → F)
    (hB : ∀ i, (B i).card = k i + 1) (hQ : Q.totalDegree ≤ ∑ i, k i) (hb : ∀ i, b i ∈ B i)
    (hQb : eval b Q ≠ 0) (hvan : ∀ x : σ → F, (∀ i, x i ∈ B i) → x ≠ b → eval x Q = 0) :
    Q.coeff (Finsupp.equivFunOnFinite.symm k) ≠ 0 := by
  intro hcoeff
  have hkdeg : (Finsupp.equivFunOnFinite.symm k).degree = ∑ i, k i := by
    rw [Finsupp.degree_eq_sum]
    rfl
  obtain ⟨R, hR⟩ : ∃ R : MvPolynomial σ F,
      R = C (eval b (gridPoly B b)) * Q - C (eval b Q) * gridPoly B b := ⟨_, rfl⟩
  have hRcoeff : coeff (Finsupp.equivFunOnFinite.symm k) R ≠ 0 := by
    rw [hR, coeff_sub, coeff_C_mul, coeff_C_mul, hcoeff, gridPoly_coeff B b k hB hb, mul_zero,
      zero_sub, mul_one]
    exact neg_ne_zero.2 hQb
  have hRdeg : R.totalDegree = (Finsupp.equivFunOnFinite.symm k).degree := by
    apply le_antisymm
    · rw [hkdeg, hR]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        exact hQ
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        exact gridPoly_totalDegree B b k hB hb
    · exact degree_le_totalDegree_of_coeff_ne_zero hRcoeff
  obtain ⟨s, hs, hne⟩ := combinatorial_nullstellensatz_exists_eval_nonzero R
    (Finsupp.equivFunOnFinite.symm k) hRcoeff hRdeg B (fun i => by
      show k i < _
      rw [hB i]
      exact Nat.lt_succ_self _)
  apply hne
  by_cases hsb : s = b
  · rw [hsb, hR]
    simp only [map_sub, map_mul, eval_C]
    ring
  · rw [hR]
    simp only [map_sub, map_mul, eval_C, hvan s hs hsb, gridPoly_eval_of_ne B b hs hsb, mul_zero,
      sub_zero]

end Grid

/- ### Same leading form -/

section LeadForm

variable {σ : Type*} {R : Type*} [CommRing R]

/-- `(L - c)^(N+1) - L^(N+1)` has total degree at most `N` when `L` has total degree at most `1`. -/
lemma totalDegree_sub_C_pow_sub_pow_le {L : MvPolynomial σ R} (hL : L.totalDegree ≤ 1) (c : R)
    (N : ℕ) : ((L - C c) ^ (N + 1) - L ^ (N + 1)).totalDegree ≤ N := by
  induction N with
  | zero =>
    rw [show (L - C c) ^ (0 + 1) - L ^ (0 + 1) = C (-c) by rw [map_neg]; ring, totalDegree_C]
  | succ N ih =>
    have h : (L - C c) ^ (N + 1 + 1) - L ^ (N + 1 + 1) =
        (L - C c) * ((L - C c) ^ (N + 1) - L ^ (N + 1)) - C c * L ^ (N + 1) := by ring
    rw [h]
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := totalDegree_sub_C_le L c
      omega
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_pow _ _).trans ?_
      calc (N + 1) * L.totalDegree ≤ (N + 1) * 1 := Nat.mul_le_mul_left _ hL
        _ = N + 1 := mul_one _

/-- **Same leading form** for any polynomial `L` of total degree at most `1`. -/
theorem leadForm_aux {L : MvPolynomial σ R} (hL : L.totalDegree ≤ 1) (c : R) (N : ℕ)
    (W : MvPolynomial σ R) (k : σ →₀ ℕ) (hN : 1 ≤ N) :
    (((L - C c) ^ N - 1) * W).totalDegree ≤ N + W.totalDegree ∧
    (W.totalDegree + N ≤ k.degree →
      (((L - C c) ^ N - 1) * W).coeff k = (L ^ N * W).coeff k) := by
  constructor
  · refine (totalDegree_mul _ _).trans (Nat.add_le_add_right ?_ _)
    refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine (totalDegree_pow _ _).trans ?_
    have := totalDegree_sub_C_le L c
    calc N * (L - C c).totalDegree ≤ N * 1 := Nat.mul_le_mul_left _ (this.trans hL)
      _ = N := mul_one _
  · intro hk
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have hD := totalDegree_sub_C_pow_sub_pow_le hL c M
    have hdiff : ((L - C c) ^ (M + 1) - 1) * W - L ^ (M + 1) * W =
        (((L - C c) ^ (M + 1) - L ^ (M + 1)) - 1) * W := by ring
    have hdeg : (((L - C c) ^ (M + 1) - 1) * W - L ^ (M + 1) * W).totalDegree < k.degree := by
      rw [hdiff]
      refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
      have h1 : (((L - C c) ^ (M + 1) - L ^ (M + 1)) - 1).totalDegree ≤ M :=
        (totalDegree_sub _ _).trans (max_le hD (by simp))
      omega
    have h0 := coeff_eq_zero_of_totalDegree_lt_degree hdeg
    rw [coeff_sub, sub_eq_zero] at h0
    exact h0

lemma Lsum_totalDegree_le (d : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    (Lsum d R).totalDegree ≤ 1 := by
  unfold Lsum
  exact totalDegree_finsetSum_le fun i _ => (totalDegree_X i).le

/-- A product of `|s|` factors `L - c j` has total degree at most `|s|`. -/
lemma totalDegree_prod_sub_C_le {ι : Type*} {L : MvPolynomial σ R} (hL : L.totalDegree ≤ 1)
    (s : Finset ι) (c : ι → R) : (∏ j ∈ s, (L - C (c j))).totalDegree ≤ s.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ j ∈ s, (L - C (c j) : MvPolynomial σ R).totalDegree ≤ ∑ _j ∈ s, 1 :=
        Finset.sum_le_sum fun j _ => (totalDegree_sub_C_le _ _).trans hL
    _ = s.card := by simp

/-- **Same leading form, product version**: `(∏ j ∈ s, (L - c j)) * W` and `L ^ |s| * W` have the same
coefficients in degree `≥ |s| + deg W`. -/
theorem leadProd {ι : Type*} {L : MvPolynomial σ R} (hL : L.totalDegree ≤ 1) (c : ι → R)
    (s : Finset ι) : ∀ (W : MvPolynomial σ R) (k : σ →₀ ℕ), W.totalDegree + s.card ≤ k.degree →
      ((∏ j ∈ s, (L - C (c j))) * W).coeff k = (L ^ s.card * W).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro W k _
    simp
  | insert a s ha ih =>
    intro W k hk
    rw [Finset.card_insert_of_notMem ha] at hk ⊢
    rw [Finset.prod_insert ha]
    have h1 : ((L - C (c a)) * ∏ j ∈ s, (L - C (c j))) * W =
        (∏ j ∈ s, (L - C (c j))) * (L * W) - C (c a) * ((∏ j ∈ s, (L - C (c j))) * W) := by ring
    have hdeg : ((∏ j ∈ s, (L - C (c j))) * W).totalDegree < k.degree := by
      refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
      have := totalDegree_prod_sub_C_le hL s c
      omega
    have hLW : (L * W).totalDegree + s.card ≤ k.degree := by
      have := totalDegree_mul L W
      omega
    rw [h1, coeff_sub, coeff_C_mul, coeff_eq_zero_of_totalDegree_lt_degree hdeg, mul_zero, sub_zero,
      ih (L * W) k hLW]
    congr 1
    ring

end LeadForm

/- ### The two interface theorems -/

theorem revCN (p d : ℕ) [Fact p.Prime] : RevCNStmt p d := by
  intro B k Q b hB hQ hb hQb hvan
  exact revCN_field B k Q b hB hQ hb hQb hvan

theorem leadForm (p d : ℕ) [Fact p.Prime] : LeadFormStmt p d := by
  intro c N W k hN
  exact leadForm_aux (Lsum_totalDegree_le d (ZMod p)) c N W k hN

end Balandraud.Addition

/- ## Part `ClaimU`: uniqueness of the extremal model point

Pure `ℤ` / `Finset` combinatorics on the signed index grid `I d α δ i`. For a grid point `u`
whose absolute values are pairwise distinct (hence a permutation of `1..d`):
(a) `posSum u ≤ n`; (b) equality holds only at `u = ustar`; (c) `∑ u i + tri d = 2 * posSum u`.
`ustar` is itself such a point, with `posSum ustar = n`. -/

namespace Balandraud.Addition
open Finset

/- ### Closed forms -/

private lemma two_tri (d : ℕ) : 2 * tri d = d * (d + 1) := by
  unfold tri
  exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self d)

private lemma sum_Icc_cast (d : ℕ) : 2 * ∑ v ∈ Icc 1 d, (v : ℤ) = (d : ℤ) * (d + 1) := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast
    ring

private lemma sum_g_range (α : ℕ) : ∀ d, α ≤ d →
    2 * ∑ i ∈ range d, (if α ≤ i then (i : ℤ) + 1 else 0) + (α : ℤ) * (α + 1)
      = (d : ℤ) * (d + 1) := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    have h0 : ∑ i ∈ range α, (if α ≤ i then (i : ℤ) + 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => if_neg (by have := mem_range.1 hi; omega)
    rw [h0]
    ring
  | succ k hk ih =>
    rw [sum_range_succ, if_pos hk]
    push_cast
    linear_combination ih

private lemma sum_g {d α : ℕ} (hαd : α ≤ d) :
    2 * ∑ i : Fin d, (if α ≤ (i : ℕ) then ((i : ℕ) : ℤ) + 1 else 0) + (α : ℤ) * (α + 1)
      = (d : ℤ) * (d + 1) := by
  rw [show (∑ i : Fin d, (if α ≤ (i : ℕ) then ((i : ℕ) : ℤ) + 1 else 0))
      = ∑ i ∈ range d, (if α ≤ i then (i : ℤ) + 1 else 0) from
    Fin.sum_univ_eq_sum_range (fun i : ℕ => if α ≤ i then (i : ℤ) + 1 else 0) d]
  exact sum_g_range α d hαd

private lemma ell_cast {α δ i : ℕ} (hi : i < α) :
    (ell α δ i : ℤ) = (α : ℤ) - i + (if i < δ then 1 else 0) := by
  unfold ell
  split_ifs <;> omega

private lemma sum_ell_range (α δ : ℕ) : ∀ k, k ≤ α →
    2 * ∑ i ∈ range k, (ell α δ i : ℤ)
      = 2 * (k : ℤ) * α - (k : ℤ) * (k - 1) + 2 * ((min k δ : ℕ) : ℤ) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hm : ((min (k + 1) δ : ℕ) : ℤ) = ((min k δ : ℕ) : ℤ) + (if k < δ then 1 else 0) := by
      split_ifs <;> omega
    rw [sum_range_succ, mul_add, ih (by omega), ell_cast (by omega), hm]
    push_cast
    ring

private lemma sum_ell {d α δ : ℕ} (h : δ ≤ α) (hαd : α ≤ d) :
    2 * ∑ i : Fin d, (if (i : ℕ) < α then (ell α δ i : ℤ) else 0)
      = (α : ℤ) * (α + 1) + 2 * δ := by
  rw [show (∑ i : Fin d, (if (i : ℕ) < α then (ell α δ i : ℤ) else 0))
      = ∑ i ∈ range d, (if i < α then (ell α δ i : ℤ) else 0) from
    Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < α then (ell α δ i : ℤ) else 0) d]
  have h1 : ∑ i ∈ range d, (if i < α then (ell α δ i : ℤ) else 0)
      = ∑ i ∈ range α, (ell α δ i : ℤ) := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [h1, sum_ell_range α δ α le_rfl, min_eq_right h]
  ring

/- ### Facts about grid points -/

private lemma mem_I_facts {d α δ : ℕ} {i : Fin d} {x : ℤ} (hx : x ∈ I d α δ i) :
    x ≠ 0 ∧ -(d : ℤ) ≤ x ∧ x ≤ ((i : ℕ) : ℤ) + 1 ∧
      ((i : ℕ) < α → x ≤ -(ell α δ i : ℤ)) := by
  rw [mem_I] at hx
  obtain ⟨h1, h2⟩ := hx
  by_cases hi : (i : ℕ) < α
  · rw [if_pos hi] at h2
    have := ell_pos (α := α) (δ := δ) hi
    exact ⟨by omega, h1, by omega, fun _ => h2⟩
  · rw [if_neg hi] at h2
    exact ⟨h2.1, h1, h2.2, fun h => absurd h hi⟩

private lemma sum_natAbs_tri {d α δ : ℕ} {u : Fin d → ℤ}
    (hu : ∀ i : Fin d, u i ∈ I d α δ i) (hinj : Function.Injective (fun i => |u i|)) :
    2 * ∑ i, ((u i).natAbs : ℤ) = (d : ℤ) * (d + 1) := by
  have h : ∑ i, ((u i).natAbs : ℤ) = ∑ v ∈ Icc 1 d, (v : ℤ) :=
    sum_natAbs_eq hu hinj (fun v => (v : ℤ))
  rw [h]
  exact sum_Icc_cast d

/-- Claim U (c): `∑ u i + tri d = 2 * posSum u`. -/
private lemma partC {d α δ : ℕ} {u : Fin d → ℤ}
    (hu : ∀ i : Fin d, u i ∈ I d α δ i) (hinj : Function.Injective (fun i => |u i|)) :
    ∑ i, u i + (tri d : ℤ) = 2 * posSum u := by
  have h1 := sum_natAbs_tri hu hinj
  have h2 : (2 : ℤ) * (tri d : ℤ) = (d : ℤ) * (d + 1) := by exact_mod_cast two_tri d
  have h3 : 2 * posSum u = ∑ i, u i + ∑ i, ((u i).natAbs : ℤ) := by
    show 2 * ∑ i, max (u i) 0 = ∑ i, u i + ∑ i, ((u i).natAbs : ℤ)
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    omega
  linarith

/-- Claim U (a), and the first half of (b): at equality all positions `≥ α` are positive and all
positions `< α` sit at their upper end `-ℓ_i`. -/
private lemma partAB {d α δ n : ℕ} (h : Params d α δ n) {u : Fin d → ℤ}
    (hu : ∀ i : Fin d, u i ∈ I d α δ i) (hinj : Function.Injective (fun i => |u i|)) :
    posSum u ≤ n ∧ (posSum u = n →
      (∀ i : Fin d, α ≤ (i : ℕ) → 0 < u i) ∧
      ∀ i : Fin d, (i : ℕ) < α → u i = -(ell α δ i : ℤ)) := by
  have hT := sum_natAbs_tri hu hinj
  have hL := sum_ell (d := d) h.le h.lt.le
  have hn : (2 : ℤ) * n + (α : ℤ) * (α + 1) + 2 * δ = (d : ℤ) * (d + 1) := by
    exact_mod_cast h.eq
  have hpt : ∀ i ∈ (univ : Finset (Fin d)), max (u i) 0
      ≤ ((u i).natAbs : ℤ) - (if (i : ℕ) < α then (ell α δ i : ℤ) else 0) := by
    intro i _
    obtain ⟨_, _, _, h4⟩ := mem_I_facts (hu i)
    split_ifs with hi
    · have := h4 hi
      omega
    · omega
  have hsum : ∑ i : Fin d,
      (((u i).natAbs : ℤ) - (if (i : ℕ) < α then (ell α δ i : ℤ) else 0)) = n := by
    rw [sum_sub_distrib]
    linarith
  have hle : ∑ i, max (u i) 0 ≤ (n : ℤ) := (sum_le_sum hpt).trans hsum.le
  refine ⟨hle, fun he => ?_⟩
  have heq : ∑ i, max (u i) 0 = ∑ i : Fin d,
      (((u i).natAbs : ℤ) - (if (i : ℕ) < α then (ell α δ i : ℤ) else 0)) := by
    rw [hsum]
    exact he
  have hall := (sum_eq_sum_iff_of_le hpt).1 heq
  constructor
  · intro i hi
    have key : max (u i) 0
        = ((u i).natAbs : ℤ) - (if (i : ℕ) < α then (ell α δ i : ℤ) else 0) :=
      hall i (mem_univ i)
    rw [if_neg (by omega)] at key
    obtain ⟨h0, _⟩ := mem_I_facts (hu i)
    omega
  · intro i hi
    have key : max (u i) 0
        = ((u i).natAbs : ℤ) - (if (i : ℕ) < α then (ell α δ i : ℤ) else 0) :=
      hall i (mem_univ i)
    rw [if_pos hi] at key
    obtain ⟨_, _, _, h4⟩ := mem_I_facts (hu i)
    have := h4 hi
    omega

/- ### The extremal point -/

private lemma ustar_low {α δ i : ℕ} (h : i < α) : ustar α δ i = -(ell α δ i : ℤ) := by
  unfold ustar
  rw [if_pos h]

private lemma ustar_mid (α δ : ℕ) : ustar α δ α = (α : ℤ) + 1 - δ := by
  unfold ustar
  rw [if_neg (lt_irrefl _), if_pos rfl]

private lemma ustar_high {α δ i : ℕ} (h : α < i) : ustar α δ i = (i : ℤ) + 1 := by
  unfold ustar
  rw [if_neg (by omega), if_neg (by omega)]

/-- Key fact: every value in `[1, α + 1]` other than `α + 1 - δ` is some `ℓ_j`, `j < α`. -/
private lemma exists_ell_eq {α δ : ℕ} (hδ : δ ≤ α) {v : ℤ} (h1 : 1 ≤ v) (h2 : v ≤ (α : ℤ) + 1)
    (hne : v ≠ (α : ℤ) + 1 - δ) : ∃ j, j < α ∧ (ell α δ j : ℤ) = v := by
  obtain ⟨w, rfl⟩ : ∃ w : ℕ, v = w := ⟨v.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  by_cases hw : w + δ ≤ α
  · refine ⟨α - w, by omega, ?_⟩
    unfold ell
    split_ifs <;> omega
  · refine ⟨α + 1 - w, by omega, ?_⟩
    unfold ell
    split_ifs <;> omega

/-- Claim U, second half of (b): the positions `≥ α` are forced, by strong induction on the
position. -/
private lemma uniq_high {d α δ : ℕ} (hαd : α < d) (hδ : δ ≤ α) {u : Fin d → ℤ}
    (hu : ∀ i : Fin d, u i ∈ I d α δ i)
    (hinj : ∀ i j : Fin d, (u i).natAbs = (u j).natAbs → i = j)
    (hpos : ∀ i : Fin d, α ≤ (i : ℕ) → 0 < u i)
    (hlow : ∀ i : Fin d, (i : ℕ) < α → u i = -(ell α δ i : ℤ)) :
    ∀ k, ∀ i : Fin d, (i : ℕ) = k → α ≤ k → u i = ustar α δ i := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hik hk
    subst hik
    have hv := hpos i hk
    obtain ⟨_, _, hle, _⟩ := mem_I_facts (hu i)
    have hkey : u i ≤ (α : ℤ) + 1 → u i = (α : ℤ) + 1 - δ := by
      intro h2
      by_contra hne
      obtain ⟨j, hj, hjv⟩ := exists_ell_eq hδ (by omega) h2 hne
      have hjd : j < d := by omega
      have hj' : u ⟨j, hjd⟩ = -(ell α δ j : ℤ) := hlow ⟨j, hjd⟩ hj
      have hij : (⟨j, hjd⟩ : Fin d) = i := hinj _ _ (by rw [hj']; omega)
      have hji : j = (i : ℕ) := congrArg Fin.val hij
      omega
    rcases Nat.eq_or_lt_of_le hk with hkα | hkα
    · rw [← hkα, ustar_mid]
      exact hkey (by omega)
    · have hα : u ⟨α, hαd⟩ = (α : ℤ) + 1 - δ :=
        (ih α hkα ⟨α, hαd⟩ rfl le_rfl).trans (ustar_mid α δ)
      have hne : u i ≠ (α : ℤ) + 1 - δ := by
        intro he
        have hiα : i = ⟨α, hαd⟩ := hinj _ _ (by rw [he, hα])
        have hiα' : (i : ℕ) = α := congrArg Fin.val hiα
        omega
      have hge : (α : ℤ) + 2 ≤ u i := by
        by_contra hlt
        exact hne (hkey (by omega))
      have hi1 : u i = ((i : ℕ) : ℤ) + 1 := by
        by_contra hne2
        obtain ⟨w, hw⟩ : ∃ w : ℕ, u i = (w : ℤ) + 1 :=
          ⟨(u i - 1).toNat, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
        have hwk : w < (i : ℕ) := by omega
        have hwα : α < w := by omega
        have hwd : w < d := by have := i.isLt; omega
        have hw' : u ⟨w, hwd⟩ = (w : ℤ) + 1 :=
          (ih w hwk ⟨w, hwd⟩ rfl (by omega)).trans (ustar_high hwα)
        have hiw : i = ⟨w, hwd⟩ := hinj _ _ (by rw [hw, hw'])
        have hiw' : (i : ℕ) = w := congrArg Fin.val hiw
        omega
      rw [ustar_high hkα]
      exact hi1

private lemma ustar_mem {d α δ n : ℕ} (h : Params d α δ n) (i : Fin d) :
    ustar α δ i ∈ I d α δ i := by
  rw [mem_I]
  have h1 := h.lt
  have h2 := h.le
  have h3 := i.isLt
  have h4 := ell_le (α := α) (δ := δ) (i := i)
  unfold ustar
  split_ifs <;> omega

private lemma ustar_inj {d α δ n : ℕ} (h : Params d α δ n) :
    Function.Injective (fun i : Fin d => |ustar α δ i|) := by
  intro i j hij
  have h2 := h.le
  simp only [abs_eq_abs] at hij
  apply Fin.ext
  unfold ustar ell at hij
  split_ifs at hij <;> omega

private lemma posSum_ustar {d α δ n : ℕ} (h : Params d α δ n) :
    posSum (fun i : Fin d => ustar α δ i) = n := by
  have hm := sum_g (d := d) (α := α) h.lt.le
  have hn : (2 : ℤ) * n + (α : ℤ) * (α + 1) + 2 * δ = (d : ℤ) * (d + 1) := by
    exact_mod_cast h.eq
  have hδ : ∑ i : Fin d, (if (i : ℕ) = α then (δ : ℤ) else 0) = δ := by
    rw [show (∑ i : Fin d, (if (i : ℕ) = α then (δ : ℤ) else 0))
        = ∑ i ∈ range d, (if i = α then (δ : ℤ) else 0) from
      Fin.sum_univ_eq_sum_range (fun i : ℕ => if i = α then (δ : ℤ) else 0) d]
    rw [sum_ite_eq', if_pos (mem_range.2 h.lt)]
  have hpt : ∀ i : Fin d, max (ustar α δ i) 0
      = (if α ≤ (i : ℕ) then ((i : ℕ) : ℤ) + 1 else 0)
        - (if (i : ℕ) = α then (δ : ℤ) else 0) := by
    intro i
    have h2 := h.le
    unfold ustar
    split_ifs <;> omega
  have hs : ∑ i : Fin d, max (ustar α δ i) 0
      = ∑ i : Fin d, ((if α ≤ (i : ℕ) then ((i : ℕ) : ℤ) + 1 else 0)
        - (if (i : ℕ) = α then (δ : ℤ) else 0)) :=
    sum_congr rfl fun i _ => hpt i
  show ∑ i : Fin d, max (ustar α δ i) 0 = (n : ℤ)
  rw [hs, sum_sub_distrib, hδ]
  linarith

/- ### Claim U -/

theorem claimU {d α δ n : ℕ} (h : Params d α δ n) : ClaimUStmt d α δ n := by
  unfold ClaimUStmt
  refine ⟨fun u hu hinj => ?_, ustar_mem h, ustar_inj h, posSum_ustar h⟩
  obtain ⟨hle, hb⟩ := partAB h hu hinj
  refine ⟨hle, fun he => ?_, partC hu hinj⟩
  obtain ⟨hpos, hlow⟩ := hb he
  have hinj' : ∀ i j : Fin d, (u i).natAbs = (u j).natAbs → i = j := by
    intro i j hij
    have habs : |u i| = |u j| := by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, hij]
    exact hinj habs
  funext i
  show u i = ustar α δ i
  by_cases hi : (i : ℕ) < α
  · rw [hlow i hi, ustar_low hi]
  · exact uniq_high h.lt h.le hu hinj' hpos hlow i i rfl (by omega)

end Balandraud.Addition

/- ## Part `Grid`: bookkeeping, degree of `V`, decoding

`book`: `∑ k_i = n + E` and `deg V ≤ E`. `decode`: for a good embedding, the grids `emb '' I_i`
have `k_i + 1` elements, grid points where `V` does not vanish decode to integer vectors with
injective absolute values, and conversely. -/

namespace Balandraud.Addition

open Finset MvPolynomial

/- ### Bookkeeping sums -/

/-- `2 * ∑_{i<m} i + m = m²`. -/
private lemma two_sum_range_id (m : ℕ) : 2 * ∑ i ∈ range m, i + m = m * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    nlinarith [ih]

/-- Doubled closed form of `∑_{i<m} ℓ_i` for `m ≤ α`. -/
private lemma two_sum_ell (α δ : ℕ) :
    ∀ m, m ≤ α → 2 * ∑ i ∈ range m, ell α δ i + m * m = m * (2 * α + 1) + 2 * min m δ := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    rw [Finset.sum_range_succ]
    have he : ell α δ m + m = α + (if m < δ then 1 else 0) := by
      unfold ell; split_ifs <;> omega
    have hmin : min (m + 1) δ = min m δ + (if m < δ then 1 else 0) := by
      split_ifs <;> omega
    split_ifs at he hmin <;> nlinarith [ih', he, hmin]

/-- Pointwise bookkeeping identity. -/
private lemma kk_pointwise {d α δ : ℕ} (hα : α < d) (i : ℕ) :
    kk d α δ i + (if i < α then ell α δ i else 0) + i =
      d + (if α ≤ i then 2 * i else i) := by
  have hl := ell_le (α := α) (δ := δ) (i := i)
  unfold kk
  split_ifs <;> omega

private lemma sum_kk {d α δ n : ℕ} (h : Params d α δ n) :
    ∑ i : Fin d, kk d α δ i = n + EE d α := by
  unfold EE
  rw [Fin.sum_univ_eq_sum_range (fun i => kk d α δ i) d,
    Fin.sum_univ_eq_sum_range (fun i => if α ≤ i then 2 * i else i) d]
  have h1 : ∑ i ∈ range d, kk d α δ i + ∑ i ∈ range d, (if i < α then ell α δ i else 0)
      + ∑ i ∈ range d, i = d * d + ∑ i ∈ range d, (if α ≤ i then 2 * i else i) := by
    have := Finset.sum_congr (s₁ := range d) rfl (fun i _ => kk_pointwise (δ := δ) h.lt i)
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
      using this
  have h2 : ∑ i ∈ range d, (if i < α then ell α δ i else 0) = ∑ i ∈ range α, ell α δ i := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    have := h.lt
    omega
  have h3 := two_sum_ell α δ α le_rfl
  rw [min_eq_right h.le] at h3
  have h4 := two_sum_range_id d
  have h5 := h.eq
  nlinarith [h1, h2, h3, h4, h5]

/- ### Degree of `V` -/

private lemma totalDegree_V_le (p : ℕ) [Fact p.Prime] (d α : ℕ) :
    (V d α (ZMod p)).totalDegree ≤ EE d α := by
  unfold V EE
  refine (totalDegree_finsetProd _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  refine (totalDegree_finsetProd _ _).trans ?_
  have hcard : (Finset.univ.filter (· < j)).card = j.val := by
    rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]
  have hfac : ∀ i : Fin d,
      ((X j - X i : MvPolynomial (Fin d) (ZMod p)) *
        (if α ≤ j.val then X j + X i else 1)).totalDegree ≤ if α ≤ j.val then 2 else 1 := by
    intro i
    have hsub : (X j - X i : MvPolynomial (Fin d) (ZMod p)).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (by simp [totalDegree_X])
    have hadd : (X j + X i : MvPolynomial (Fin d) (ZMod p)).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (by simp [totalDegree_X])
    split_ifs
    · exact (totalDegree_mul _ _).trans (by omega)
    · rw [mul_one]; exact hsub
  refine (Finset.sum_le_sum fun i _ => hfac i).trans ?_
  rw [Finset.sum_const, hcard, smul_eq_mul]
  split_ifs <;> omega

theorem book (p : ℕ) [Fact p.Prime] {d α δ n : ℕ} (h : Params d α δ n) : BookStmt p d α δ n :=
  ⟨sum_kk h, totalDegree_V_le p d α⟩

/- ### Decoding -/

/-- Evaluation of `V` at a point. -/
private lemma eval_V (d α : ℕ) {F : Type*} [CommRing F] (x : Fin d → F) :
    eval x (V d α F) = ∏ j : Fin d, ∏ i ∈ Finset.univ.filter (· < j),
      ((x j - x i) * (if α ≤ j.val then x j + x i else 1)) := by
  unfold V
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

private lemma ne_zero_abs_le {d α δ : ℕ} {i : Fin d} {u : ℤ} (hu : u ∈ I d α δ i) :
    u ≠ 0 ∧ |u| ≤ (d : ℤ) := by
  have h := Finset.mem_Icc.1 (natAbs_mem_Icc hu)
  rw [Int.abs_eq_natAbs]
  omega

private lemma card_I {d α : ℕ} (δ : ℕ) (hα : α < d) (i : Fin d) :
    (I d α δ i).card = kk d α δ i + 1 := by
  have hi := i.isLt
  have hl := ell_le (α := α) (δ := δ) (i := i.val)
  unfold I kk
  split_ifs with h
  · rw [Int.card_Icc]; omega
  · have hd : Disjoint (Finset.Icc (-(d : ℤ)) (-1)) (Finset.Icc 1 ((i.val : ℤ) + 1)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rw [Finset.mem_Icc] at ha hb
      omega
    rw [Finset.card_union_of_disjoint hd, Int.card_Icc, Int.card_Icc]
    omega

theorem decode (p : ℕ) [Fact p.Prime] {d α : ℕ} (δ : ℕ) (hα : α < d) : DecodeStmt p d α δ := by
  intro emb hg
  refine ⟨?_, ?_, ?_⟩
  · -- cardinalities
    intro i
    rw [Finset.card_image_of_injOn, card_I δ hα i]
    intro u hu v hv huv
    obtain ⟨hu0, hud⟩ := ne_zero_abs_le (Finset.mem_coe.1 hu)
    obtain ⟨hv0, hvd⟩ := ne_zero_abs_le (Finset.mem_coe.1 hv)
    exact hg.inj u v hu0 hv0 hud hvd huv
  · -- decoding
    intro x hx hV
    choose u hu hxu using fun i => Finset.mem_image.1 (hx i)
    refine ⟨u, hu, fun i => (hxu i).symm, ?_⟩
    rw [eval_V] at hV
    have hfac : ∀ i j : Fin d, i < j →
        (x j - x i) * (if α ≤ j.val then x j + x i else 1) ≠ 0 := by
      intro i j hij
      have h1 := Finset.prod_ne_zero_iff.1 hV j (Finset.mem_univ j)
      exact Finset.prod_ne_zero_iff.1 h1 i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hij⟩)
    have key : ∀ i j : Fin d, i < j → |u i| ≠ |u j| := by
      intro i j hij habs
      have hij' : i.val < j.val := hij
      have hf := hfac i j hij
      rw [← hxu i, ← hxu j] at hf
      rcases abs_eq_abs.1 habs with h | h
      · apply hf
        rw [h]
        simp
      · have hj : α ≤ j.val := by
          by_contra hlt
          rw [not_le] at hlt
          have hui := mem_I.1 (hu i)
          have huj := mem_I.1 (hu j)
          rw [if_pos (show i.val < α by omega)] at hui
          rw [if_pos hlt] at huj
          have h1 := ell_pos (α := α) (δ := δ) hlt
          have h2 := ell_pos (α := α) (δ := δ) (show i.val < α by omega)
          omega
        apply hf
        rw [if_pos hj, h, hg.odd]
        simp
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  · -- converse
    intro u hu hinj
    rw [eval_V]
    refine Finset.prod_ne_zero_iff.2 fun j _ => Finset.prod_ne_zero_iff.2 fun i hi => ?_
    have hij : i < j := (Finset.mem_filter.1 hi).2
    have hne : |u i| ≠ |u j| := fun h => (ne_of_lt hij) (@hinj i j h)
    obtain ⟨hi0, hid⟩ := ne_zero_abs_le (hu i)
    obtain ⟨hj0, hjd⟩ := ne_zero_abs_le (hu j)
    have h1 : emb (u j) - emb (u i) ≠ 0 := by
      intro h
      have := hg.inj _ _ hj0 hi0 hjd hid (sub_eq_zero.1 h)
      exact hne (by rw [this])
    have h2 : emb (u j) + emb (u i) ≠ 0 := by
      intro h
      have h' : emb (u j) = emb (-u i) := by
        rw [hg.odd]
        exact eq_neg_of_add_eq_zero_left h
      have := hg.inj _ _ hj0 (neg_ne_zero.2 hi0) hjd (by rwa [abs_neg]) h'
      exact hne (by rw [this, abs_neg])
    split_ifs
    · exact mul_ne_zero h1 h2
    · simpa using h1

end Balandraud.Addition

/- ## Part `Model`: the model evaluation and the key coefficient

For a general number `n < p` of linear factors. Model embedding `Int.cast : ℤ → ZMod p` (good
when `2d < p`), `Q = ∏_{j < n} (L + d(d+1)/2 - 2j) · V`. At a decoded grid point `u` the `j`-th
factor is `2 (S(u) - j)` with `0 ≤ S(u) ≤ n < p`, where `S(u) = posSum u`, so `Q` is nonzero
exactly at the image of `u*` (where `S = n`). The reverse Nullstellensatz gives
`coeff_k Q ≠ 0`, and `Q` has the same `k`-coefficient as `L^n · V`. -/

namespace Balandraud.Addition
open Finset MvPolynomial

/-- The constants of the model polynomial: `2j - d(d+1)/2`. -/
def modelC (p d : ℕ) (j : ℕ) : ZMod p := ((2 * (j : ℤ) - (tri d : ℤ) : ℤ) : ZMod p)

/-- Evaluation of a linear factor of the model polynomial at an integer point. -/
lemma eval_factor {p d : ℕ} (u : Fin d → ℤ) (j : ℕ) :
    eval (fun i => ((u i : ℤ) : ZMod p)) (Lsum d (ZMod p) - C (modelC p d j)) =
      ((∑ i, u i + (tri d : ℤ) - 2 * (j : ℤ) : ℤ) : ZMod p) := by
  simp only [modelC, Lsum, map_sub, map_sum, eval_X, eval_C]
  push_cast
  ring

theorem keyCoeff {p d α δ n : ℕ} [Fact p.Prime] (hP : Params d α δ n) (hn : n < p)
    (h2d : 2 * d < p) : KeyCoeffStmt p d α δ n := by
  have hαd : α < d := hP.lt
  have hp3 : 3 ≤ p := by omega
  -- the model embedding is good
  have hgood : Good d (fun u : ℤ => (u : ZMod p)) := by
    refine ⟨fun u => by simp, ?_⟩
    intro u v _ _ hu hv h
    have h0 : ((u - v : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_sub]
      exact sub_eq_zero.2 h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have hlt : |u - v| < (p : ℤ) := by
      rw [abs_le] at hu hv
      rw [abs_lt]
      constructor <;> omega
    have h3 : u - v = 0 := Int.eq_zero_of_abs_lt_dvd h0 hlt
    omega
  obtain ⟨hcard, hdec, hconv⟩ := decode p δ hαd _ hgood
  obtain ⟨hUall, hUmem, hUinj, hUpos⟩ := claimU hP
  obtain ⟨hBsum, hBdeg⟩ := book p hP
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial (Fin d) (ZMod p),
      Q = (∏ j ∈ range n, (Lsum d (ZMod p) - C (modelC p d j))) * V d α (ZMod p) := ⟨_, rfl⟩
  have hevalQ : ∀ x : Fin d → ZMod p, eval x Q =
      (∏ j ∈ range n, eval x (Lsum d (ZMod p) - C (modelC p d j))) * eval x (V d α (ZMod p)) := by
    intro x
    rw [hQ, map_mul, map_prod]
  -- a factor at a decoded point is `2 (S - j)`
  have hbase : ∀ u : Fin d → ℤ, (∀ i : Fin d, u i ∈ I d α δ i) →
      Function.Injective (fun i => |u i|) → ∀ j : ℕ,
      eval (fun i => ((u i : ℤ) : ZMod p)) (Lsum d (ZMod p) - C (modelC p d j)) =
        ((2 * (posSum u - (j : ℤ)) : ℤ) : ZMod p) := by
    intro u hu hinj j
    rw [eval_factor]
    congr 1
    have h3 := (hUall u hu hinj).2.2
    linarith
  have hdegQ : Q.totalDegree ≤ ∑ i : Fin d, kk d α δ i := by
    rw [hQ, hBsum]
    refine (totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_prod_sub_C_le (Lsum_totalDegree_le d (ZMod p)) (range n) (modelC p d)
    rw [Finset.card_range] at h1
    omega
  have h2ne : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h2
    have h3 := Int.le_of_dvd (by norm_num) h2
    omega
  have hbmem : ∀ i : Fin d, ((ustar α δ i : ℤ) : ZMod p) ∈
      (I d α δ i).image (fun u : ℤ => (u : ZMod p)) :=
    fun i => Finset.mem_image_of_mem _ (hUmem i)
  have hbne : eval (fun i : Fin d => ((ustar α δ i : ℤ) : ZMod p)) Q ≠ 0 := by
    rw [hevalQ]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j hj => ?_) (hconv _ hUmem hUinj)
    rw [hbase _ hUmem hUinj, hUpos, Int.cast_mul]
    refine mul_ne_zero h2ne ?_
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h2
    have hj' := Finset.mem_range.1 hj
    have h3 := Int.le_of_dvd (by omega) h2
    omega
  have hvanish : ∀ x : Fin d → ZMod p,
      (∀ i : Fin d, x i ∈ (I d α δ i).image (fun u : ℤ => (u : ZMod p))) →
      x ≠ (fun i : Fin d => ((ustar α δ i : ℤ) : ZMod p)) → eval x Q = 0 := by
    intro x hx hxb
    rw [hevalQ]
    by_cases hV : eval x (V d α (ZMod p)) = 0
    · rw [hV, mul_zero]
    · obtain ⟨u, hu, hxu, hinj⟩ := hdec x hx hV
      have hxu' : x = fun i => ((u i : ℤ) : ZMod p) := funext hxu
      obtain ⟨hle, heq, -⟩ := hUall u hu hinj
      have h0 : 0 ≤ posSum u := Finset.sum_nonneg (fun i _ => le_max_right _ _)
      have hne : posSum u ≠ (n : ℤ) := by
        intro h
        apply hxb
        rw [hxu', heq h]
      have hmem : (posSum u).toNat ∈ range n := by
        rw [Finset.mem_range]
        omega
      have hzero : posSum u - (((posSum u).toNat : ℕ) : ℤ) = 0 := by omega
      rw [Finset.prod_eq_zero hmem, zero_mul]
      rw [hxu', hbase u hu hinj, hzero, mul_zero, Int.cast_zero]
  have hkey : Q.coeff (kvec d α δ) ≠ 0 :=
    revCN_field (fun i : Fin d => (I d α δ i).image (fun u : ℤ => (u : ZMod p)))
      (fun i : Fin d => kk d α δ i) Q
      (fun i => ((ustar α δ i : ℤ) : ZMod p)) hcard hdegQ hbmem hbne hvanish
  have h2 := leadProd (Lsum_totalDegree_le d (ZMod p)) (modelC p d) (range n) (V d α (ZMod p))
    (kvec d α δ) (by rw [kvec_degree, hBsum, Finset.card_range]; omega)
  rw [Finset.card_range] at h2
  unfold KeyCoeffStmt
  rw [← h2, ← hQ]
  exact hkey

end Balandraud.Addition

/- ## Part `Main`: parameters, the main argument, the theorem for every `α`

* `exists_params`: if `2p ≤ d(d+1)` then parameters `α, δ` with `Params d α δ (p - 1)` exist.
* `two_card_lt`: a set `A` in `ZMod p` with `A ∩ (-A) = ∅` has `2|A| < p`.
* `core`: for `Params d α δ n` with `n < p`, the sums of the subsets of `A` with at least `α`
  elements take more than `n` values (Combinatorial Nullstellensatz on the grid built from `A`).
* `card_sumsGE`: the theorem for every `α ≤ |A|`. -/

namespace Balandraud.Addition
open Finset MvPolynomial

/- ### Parameters -/

lemma exists_params {p : ℕ} (hp : 2 ≤ p) {d : ℕ} (hd : 2 * p ≤ d * (d + 1)) :
    ∃ α δ, Params d α δ (p - 1) := by
  obtain ⟨T₂, hT₂⟩ : ∃ T₂, T₂ = d * (d + 1) - 2 * (p - 1) := ⟨_, rfl⟩
  have hTge : 2 ≤ T₂ := by omega
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      simp at hd
      omega
    · exact h
  have hP1 : 1 * (1 + 1) ≤ T₂ := by omega
  have key : ∃ α, 1 ≤ α ∧ α ≤ d ∧ α * (α + 1) ≤ T₂ ∧
      (α < d → ¬ (α + 1) * (α + 1 + 1) ≤ T₂) :=
    ⟨Nat.findGreatest (fun a => a * (a + 1) ≤ T₂) d,
      Nat.le_findGreatest (P := fun a => a * (a + 1) ≤ T₂) hd1 hP1,
      Nat.findGreatest_le d,
      Nat.findGreatest_spec (P := fun a => a * (a + 1) ≤ T₂) hd1 hP1,
      fun h => Nat.findGreatest_is_greatest (P := fun a => a * (a + 1) ≤ T₂)
        (Nat.lt_succ_self _) h⟩
  obtain ⟨α, h1α, hαd, hspec, hmax⟩ := key
  have hαne : α ≠ d := by
    intro h
    subst h
    omega
  have hαlt : α < d := by omega
  have hmax' := hmax hαlt
  have hid : (α + 1) * (α + 1 + 1) = α * (α + 1) + 2 * (α + 1) := by ring
  obtain ⟨r, hr⟩ := Nat.even_mul_succ_self d
  obtain ⟨q, hq⟩ := Nat.even_mul_succ_self α
  refine ⟨α, r - (p - 1) - q, hαlt, ?_, ?_⟩
  · omega
  · omega

/- ### `2|A| < p` -/

lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h2
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)

lemma two_card_lt {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (hA : ∀ a ∈ A, -a ∉ A) : 2 * A.card < p := by
  have hdisj : Disjoint A (A.image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 ha'
    have hnb : -b ∈ A := by rw [hba]; exact ha
    exact hA b hb hnb
  have hA0 : (0 : ZMod p) ∉ A := fun h => hA 0 h (by rw [neg_zero]; exact h)
  have h0 : (0 : ZMod p) ∉ A ∪ A.image Neg.neg := by
    rw [Finset.mem_union]
    rintro (h | h)
    · exact hA0 h
    · obtain ⟨b, hb, hb0⟩ := Finset.mem_image.1 h
      rw [neg_eq_zero] at hb0
      rw [hb0] at hb
      exact hA0 hb
  have hcard : (insert 0 (A ∪ A.image Neg.neg)).card = 2 * A.card + 1 := by
    rw [Finset.card_insert_of_notMem h0, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ neg_injective]
    omega
  have hle := Finset.card_le_univ (insert 0 (A ∪ A.image Neg.neg))
  rw [hcard, ZMod.card p] at hle
  omega

/- ### The embedding `u ↦ sign u · s_{|u|} / 2` -/

section Emb

variable {p : ℕ} {d : ℕ}

/-- Total version of an enumeration `s : Fin d → ZMod p`. -/
def tot (s : Fin d → ZMod p) (v : ℕ) : ZMod p := if h : v < d then s ⟨v, h⟩ else 0

/-- `emb u = sign u · s_{|u|} / 2` (positions 0-based: `s_{|u|}` is `tot s (|u| - 1)`). -/
def emb (s : Fin d → ZMod p) (u : ℤ) : ZMod p :=
  ((Int.sign u : ℤ) : ZMod p) * (tot s (u.natAbs - 1) * 2⁻¹)

lemma tot_val (s : Fin d → ZMod p) (i : Fin d) : tot s i.val = s i := by
  unfold tot
  rw [dif_pos i.isLt]

lemma tot_inj (s : Fin d → ZMod p) (hs : Function.Injective s) {a b : ℕ} (ha : a < d)
    (hb : b < d) (h : tot s a = tot s b) : a = b := by
  unfold tot at h
  rw [dif_pos ha, dif_pos hb] at h
  exact congrArg Fin.val (hs h)

lemma tot_mem (s : Fin d → ZMod p) (A : Finset (ZMod p)) (hsA : ∀ i, s i ∈ A) {a : ℕ}
    (ha : a < d) : tot s a ∈ A := by
  unfold tot
  rw [dif_pos ha]
  exact hsA _

lemma emb_odd (s : Fin d → ZMod p) (u : ℤ) : emb s (-u) = -emb s u := by
  unfold emb
  rw [Int.sign_neg, Int.natAbs_neg]
  push_cast
  ring

lemma emb_pos (s : Fin d → ZMod p) {u : ℤ} (hu : 0 < u) :
    emb s u = tot s (u.natAbs - 1) * 2⁻¹ := by
  unfold emb
  rw [Int.sign_eq_one_of_pos hu]
  simp

lemma emb_neg (s : Fin d → ZMod p) {u : ℤ} (hu : u < 0) :
    emb s u = -(tot s (u.natAbs - 1) * 2⁻¹) := by
  unfold emb
  rw [Int.sign_eq_neg_one_of_neg hu]
  simp

/-- Reindexing `∑_{v=1}^{d} s_v` as a sum over positions. -/
lemma sum_tot (s : Fin d → ZMod p) (c : ZMod p) :
    ∑ v ∈ Finset.Icc 1 d, tot s (v - 1) * c = ∑ i : Fin d, s i * c := by
  have h1 : ∑ i : Fin d, s i * c = ∑ i : Fin d, (fun v => tot s v * c) i.val := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [tot_val]
  rw [h1, Fin.sum_univ_eq_sum_range (fun v => tot s v * c) d]
  symm
  refine Finset.sum_nbij' (fun v => v + 1) (fun v => v - 1) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_range] at ha
    simp only [Finset.mem_Icc]
    omega
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    simp only [Finset.mem_range]
    omega
  · intro a _
    simp
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    show a - 1 + 1 = a
    omega
  · intro a _
    simp

lemma emb_good [Fact p.Prime] (hp2 : p ≠ 2) (s : Fin d → ZMod p) (hs : Function.Injective s)
    (A : Finset (ZMod p)) (hA : ∀ a ∈ A, -a ∉ A) (hsA : ∀ i, s i ∈ A) : Good d (emb s) := by
  have h2i : (2 : ZMod p)⁻¹ ≠ 0 := inv_ne_zero (two_ne_zero_zmod hp2)
  refine ⟨emb_odd s, ?_⟩
  intro u v hu hv hud hvd h
  rw [abs_le] at hud hvd
  have hua : u.natAbs - 1 < d := by omega
  have hva : v.natAbs - 1 < d := by omega
  rcases lt_or_gt_of_ne hu with hu' | hu' <;> rcases lt_or_gt_of_ne hv with hv' | hv'
  · rw [emb_neg s hu', emb_neg s hv'] at h
    have h' := mul_right_cancel₀ h2i (neg_injective h)
    have := tot_inj s hs hua hva h'
    omega
  · exfalso
    rw [emb_neg s hu', emb_pos s hv'] at h
    have h' : -(tot s (u.natAbs - 1)) = tot s (v.natAbs - 1) := by
      apply mul_right_cancel₀ h2i
      rw [neg_mul]
      exact h
    have hmem : -(tot s (u.natAbs - 1)) ∈ A := by
      rw [h']
      exact tot_mem s A hsA hva
    exact hA _ (tot_mem s A hsA hua) hmem
  · exfalso
    rw [emb_pos s hu', emb_neg s hv'] at h
    have h' : tot s (u.natAbs - 1) = -(tot s (v.natAbs - 1)) := by
      apply mul_right_cancel₀ h2i
      rw [neg_mul]
      exact h
    have hmem : -(tot s (v.natAbs - 1)) ∈ A := by
      rw [← h']
      exact tot_mem s A hsA hua
    exact hA _ (tot_mem s A hsA hva) hmem
  · rw [emb_pos s hu', emb_pos s hv'] at h
    have h' := mul_right_cancel₀ h2i h
    have := tot_inj s hs hua hva h'
    omega

end Emb

/- ### The Combinatorial Nullstellensatz on the grid built from `A` -/

lemma core_aux {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {d α δ n : ℕ} (hP : Params d α δ n)
    (hK : KeyCoeffStmt p d α δ n) (A : Finset (ZMod p)) (hA : ∀ a ∈ A, -a ∉ A)
    (s : Fin d → ZMod p) (hs : Function.Injective s) (hsA : ∀ i, s i ∈ A) :
    n < (sumsGE α A).card := by
  by_contra hcon
  rw [not_lt] at hcon
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  have hgood : Good d (emb s) := emb_good hp2 s hs A hA hsA
  obtain ⟨hDc, hDd, -⟩ := decode p δ hP.lt (emb s) hgood
  obtain ⟨hB1, hB2⟩ := book p hP
  unfold KeyCoeffStmt at hK
  obtain ⟨ma, hma⟩ : ∃ ma : ZMod p, ma = ∑ i, s i * 2⁻¹ := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : Finset (ZMod p), C₀ = (sumsGE α A).image (fun t => ma - t) :=
    ⟨_, rfl⟩
  have hC₀card : C₀.card ≤ n := by
    rw [hC₀]
    exact Finset.card_image_le.trans hcon
  obtain ⟨W, hW⟩ : ∃ W : MvPolynomial (Fin d) (ZMod p),
      W = Lsum d (ZMod p) ^ (n - C₀.card) * V d α (ZMod p) := ⟨_, rfl⟩
  have hLdeg := Lsum_totalDegree_le d (ZMod p)
  have hWdeg : W.totalDegree ≤ (n - C₀.card) + EE d α := by
    rw [hW]
    refine (totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_pow (Lsum d (ZMod p)) (n - C₀.card)
    have h3 : (n - C₀.card) * (Lsum d (ZMod p)).totalDegree ≤ (n - C₀.card) * 1 :=
      Nat.mul_le_mul_left _ hLdeg
    omega
  have hdegk : Finsupp.degree (kvec d α δ) = n + EE d α := by rw [kvec_degree, hB1]
  obtain ⟨P, hPdef⟩ : ∃ P : MvPolynomial (Fin d) (ZMod p),
      P = (∏ c ∈ C₀, (Lsum d (ZMod p) - C c)) * W := ⟨_, rfl⟩
  have hlead := leadProd hLdeg (fun c : ZMod p => c) C₀ W (kvec d α δ) (by rw [hdegk]; omega)
  rw [← hPdef] at hlead
  have hcoeff : P.coeff (kvec d α δ) ≠ 0 := by
    rw [hlead, hW, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hC₀card]
    exact hK
  have hdeg : P.totalDegree = Finsupp.degree (kvec d α δ) := by
    apply le_antisymm
    · rw [hdegk, hPdef]
      refine (totalDegree_mul _ _).trans ?_
      have h1 := totalDegree_prod_sub_C_le hLdeg C₀ (fun c : ZMod p => c)
      omega
    · exact MvPolynomial.le_totalDegree (mem_support_iff.2 hcoeff)
  have hgrid : ∀ i : Fin d, kvec d α δ i < ((I d α δ i).image (emb s)).card := by
    intro i
    rw [kvec_apply, hDc i]
    omega
  obtain ⟨x, hx, hxP⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero P
    (kvec d α δ) hcoeff hdeg (fun i => (I d α δ i).image (emb s)) hgrid
  have hevalL : eval x (Lsum d (ZMod p)) = ∑ i, x i := by
    simp [Lsum, map_sum]
  have hevalP : eval x P = (∏ c ∈ C₀, (∑ i, x i - c)) * eval x W := by
    rw [hPdef, map_mul, map_prod]
    simp only [map_sub, eval_C, hevalL]
  rw [hevalP] at hxP
  have hprod : ∏ c ∈ C₀, (∑ i, x i - c) ≠ 0 := left_ne_zero_of_mul hxP
  have hV : eval x (V d α (ZMod p)) ≠ 0 := by
    have hW0 : eval x W ≠ 0 := right_ne_zero_of_mul hxP
    rw [hW, map_mul] at hW0
    exact right_ne_zero_of_mul hW0
  obtain ⟨u, hu, hxu, hinj⟩ := hDd x hx hV
  -- positions decode to a bijection onto `{1, …, d}`
  have hIcc : ∀ i : Fin d, 1 ≤ (u i).natAbs ∧ (u i).natAbs ≤ d := by
    intro i
    have := natAbs_mem_Icc (hu i)
    rwa [Finset.mem_Icc] at this
  have hlt : ∀ i : Fin d, (u i).natAbs - 1 < d := by
    intro i
    have := hIcc i
    omega
  have hre : ∑ i, tot s ((u i).natAbs - 1) * 2⁻¹ = ma := by
    rw [hma, ← sum_tot s 2⁻¹]
    exact sum_natAbs_eq hu hinj (fun v => tot s (v - 1) * 2⁻¹)
  have hterm : ∀ i : Fin d, x i - tot s ((u i).natAbs - 1) * 2⁻¹ =
      if u i < 0 then -(tot s ((u i).natAbs - 1)) else 0 := by
    intro i
    have hne : u i ≠ 0 := by
      have := hIcc i
      omega
    rw [hxu i]
    split_ifs with hneg
    · rw [emb_neg s hneg]
      have h22 : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
      linear_combination (-(tot s ((u i).natAbs - 1))) * h22
    · have hpos : 0 < u i := by omega
      rw [emb_pos s hpos, sub_self]
  have hsumT : ∑ i ∈ Finset.univ.filter (fun i : Fin d => u i < 0),
      tot s ((u i).natAbs - 1) = ma - ∑ i, x i := by
    have h1 : ∑ i, (x i - tot s ((u i).natAbs - 1) * 2⁻¹) = ∑ i, x i - ma := by
      rw [Finset.sum_sub_distrib, hre]
    have h3 : ∑ i, (if u i < 0 then -(tot s ((u i).natAbs - 1)) else 0) = ∑ i, x i - ma :=
      (Finset.sum_congr rfl fun i _ => (hterm i).symm).trans h1
    rw [← Finset.sum_filter, Finset.sum_neg_distrib] at h3
    linear_combination -h3
  -- the subset of `A` at the negative positions
  have hinjT : Set.InjOn (fun i : Fin d => tot s ((u i).natAbs - 1))
      (Finset.univ.filter (fun i : Fin d => u i < 0) : Finset (Fin d)) := by
    intro i _ j _ hij
    have hij' : tot s ((u i).natAbs - 1) = tot s ((u j).natAbs - 1) := hij
    have h1 := tot_inj s hs (hlt i) (hlt j) hij'
    have hi := hIcc i
    have hj := hIcc j
    have h2' : (u i).natAbs = (u j).natAbs := by omega
    apply hinj
    show |u i| = |u j|
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, h2']
  obtain ⟨T, hT⟩ : ∃ T, T = (Finset.univ.filter (fun i : Fin d => u i < 0)).image
      (fun i => tot s ((u i).natAbs - 1)) := ⟨_, rfl⟩
  have hsub : T ⊆ A := by
    intro y hy
    rw [hT] at hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact tot_mem s A hsA (hlt i)
  have hnegα : ∀ i : Fin d, i.val < α → u i < 0 := by
    intro i hi
    have h := mem_I.1 (hu i)
    rw [if_pos hi] at h
    have := ell_pos (α := α) (δ := δ) hi
    omega
  have hcardα : (Finset.univ.filter (fun i : Fin d => i < (⟨α, hP.lt⟩ : Fin d))).card = α := by
    rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]
  have hTcard : α ≤ T.card := by
    rw [hT, Finset.card_image_of_injOn hinjT, ← hcardα]
    refine Finset.card_le_card fun i hi => ?_
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hnegα i (Fin.lt_def.1 hi.2)⟩
  have hmemS : ∑ y ∈ T, y ∈ sumsGE α A := by
    unfold sumsGE
    exact Finset.mem_image.2
      ⟨T, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub, hTcard⟩, rfl⟩
  have hTsum : ∑ y ∈ T, y = ma - ∑ i, x i := by
    rw [hT, Finset.sum_image hinjT]
    exact hsumT
  have hmemC : ∑ i, x i ∈ C₀ := by
    rw [hC₀]
    refine Finset.mem_image.2 ⟨∑ y ∈ T, y, hmemS, ?_⟩
    rw [hTsum]
    ring
  exact hprod (Finset.prod_eq_zero hmemC (sub_self _))

/-- **Core**: for parameters `Params d α δ n` with `n < p`, the sums of the subsets of `A` with at
least `α` elements take more than `n` values. -/
theorem core {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {d α δ n : ℕ} (hP : Params d α δ n) (hn : n < p)
    (A : Finset (ZMod p)) (hA : ∀ a ∈ A, -a ∉ A) (hcard : A.card = d) :
    n < (sumsGE α A).card := by
  subst hcard
  have h2d : 2 * A.card < p := two_card_lt hA
  exact core_aux hp2 hP (keyCoeff hP hn h2d) A hA (fun i => (A.equivFin.symm i : ZMod p))
    (fun i j h => A.equivFin.symm.injective (Subtype.ext h)) (fun i => (A.equivFin.symm i).2)

/- ### The theorem for every `α` -/

lemma neg_eq_self_zmod_two : ∀ b : ZMod 2, -b = b := by decide

lemma sumsGE_anti {p : ℕ} {α β : ℕ} (h : α ≤ β) (A : Finset (ZMod p)) :
    sumsGE β A ⊆ sumsGE α A := by
  unfold sumsGE
  refine Finset.image_subset_image fun S hS => ?_
  rw [Finset.mem_filter] at hS ⊢
  exact ⟨hS.1, h.trans hS.2⟩

/-- **Balandraud's addition theorem** (arXiv:1702.06419, Theorem 2), division-free form: if
`A ∩ (-A) = ∅`, `α ≤ |A|` and `N = |A|(|A|+1)/2 - α(α+1)/2`, then the sums of the subsets of `A`
with at least `α` elements take at least `min(p, N + 1)` values. -/
theorem card_sumsGE {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p)) (hA : ∀ a ∈ A, -a ∉ A)
    {α N : ℕ} (hα : α ≤ A.card) (hN : 2 * N + α * (α + 1) = A.card * (A.card + 1)) :
    min p (N + 1) ≤ (sumsGE α A).card := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2le : 2 ≤ p := hp.two_le
  rcases Nat.lt_or_ge α A.card with hlt | hge
  · have hp2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
      apply hA a ha
      rw [neg_eq_self_zmod_two a]
      exact ha
    rcases Nat.lt_or_ge N p with hNp | hNp
    · have hP : Params A.card α 0 N := ⟨hlt, Nat.zero_le _, by omega⟩
      have hc := core hp2 hP hNp A hA rfl
      exact (min_le_right _ _).trans (Nat.succ_le_of_lt hc)
    · have hd2 : 2 * p ≤ A.card * (A.card + 1) := by omega
      obtain ⟨α', δ', hP'⟩ := exists_params hp2le hd2
      have hlt' : p - 1 < p := by omega
      have hc := core hp2 hP' hlt' A hA rfl
      have hαα' : α ≤ α' := by
        by_contra hcon
        rw [not_le] at hcon
        have h1 := hP'.eq
        have h2 := hP'.le
        have h3 : (α' + 1) * (α' + 2) ≤ α * (α + 1) := Nat.mul_le_mul hcon (by omega)
        have h4 : (α' + 1) * (α' + 2) = α' * (α' + 1) + 2 * α' + 2 := by ring
        omega
      have hsub := Finset.card_le_card (sumsGE_anti hαα' A)
      exact (min_le_left _ _).trans (by omega)
  · have hαeq : α = A.card := le_antisymm hα hge
    have hN0 : N = 0 := by
      subst hαeq
      omega
    have hmem : ∑ x ∈ A, x ∈ sumsGE α A := by
      unfold sumsGE
      exact Finset.mem_image.2
        ⟨A, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.Subset.refl A), hα⟩, rfl⟩
    have hpos : 1 ≤ (sumsGE α A).card := Finset.card_pos.2 ⟨_, hmem⟩
    rw [hN0]
    exact (min_le_right _ _).trans hpos

end Balandraud.Addition

/- ## The two statements -/

namespace Balandraud.Addition

theorem addition_nonempty : statement_nonempty := by
  intro p hp A hA
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · rw [h0]
    simp
  · have hns : nsums A = sumsGE 1 A := by
      unfold nsums sumsGE
      congr 1
      ext S
      simp only [Finset.mem_filter, Finset.one_le_card]
    obtain ⟨r, hr⟩ := Nat.even_mul_succ_self A.card
    have h2 : 1 * (1 + 1) ≤ A.card * (A.card + 1) := Nat.mul_le_mul hpos (by omega)
    have key := card_sumsGE hp A hA (α := 1) (N := r - 1) hpos (by omega)
    have hdiv : A.card * (A.card + 1) / 2 = r := by omega
    have hr1 : r - 1 + 1 = r := by omega
    rw [hns, hdiv]
    rwa [hr1] at key

theorem addition : statement := by
  intro p hp A hA
  have hs : sums A = sumsGE 0 A := by
    unfold sums sumsGE
    congr 1
    ext S
    simp
  obtain ⟨r, hr⟩ := Nat.even_mul_succ_self A.card
  have key := card_sumsGE hp A hA (α := 0) (N := r) (Nat.zero_le _) (by omega)
  have hdiv : A.card * (A.card + 1) / 2 = r := by omega
  rw [hs, hdiv, add_comm]
  exact key

end Balandraud.Addition
