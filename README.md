# Balandraud's theorems in Lean 4

[![Lean Action CI](https://github.com/tunaovul/balandraud-lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/tunaovul/balandraud-lean/actions/workflows/lean_action_ci.yml)

Complete Lean 4 / Mathlib proofs of two theorems of Balandraud on subset sums in
$\mathbb{Z}/p\mathbb{Z}$: the exact size of the largest zero-sum-free set (Selfridge's conjecture),
which formalizes the exact threshold for prime moduli in
[Erdős problem #540](https://www.erdosproblems.com/540), and the addition theorem it follows from.

## The theorem

For every prime $p$, the largest subset of $\mathbb{Z}/p\mathbb{Z}$ with no nonempty subset summing
to $0$ has exactly $k$ elements, where $k$ is the largest integer with $k(k+1)/2 < p$.

For $p = 7$: $k = 3$. The set $\{1,2,3\}$ works (its nonempty subset sums are $1,\dots,6$), and
every 4-element subset of $\mathbb{Z}/7\mathbb{Z}$ contains a nonempty subset with sum $0$.

```lean
def statement : Prop :=
  ∀ p : ℕ, p.Prime →
    (∀ A : Finset (ZMod p), ¬ Erdos540.HasZeroSubsetSum A → A.card * (A.card + 1) < 2 * p) ∧
    (∀ k : ℕ, k * (k + 1) < 2 * p →
      ∃ A : Finset (ZMod p), A.card = k ∧ ¬ Erdos540.HasZeroSubsetSum A)

theorem Balandraud.balandraud : Balandraud.statement
```

`Erdos540.HasZeroSubsetSum A` is the predicate used in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
for Erdős #540: some nonempty `S ⊆ A` has `∑ S = 0`. The first conjunct is the upper bound. The
second says it is attained (by $\{1,\dots,k\}$).

## The addition theorem

If $A \subseteq \mathbb{Z}/p\mathbb{Z}$ contains no pair $a, -a$ (so in particular $0 \notin A$),
then the nonempty subsets of $A$ have at least $\min\{p, |A|(|A|+1)/2\}$ distinct sums, and all
subsets, the empty one included, have at least $\min\{p, 1 + |A|(|A|+1)/2\}$. This is the main
theorem of Balandraud's 2012 paper. The set $\{1,\dots,d\}$ shows that both bounds are sharp.

```lean
def statement_nonempty : Prop :=
  ∀ p : ℕ, p.Prime → ∀ A : Finset (ZMod p), (∀ a ∈ A, -a ∉ A) →
    min p (A.card * (A.card + 1) / 2) ≤ (nsums A).card

def statement : Prop :=
  ∀ p : ℕ, p.Prime → ∀ A : Finset (ZMod p), (∀ a ∈ A, -a ∉ A) →
    min p (1 + A.card * (A.card + 1) / 2) ≤ (sums A).card
```

Here `nsums A` and `sums A` are the sets of sums of the nonempty subsets and of all subsets of `A`
(`Balandraud/AdditionStatement.lean`). Both follow from a more general result proved in
`Balandraud/Addition.lean`, Balandraud's 2017 theorem: for every $\alpha \ge 0$, the subsets with
at least $\alpha$ elements have at least $\min\{p, |A|(|A|+1)/2 - \alpha(\alpha+1)/2 + 1\}$
distinct sums (`card_sumsGE`).

## Background

Erdős asked whether every set of $\gg \sqrt N$ residues modulo $N$ contains a nonempty subset with
sum $0$, and suggested that the right threshold is $\sqrt{2N}$. Selfridge conjectured the exact
answer for prime $N$, stated above. Olson (1968) proved a bound of order $2\sqrt p$,
Hamidoune and Zémor (1996) proved $\sqrt{2p} + 5\ln p$, and Balandraud (2012) proved the exact
value for every prime.

## The proof

The formalization follows Balandraud's 2017 proof (arXiv:1702.06419), which uses the
Combinatorial Nullstellensatz (`MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero`
in Mathlib) and needs none of the binomial determinants of the 2012 paper.

Suppose $A$ is zero-sum-free with $d = |A|$ and $d(d+1) \ge 2p$.

1. A *reverse Nullstellensatz*: a polynomial of degree at most $\sum k_i$ that vanishes on a grid
   $\prod B_i$, $|B_i| = k_i + 1$, at every point but one has a nonzero coefficient on
   $\prod X_i^{k_i}$.
2. An integer model: on a grid of signed indices, the sum of the positive coordinates is at most
   $p-1$, with equality at exactly one point. The 2017 paper states this uniqueness without
   proof. It is proved here.
3. With Fermat's little theorem, the model gives a polynomial
   $\bigl((L+c)^{p-1}-1\bigr)V$ that vanishes on the model grid at every point but one, where
   $L = \sum X_i$ and $V$ is a product of linear forms $X_j \pm X_i$. By step 1 the coefficient of
   $\prod X_i^{k_i}$ in $L^{p-1}V$ is nonzero mod $p$.
4. Placing the halves $a/2$, $a \in A$, on a grid of the same shape, the Nullstellensatz
   gives a point where $\bigl((L-m)^{p-1}-1\bigr)V \ne 0$. Decoding that point yields a nonempty
   subset of $A$ with sum $0$, a contradiction.

The proof is `Balandraud.balandraud` in `Balandraud/Proof.lean` (about 1,600 lines).
`Balandraud/Addition.lean` (about 1,500 lines, self-contained) runs the same argument for every
$\alpha$ and counts sums instead of looking for a zero sum. It proves
`Balandraud.Addition.addition_nonempty` and `Balandraud.Addition.addition`. The only axioms used are
the standard three:

```
'check' depends on axioms: [propext, Classical.choice, Quot.sound]
'check_addition_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'check_addition' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Building

Requires [elan](https://github.com/leanprover/elan). The project pins Lean and depends on
formal-conjectures, which brings in Mathlib.

```bash
lake exe cache get
lake build
lake env lean Check.lean
```

CI runs the same steps and fails unless each axiom list is exactly the three above.

## How it was made

This proof was produced by Claude agents (Anthropic) in a workflow I set up. I chose the target
and approved the Lean statement before any proving began. The agents gathered the literature,
checked each lemma numerically, and wrote the proof in parts. The workflow has four fixed rules:

- An approved statement is locked and never edited during proving.
- A proof counts only when Lean's kernel accepts it.
- The final theorem may use only the three standard axioms.
- Public proof repositories are searched for earlier formalizations before anything is published.

The mathematics is Balandraud's. This repository contributes the formal proof. A search in
December 2026 (GitHub code search, formal-conjectures, Left to Solve, the Palomar registry) found
no earlier Lean formalization of either theorem. Corrections are welcome.

## Related formalizations

- The weaker statement of Erdős #540 (a constant times $\sqrt N$ suffices, for every $N$) is proved
  in Lean in [plby/lean-proofs](https://github.com/plby/lean-proofs) (the proof formal-conjectures
  links to) and in [facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean).
- A statement-only formalization of related Olson-constant results, including the $\sqrt{2|G|}$
  threshold for finite abelian groups, is proposed in formal-conjectures
  [PR #9802](https://github.com/google-deepmind/formal-conjectures/pull/9802). This repository
  proves its prime-order case.

## References

- É. Balandraud, *An addition theorem and maximal zero-sum free sets in $\mathbb{Z}/p\mathbb{Z}$*,
  Israel J. Math. 188 (2012), 405–429; erratum, Israel J. Math. 192 (2012), 1009–1010.
  [arXiv:0907.3492](https://arxiv.org/abs/0907.3492)
- É. Balandraud, *Addition theorems in $\mathbb{F}_p$ via the polynomial method*, 2017.
  [arXiv:1702.06419](https://arxiv.org/abs/1702.06419)
- Y. O. Hamidoune and G. Zémor, *On zero-free subset sums*, Acta Arith. 78 (1996), 143–152.
- J. E. Olson, *An addition theorem modulo p*, J. Combin. Theory 5 (1968), 45–52.
- [Erdős problem #540](https://www.erdosproblems.com/540)

## License

Apache License 2.0.
