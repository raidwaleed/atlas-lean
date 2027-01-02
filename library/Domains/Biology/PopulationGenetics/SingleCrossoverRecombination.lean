/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.Partition.Finpartition
public import MathlibExt.Probability.FiniteProductMarginal
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
import Domains.Biology.PopulationGenetics.SingleCrossoverDiscrete
import MathlibExt.Combinatorics.IntervalCuts
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Explicit solution for single-crossover recombination

Throughout: there are `n + 1` sites in a line, with a finite set `X i` of alleles at the site `i`.
The gap `k` lies between the sites `k` and `k + 1`. Each partition `A` of the sites has a rate
`ρ A ≥ 0`, and the rate is positive only for partitions into the sites up to a gap `k` and those
after it. In the partitioning process each block `B` of the current partition is replaced, at the
rate `ρ A`, by the nonempty intersections of `B` with the blocks of `A`; nothing changes if `B`
lies in one of them.

## Main result

* `explicit_solution_of_single_crossover`: the partitions of the sites into intervals correspond to
  the sets `G` of gaps at which they are cut. In the partitioning process that starts from one
  block, the gaps are cut independently, the gap `k` at the rate `ρₖ` of its partition: at the
  time `t ≥ 0` the set of cut gaps is `G` with the probability
  `w_t(G) = ∏_{k ∈ G} (1 - exp(-t ρₖ)) ∏_{k ∉ G} exp(-t ρₖ)`, and a partition that is not into
  intervals has the probability `0`. For a law `p₀` on the types, let `R_A(p)` be the product of the
  marginals of `p` on the blocks of `A`, and let `S(G)` be the partition with the cuts `G`. Then
  `ω_t = ∑_G w_t(G) R_{S(G)}(p₀)` is a probability law for every `t ≥ 0`, with `ω₀ = p₀`, and solves
  `ω' = ∑_A ρ_A (R_A(ω) - ω)`, with a right derivative at `0`.

## Proof

* Partitions: two sites are in the same block of `S(G)` if no gap of `G` lies between them.
  Splitting the blocks of `S(G)` at a gap `k ∉ G` gives `S(G ∪ {k})`, and nothing changes for
  `k ∈ G` (`rate_row`).
* Transition probabilities: so the transition probabilities from the partitions `S(G)` to a fixed
  partition solve a closed linear system (the backward equation). The products over the gaps solve
  the same system with the same initial values (`transition_eq`).
* Recombination equation: `ω'` is computed from the product formula. Under the product law `w_t` the
  gaps before `k` and those after `k` are independent (`sum_wt_mul`), so
  `R_k(ω_t) = ∑_G w_t(G) R_{S(G ∪ {k})}(p₀)` for the partition at the gap `k`
  (`recombinator_mixture`). The marginals of products of marginals are those of
  `Domains.Biology.PopulationGenetics.SingleCrossoverDiscrete`.

## References

* E. Baake and M. Baake, *Ancestral lines under recombination*, in *Probabilistic Structures in
  Evolution* (2021), arXiv:2002.08658, Section 4, Corollary 4.2 (not read; unverified). The proof is
  derived here.
-/

@[expose] public section

namespace WantedExt.Biology.SingleCrossoverRecombinationWanted

open Convexity Finset ProbabilityTheory MathlibExt.Probability.FiniteProductMarginal
open MathlibExt.Combinatorics.IntervalCuts

variable {n : ℕ} {X : Fin (n + 1) → Type*} [_hX : ∀ i, Fintype (X i)]

local notation "𝓟" => Finpartition (univ : Finset (Fin (n + 1)))

/-! ### Interval partitions and sets of gaps -/

/-- The partition of the sites into intervals that is cut exactly at the gaps in `G`. -/
private def pt (G : Finset (Fin n)) : 𝓟 := Finpartition.ofSetSetoid (uncutSetoid G) univ

private theorem pt_parts (G : Finset (Fin n)) : (pt G).parts = blocks G := rfl

private theorem part_eq_part_iff (G : Finset (Fin n)) (i j : Fin (n + 1)) :
    (pt G).part i = (pt G).part j ↔ Uncut G i j := by
  rw [← Finpartition.mem_part_iff_part_eq_part _ (mem_univ i) (mem_univ j), pt,
    Finpartition.mem_part_ofSetSetoid_iff_rel]
  simp only [mem_univ, true_and]
  exact ⟨Uncut.symm, Uncut.symm⟩

/-- Two partitions of the sites are equal if the same pairs of sites are in a common block. -/
private theorem ext_of_part {C D : 𝓟} (h : ∀ i j, C.part i = C.part j ↔ D.part i = D.part j) :
    C = D := by
  have h1 : ∀ i, C.part i = D.part i := fun i => by
    ext j
    rw [Finpartition.mem_part_iff_part_eq_part _ (mem_univ j) (mem_univ i),
      Finpartition.mem_part_iff_part_eq_part _ (mem_univ j) (mem_univ i), h]
  have h2 : ∀ (E : 𝓟) (B : Finset (Fin (n + 1))), B ∈ E.parts ↔ ∃ i, E.part i = B := fun E B => by
    constructor
    · intro hB
      obtain ⟨i, hi⟩ := E.nonempty_of_mem_parts hB
      exact ⟨i, E.part_eq_of_mem hB hi⟩
    · rintro ⟨i, rfl⟩
      exact E.part_mem.2 (mem_univ i)
  refine Finpartition.ext ?_
  ext B
  simp only [h2, h1]

private theorem uncut_succ_iff (G : Finset (Fin n)) (k : Fin n) :
    Uncut G k.castSucc k.succ ↔ k ∉ G := by
  constructor
  · intro h hk
    exact h k hk (by unfold Separates; simp)
  · intro hk l hl hs
    have : l = k := by
      unfold Separates at hs
      simp only [Fin.val_castSucc, Fin.val_succ] at hs
      exact Fin.ext (by omega)
    exact hk (this ▸ hl)

private theorem mem_iff_part_ne (G : Finset (Fin n)) (k : Fin n) :
    (pt G).part k.castSucc ≠ (pt G).part k.succ ↔ k ∈ G := by
  rw [ne_eq, part_eq_part_iff, uncut_succ_iff, not_not]

private theorem pt_injective : Function.Injective (pt (n := n)) := fun G H h => by
  ext k
  rw [← mem_iff_part_ne G, ← mem_iff_part_ne H, h]

private theorem ordConnected_pt (G : Finset (Fin n)) :
    ∀ B ∈ (pt G).parts, Set.OrdConnected (B : Set (Fin (n + 1))) := by
  intro B hB
  refine ⟨fun i hi j hj m hm => ?_⟩
  have h1 : (i : ℕ) ≤ m := hm.1
  have h2 : (m : ℕ) ≤ j := hm.2
  exact mem_of_mem_blocks_of_between hB hi hj (by omega) (by omega)

/-- A partition of the sites into intervals is determined by the set `G` of the gaps whose two
neighbouring sites are in different blocks. -/
private theorem pt_cuts {C : 𝓟} (hC : ∀ B ∈ C.parts, Set.OrdConnected (B : Set (Fin (n + 1))))
    {G : Finset (Fin n)} (hG : ∀ k, k ∈ G ↔ C.part k.castSucc ≠ C.part k.succ) : pt G = C := by
  -- the statement for ordered points
  have key : ∀ i j : Fin (n + 1), i ≤ j → (Uncut G i j ↔ C.part i = C.part j) := by
    intro i j hij
    constructor
    · intro h
      have h1 : ∀ m : ℕ, (i : ℕ) ≤ m → ∀ hm : m < n + 1, m ≤ j → C.part i = C.part ⟨m, hm⟩ := by
        intro m him
        induction m, him using Nat.le_induction with
        | base => intro _ _; rfl
        | succ m him ih =>
          intro hm hmj
          have hk : (⟨m, by omega⟩ : Fin n) ∉ G := fun hk =>
            h _ hk (by unfold Separates; simp; omega)
          rw [hG, not_not] at hk
          exact (ih (by omega) (by omega)).trans hk
      exact h1 j hij j.2 le_rfl
    · intro h k hk hs
      refine (hG k).1 hk ?_
      have hB : C.part i ∈ C.parts := C.part_mem.2 (mem_univ i)
      have hi : i ∈ C.part i := C.mem_part (mem_univ i)
      have hj : j ∈ C.part i := h ▸ C.mem_part (mem_univ j)
      have hij' : (i : ℕ) ≤ j := hij
      unfold Separates at hs
      have h1 : k.castSucc ∈ C.part i := (hC _ hB).out hi hj
        ⟨by rw [Fin.le_def, Fin.val_castSucc]; omega, by rw [Fin.le_def, Fin.val_castSucc]; omega⟩
      have h2 : k.succ ∈ C.part i := (hC _ hB).out hi hj
        ⟨by rw [Fin.le_def, Fin.val_succ]; omega, by rw [Fin.le_def, Fin.val_succ]; omega⟩
      rw [C.part_eq_of_mem hB h1, C.part_eq_of_mem hB h2]
  refine ext_of_part fun i j => ?_
  rw [part_eq_part_iff]
  rcases le_total i j with h | h
  · exact key i j h
  · rw [eq_comm, ← key j i h]
    exact ⟨Uncut.symm, Uncut.symm⟩

private theorem pt_empty : pt (∅ : Finset (Fin n)) = ⊤ := by
  refine ext_of_part fun i j => ?_
  rw [part_eq_part_iff]
  have h : ∀ i, (⊤ : 𝓟).part i = univ := fun i => by
    refine Finpartition.part_eq_of_mem _ ?_ (mem_univ i)
    have h1 := (⊤ : 𝓟).part_mem.2 (mem_univ i)
    have h2 := Finpartition.parts_top_subset (univ : Finset (Fin (n + 1))) h1
    rw [mem_singleton] at h2
    rwa [h2] at h1
  simp only [h, iff_true]
  exact fun k hk => absurd hk (notMem_empty k)

/-! ### The rates between interval partitions -/

private theorem restrict_parts (k : Fin n) (B : Finset (Fin (n + 1))) :
    ((pt {k}).restrict (subset_univ B)).parts = blocksIn B {k} := by
  ext C
  rw [Finpartition.parts_restrict, mem_erase, mem_image, mem_blocksIn]
  simp only [pt_parts, mem_blocks]
  constructor
  · rintro ⟨h0, D, ⟨i, rfl⟩, rfl⟩
    obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 h0
    simp only [mem_inter, mem_filter, mem_univ, true_and] at hj
    refine ⟨j, hj.2, ?_⟩
    ext l
    simp only [mem_inter, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨hj.1.trans h.2, h.1⟩, fun h => ⟨h.2, hj.1.symm.trans h.1⟩⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨?_, _, ⟨i, rfl⟩, ?_⟩
    · exact nonempty_iff_ne_empty.1 ⟨i, by simp [hi, uncut_refl]⟩
    · ext l
      simp only [mem_inter, mem_filter, mem_univ, true_and]
      exact and_comm

/-- Let `B` be a block of the partition with the cuts `G`. Replacing `B` by its parts before and
after the gap `k` gives the partition with the cuts `G ∪ {k}` if `k` lies inside `B`, and changes
nothing otherwise. -/
private theorem erase_union_blocksIn (G : Finset (Fin n)) (k : Fin n) {B : Finset (Fin (n + 1))}
    (hB : B ∈ blocks G) : (blocks G).erase B ∪ blocksIn B {k} =
      if k ∈ innerCuts B then blocks (insert k G) else blocks G := by
  split_ifs with hk
  · rw [blocks_eq_biUnion (subset_insert k G), ← insert_erase hB, biUnion_insert, insert_erase hB,
      union_comm]
    congr 1
    · rw [blocksIn_eq_blocksIn_inter hB (insert k G)]
      congr 1
      ext l
      simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro rfl
        exact ⟨.inl rfl, hk⟩
      · rintro ⟨h | h, hl⟩
        · exact h
        · exact absurd hl (disjoint_left.1 (disjoint_innerCuts hB) h)
    · have h : ∀ D ∈ (blocks G).erase B, blocksIn D (insert k G) = {D} := by
        intro D hD
        have hD' := mem_of_mem_erase hD
        have h1 : insert k G ∩ innerCuts D = ∅ := by
          ext l
          simp only [mem_inter, mem_insert, notMem_empty, iff_false, not_and]
          rintro (rfl | h) hl
          · simp only [innerCuts, mem_filter, mem_univ, true_and] at hk hl
            exact ne_of_mem_erase hD (eq_of_mem_blocksIn hD' hB hl.1 hk.1)
          · exact disjoint_left.1 (disjoint_innerCuts hD') h hl
        rw [blocksIn_eq_blocksIn_inter hD', h1, blocksIn_empty (nonempty_of_mem_blocksIn hD')]
      rw [biUnion_congr rfl h, biUnion_singleton_eq_self]
  · rw [blocksIn_singleton_of_notMem hB hk, union_comm, ← insert_eq, insert_erase hB]

/-- The gap `k` lies inside exactly one block of the partition with the cuts `G` if `k ∉ G`, and
inside no block if `k ∈ G`. -/
private theorem sum_blocks_ite (G : Finset (Fin n)) (k : Fin n) (c : ℝ) :
    ∑ B ∈ blocks G, (if k ∈ innerCuts B then c else 0) = if k ∈ G then 0 else c := by
  split_ifs with hk
  · exact sum_eq_zero fun B hB => ite_eq_right fun h => disjoint_left.1 (disjoint_innerCuts hB) hk h
  · have h1 : k ∈ (blocks G).biUnion innerCuts := by
      rw [biUnion_innerCuts_blocks]
      simp [hk]
    obtain ⟨B, hB, hkB⟩ := mem_biUnion.1 h1
    rw [sum_eq_single_of_mem B hB, ite_eq_left hkB]
    intro D hD hne
    refine ite_eq_right fun hkD => hne ?_
    simp only [innerCuts, mem_filter, mem_univ, true_and] at hkB hkD
    exact eq_of_mem_blocksIn hD hB hkD.1 hkB.1

/-- Let the rates `ρ A` be nonnegative, and positive only for partitions with a single cut. Then a
sum over all partitions, weighted by the rates, is a sum over the gaps. -/
private theorem sum_rates {M : Type*} [AddCommGroup M] [Module ℝ M] {ρ : 𝓟 → ℝ}
    (hρ : ∀ A, 0 ≤ ρ A) (hs : ∀ A, 0 < ρ A → ∃ k : Fin n, A = pt {k}) (f : 𝓟 → M) :
    ∑ A : 𝓟, ρ A • f A = ∑ k : Fin n, ρ (pt {k}) • f (pt {k}) := by
  classical
  have hinj : Function.Injective fun k : Fin n => (pt {k} : 𝓟) := fun k l h =>
    singleton_injective (pt_injective h)
  rw [← sum_image (s := univ) (g := fun k : Fin n => (pt {k} : 𝓟))
    (f := fun A => ρ A • f A) hinj.injOn]
  refine (sum_subset (subset_univ _) fun A _ hA => ?_).symm
  have h0 : ρ A = 0 := by
    refine le_antisymm (not_lt.1 fun h => hA ?_) (hρ A)
    obtain ⟨k, rfl⟩ := hs A h
    exact mem_image_of_mem _ (mem_univ k)
  rw [h0, zero_smul]

open Classical in
/-- Let the rates `ρ A` be nonnegative, and positive only for partitions with a single cut. In the
partitioning process the partition with the cuts `G` passes to the one with the cuts `G ∪ {k}` at
the rate of the partition with the single cut `k`, for every `k ∉ G`; a gap `k ∈ G` contributes
nothing. -/
private theorem rate_row (ρ : 𝓟 → ℝ) (hρ : ∀ A, 0 ≤ ρ A)
    (hs : ∀ A, 0 < ρ A → ∃ k : Fin n, A = pt {k}) (G : Finset (Fin n)) (T : 𝓟) :
    ∑ B ∈ (pt G).parts, ∑ A : 𝓟, ρ A *
        ((if T.parts = (pt G).parts.erase B ∪ (A.restrict (subset_univ B)).parts
          then 1 else 0) - (if T = pt G then 1 else 0)) =
      ∑ k, ρ (pt {k}) *
        ((if T = pt (insert k G) then 1 else 0) - (if T = pt G then 1 else 0)) := by
  have hsum : ∀ f : 𝓟 → ℝ, ∑ A : 𝓟, ρ A * f A = ∑ k : Fin n, ρ (pt {k}) * f (pt {k}) :=
    sum_rates hρ hs
  simp only [hsum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum]
  congr 1
  have h1 : ∀ B ∈ (pt G).parts,
      (if T.parts = (pt G).parts.erase B ∪ ((pt {k}).restrict (subset_univ B)).parts
        then (1 : ℝ) else 0) - (if T = pt G then 1 else 0) =
      if k ∈ innerCuts B then
        (if T = pt (insert k G) then 1 else 0) - (if T = pt G then 1 else 0) else 0 := by
    intro B hB
    have h2 : ∀ H : Finset (Fin n), T.parts = blocks H ↔ T = pt H := fun H =>
      ⟨fun h => Finpartition.ext h, fun h => by rw [h, pt_parts]⟩
    rw [restrict_parts, pt_parts, erase_union_blocksIn G k hB]
    by_cases hk : k ∈ innerCuts B
    · rw [ite_eq_left hk, ite_eq_left hk]
      simp only [h2]
    · rw [ite_eq_right hk, ite_eq_right hk]
      simp only [h2, sub_self]
  rw [sum_congr rfl h1, pt_parts, sum_blocks_ite]
  by_cases hk : k ∈ G
  · rw [ite_eq_left hk, insert_eq_of_mem hk, sub_self]
  · rw [ite_eq_right hk]

/-! ### The transition probabilities -/

/-- For `t ≥ 0` and `r k ≥ 0` this is the probability that the gap `k` is in the state it has in
`H`, after the time `t` from the state it has in `G`: a cut gap stays cut, and a gap that is not cut
stays so with the probability `exp(-t r k)`. The formula is used for all real `t` and `r k`. -/
private noncomputable def fac (r : Fin n → ℝ) (t : ℝ) (G H : Finset (Fin n)) (k : Fin n) : ℝ :=
  if k ∈ G then (if k ∈ H then 1 else 0)
  else if k ∈ H then 1 - Real.exp (-(t * r k)) else Real.exp (-(t * r k))

/-- The product of the numbers `fac r t G H k` over all gaps `k`. For `t ≥ 0` and `r ≥ 0` it is the
probability that every gap passes from its state in `G` to its state in `H` in the time `t`, if each
gap `k` is cut independently at the rate `r k`. -/
private noncomputable def wt (r : Fin n → ℝ) (t : ℝ) (G H : Finset (Fin n)) : ℝ :=
  ∏ k, fac r t G H k

private theorem wt_eq (r : Fin n → ℝ) (t : ℝ) (G H : Finset (Fin n)) :
    wt r t G H = if G ⊆ H then
      (∏ k ∈ H \ G, (1 - Real.exp (-(t * r k)))) * ∏ k ∈ Hᶜ, Real.exp (-(t * r k)) else 0 := by
  split_ifs with hGH
  · have h1 : ∀ k, fac r t G H k = (if k ∈ H \ G then 1 - Real.exp (-(t * r k)) else 1) *
        if k ∈ Hᶜ then Real.exp (-(t * r k)) else 1 := by
      intro k
      have := @hGH k
      simp only [fac, mem_sdiff, mem_compl]
      split_ifs <;> simp_all
    rw [wt, prod_congr rfl fun k _ => h1 k, prod_mul_distrib, prod_ite_mem, prod_ite_mem,
      univ_inter, univ_inter]
  · obtain ⟨k, hkG, hkH⟩ := not_subset.1 hGH
    exact prod_eq_zero (mem_univ k) (by simp [fac, hkG, hkH])

private theorem fac_nonneg {r : Fin n → ℝ} (hr : ∀ k, 0 ≤ r k) {t : ℝ} (ht : 0 ≤ t)
    (G H : Finset (Fin n)) (k : Fin n) : 0 ≤ fac r t G H k := by
  have h1 : Real.exp (-(t * r k)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := mul_nonneg ht (hr k); linarith)
  have h2 := Real.exp_pos (-(t * r k))
  unfold fac
  split_ifs <;> linarith

private theorem fac_zero (r : Fin n → ℝ) (G H : Finset (Fin n)) (k : Fin n) :
    fac r 0 G H k = if (k ∈ G ↔ k ∈ H) then 1 else 0 := by
  unfold fac
  split_ifs <;> simp_all

private theorem wt_zero (r : Fin n → ℝ) (G H : Finset (Fin n)) :
    wt r 0 G H = if H = G then 1 else 0 := by
  rw [wt, prod_congr rfl fun k _ => fac_zero r G H k]
  split_ifs with h
  · subst h
    simp
  · have h1 : ∃ k, ¬ (k ∈ G ↔ k ∈ H) := by
      by_contra hcon
      push Not at hcon
      exact h (Finset.ext fun k => (hcon k).symm)
    obtain ⟨k, hk⟩ := h1
    exact prod_eq_zero (mem_univ k) (ite_eq_right hk)

/-- The derivative in `t` of `fac r t G H k`. -/
private noncomputable def dfac (r : Fin n → ℝ) (t : ℝ) (G H : Finset (Fin n)) (k : Fin n) : ℝ :=
  if k ∈ G then 0
  else if k ∈ H then r k * Real.exp (-(t * r k)) else -(r k * Real.exp (-(t * r k)))

private theorem hasDerivAt_wt (r : Fin n → ℝ) (t : ℝ) (G H : Finset (Fin n)) :
    HasDerivAt (fun t => wt r t G H)
      (∑ k, (∏ j ∈ univ.erase k, fac r t G H j) * dfac r t G H k) t := by
  have h1 : ∀ k ∈ (univ : Finset (Fin n)),
      HasDerivAt (fun t => fac r t G H k) (dfac r t G H k) t := by
    intro k _
    have hq : HasDerivAt (fun t => Real.exp (-(t * r k))) (-(r k * Real.exp (-(t * r k)))) t := by
      have h2 : HasDerivAt (fun t : ℝ => -(t * r k)) (-(r k)) t := by
        simpa using ((hasDerivAt_id t).mul_const (r k)).fun_neg
      convert h2.exp using 1
      ring
    unfold fac dfac
    split_ifs
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · simpa using hq.const_sub 1
    · exact hq
  have h3 := HasDerivAt.fun_finsetProd h1
  simp only [smul_eq_mul] at h3
  exact h3

private theorem wt_insert (r : Fin n → ℝ) (t : ℝ) (G H : Finset (Fin n)) (k : Fin n) :
    wt r t (insert k G) H = (∏ j ∈ univ.erase k, fac r t G H j) * if k ∈ H then 1 else 0 := by
  rw [wt, ← prod_erase_mul _ _ (mem_univ k)]
  congr 1
  · refine prod_congr rfl fun j hj => ?_
    simp [fac, ne_of_mem_erase hj]
  · simp [fac]

/-- In `t`, the product `wt r t G H` has the derivative
`∑ k, r k * (wt r t (G ∪ {k}) H - wt r t G H)`. -/
private theorem hasDerivAt_wt_backward (r : Fin n → ℝ) (t : ℝ) (G H : Finset (Fin n)) :
    HasDerivAt (fun t => wt r t G H) (∑ k, r k * (wt r t (insert k G) H - wt r t G H)) t := by
  convert hasDerivAt_wt r t G H using 1
  refine sum_congr rfl fun k _ => ?_
  rw [wt_insert, wt, ← prod_erase_mul _ _ (mem_univ k)]
  unfold fac dfac
  split_ifs <;> ring

open Classical in
/-- Let the rates `ρ A` be nonnegative, and positive only for partitions with a single cut, and let
`Q` be the rate matrix of the partitioning process. For every real `t` the entry of
`ctmcTransition Q t = exp (t Q)` from the partition with the cuts `G` to `T` is the product over the
gaps if `T` is a partition into intervals, and `0` otherwise. -/
private theorem transition_eq {ρ : 𝓟 → ℝ} (hρ : ∀ A, 0 ≤ ρ A)
    (hs : ∀ A, 0 < ρ A → ∃ k : Fin n, A = pt {k}) {Q : Matrix 𝓟 𝓟 ℝ}
    (hQ : ∀ P T, Q P T = ∑ B ∈ P.parts, ∑ A : 𝓟, ρ A *
        ((if T.parts = P.parts.erase B ∪ (A.restrict (subset_univ B)).parts
          then 1 else 0) - (if T = P then 1 else 0))) (t : ℝ) (G : Finset (Fin n)) (T : 𝓟) :
    ctmcTransition Q t (pt G) T =
      ∑ H, wt (fun k => ρ (pt {k})) t G H * if T = pt H then 1 else 0 := by
  set r : Fin n → ℝ := fun k => ρ (pt {k}) with hr
  -- both sides solve the same linear system
  let v : (Finset (Fin n) → ℝ) →ₗ[ℝ] Finset (Fin n) → ℝ :=
    { toFun := fun y G => ∑ k, r k * (y (insert k G) - y G)
      map_add' := fun y z => by
        funext G
        simp only [Pi.add_apply, ← sum_add_distrib]
        exact sum_congr rfl fun k _ => by ring
      map_smul' := fun c y => by
        funext G
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun k _ => by ring }
  let vc := LinearMap.toContinuousLinearMap v
  have h1 : ∀ t, HasDerivAt (fun t G => ctmcTransition Q t (pt G) T)
      (vc fun G => ctmcTransition Q t (pt G) T) t := by
    intro t
    refine hasDerivAt_pi.2 fun G => ?_
    have h2 := hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_ctmcTransition_backward Q t) (pt G)) T
    convert h2 using 1
    change ∑ k, r k * (ctmcTransition Q t (pt (insert k G)) T - ctmcTransition Q t (pt G) T) = _
    rw [Matrix.mul_apply]
    simp only [hQ, rate_row ρ hρ hs G, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    simp only [mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_true]
    rfl
  have h3 : ∀ t, HasDerivAt (fun t G => ∑ H, wt r t G H * if T = pt H then (1 : ℝ) else 0)
      (vc fun G => ∑ H, wt r t G H * if T = pt H then 1 else 0) t := by
    intro t
    refine hasDerivAt_pi.2 fun G => ?_
    have h4 := HasDerivAt.fun_sum (u := univ) fun H _ =>
      (hasDerivAt_wt_backward r t G H).mul_const (if T = pt H then (1 : ℝ) else 0)
    convert h4 using 1
    change ∑ k, r k * (_ - _) = _
    simp only [sum_mul, ← sum_sub_distrib, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun H _ => sum_congr rfl fun k _ => by ring
  have h5 := ODE_solution_unique_univ (v := fun _ => vc) (s := fun _ => Set.univ) (t₀ := 0)
    (fun _ => vc.lipschitzWith.lipschitzOnWith) (fun t => ⟨h1 t, trivial⟩)
    (fun t => ⟨h3 t, trivial⟩)
    (by
      funext G
      simp only [ctmcTransition_zero, wt_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        sum_ite_eq', mem_univ, ite_true]
      exact if_congr eq_comm rfl rfl)
  exact congrFun (congrFun h5 t) G

/-! ### The recombination equation -/

private theorem fac_add (r : Fin n → ℝ) (t : ℝ) (k : Fin n) :
    fac r t ∅ univ k + fac r t ∅ ∅ k = 1 := by
  simp [fac]

/-- The weights `wt r t ∅ G` of all sets `G` of gaps add up to `1`. -/
private theorem sum_wt (r : Fin n → ℝ) (t : ℝ) : ∑ G, wt r t ∅ G = 1 := by
  have h1 := prod_add (fun k => fac r t ∅ univ k) (fun k => fac r t ∅ ∅ k)
    (univ : Finset (Fin n))
  rw [prod_congr rfl fun k _ => fac_add r t k, prod_const_one, powerset_univ] at h1
  rw [h1]
  refine sum_congr rfl fun G _ => ?_
  rw [wt, ← prod_sdiff (subset_univ G), mul_comm]
  congr 1
  · exact prod_congr rfl fun k hk => by simp [fac, hk]
  · refine prod_congr rfl fun k hk => ?_
    simp only [mem_sdiff, mem_univ, true_and] at hk
    simp [fac, hk]

/-- Let `f G` depend only on `G ∩ L` and `g G` only on `G ∩ U`, where `L` and `U` are disjoint. Then
the sum of `f G * g G` with the weights `wt r t ∅ G` is the product of the sums of `f G` and of
`g G` with these weights. -/
private theorem sum_wt_mul (r : Fin n → ℝ) (t : ℝ) {L U : Finset (Fin n)} (hLU : Disjoint L U)
    {f g : Finset (Fin n) → ℝ} (hf : ∀ G, f G = f (G ∩ L)) (hg : ∀ G, g G = g (G ∩ U)) :
    (∑ G, wt r t ∅ G * f G) * ∑ G, wt r t ∅ G * g G = ∑ G, wt r t ∅ G * (f G * g G) := by
  -- exchange the gaps in `U` between two independent sets
  let σ : Finset (Fin n) × Finset (Fin n) → Finset (Fin n) × Finset (Fin n) := fun p =>
    ((p.1 \ U) ∪ (p.2 ∩ U), (p.2 \ U) ∪ (p.1 ∩ U))
  have hσ : Function.Involutive σ := by
    intro p
    refine Prod.ext ?_ ?_ <;>
    · ext k
      simp only [σ, mem_union, mem_sdiff, mem_inter]
      tauto
  have h1 : ∀ p, wt r t ∅ (σ p).1 * wt r t ∅ (σ p).2 = wt r t ∅ p.1 * wt r t ∅ p.2 := by
    intro p
    simp only [wt, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    by_cases hk : k ∈ U
    · simp [σ, fac, hk, mul_comm]
    · simp [σ, fac, hk]
  have h2 : ∀ p, f (σ p).1 = f p.1 := by
    intro p
    rw [hf, hf p.1]
    congr 1
    ext k
    have : k ∈ L → k ∉ U := fun h => disjoint_left.1 hLU h
    simp only [σ, mem_union, mem_sdiff, mem_inter]
    tauto
  have h3 : ∀ p, g (σ p).1 = g p.2 := by
    intro p
    rw [hg, hg p.2]
    congr 1
    ext k
    simp only [σ, mem_union, mem_sdiff, mem_inter]
    tauto
  calc (∑ G, wt r t ∅ G * f G) * ∑ G, wt r t ∅ G * g G
      = ∑ p : Finset (Fin n) × Finset (Fin n),
          wt r t ∅ p.1 * wt r t ∅ p.2 * (f p.1 * g p.2) := by
        rw [sum_mul_sum, ← univ_product_univ, sum_product]
        exact sum_congr rfl fun G _ => sum_congr rfl fun H _ => by ring
    _ = ∑ p, wt r t ∅ (σ p).1 * wt r t ∅ (σ p).2 * (f (σ p).1 * g (σ p).1) :=
        sum_congr rfl fun p _ => by rw [h1, h2, h3]
    _ = ∑ p : Finset (Fin n) × Finset (Fin n),
          wt r t ∅ p.1 * wt r t ∅ p.2 * (f p.1 * g p.1) :=
        Equiv.sum_comp hσ.toPerm fun p : Finset (Fin n) × Finset (Fin n) =>
          wt r t ∅ p.1 * wt r t ∅ p.2 * (f p.1 * g p.1)
    _ = (∑ G, wt r t ∅ G * (f G * g G)) * ∑ G, wt r t ∅ G := by
        rw [sum_mul_sum, ← univ_product_univ, sum_product]
        exact sum_congr rfl fun G _ => sum_congr rfl fun H _ => by ring
    _ = _ := by rw [sum_wt, mul_one]

open Domains.Biology.PopulationGenetics.SingleCrossoverDiscrete

/-- Let the vector `p` have the total mass `1`. The sum of the vectors `R_G(p)` with the weights
`wt r t ∅ G`, recombined at the gap `k`, is the sum of the vectors `R_{G ∪ {k}}(p)` with the same
weights. -/
private theorem recombinator_mixture [∀ i, DecidableEq (X i)] {p : (∀ i, X i) → ℝ}
    (hp : ∑ y, p y = 1) (r : Fin n → ℝ) (t : ℝ) (k : Fin n) :
    recombinator {k} (∑ G, wt r t ∅ G • recombinator G p) =
      ∑ G, wt r t ∅ G • recombinator (insert k G) p := by
  funext x
  have hB : ∀ B ∈ blocks ({k} : Finset (Fin n)), ∀ G : Finset (Fin n),
      marginalAt B (recombinator G p) x = marginalAt B (recombinator (G ∩ innerCuts B) p) x := by
    intro B hB G
    rw [marginalAt_recombinator, marginalAt_recombinator, prod_marginalAt_inter hp,
      prod_marginalAt_inter hp, subRecombinator, subRecombinator, blocksIn_eq_blocksIn_inter hB]
  have hlow : lowerPart k univ ∈ blocks ({k} : Finset (Fin n)) := by simp [blocks_singleton]
  have hup : upperPart k univ ∈ blocks ({k} : Finset (Fin n)) := by simp [blocks_singleton]
  have hdisj : Disjoint (innerCuts (lowerPart k (univ : Finset (Fin (n + 1)))))
      (innerCuts (upperPart k (univ : Finset (Fin (n + 1))))) :=
    disjoint_innerCuts_of_mem_blocksIn hlow hup (lowerPart_ne_upperPart (mem_innerCuts_univ k))
  rw [recombinator_singleton, marginalAt_sum, marginalAt_sum, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_apply]
  simp only [marginalAt_smul, Pi.smul_apply, smul_eq_mul]
  rw [sum_wt_mul r t hdisj (hB _ hlow) (hB _ hup)]
  refine sum_congr rfl fun G _ => ?_
  rw [recombinator_insert hp, recombinator_singleton]

/-- Let the vector `p` have the total mass `1`. The sum `ω_t` of the vectors `R_G(p)` with the
weights `wt r t ∅ G` solves `ω' = ∑ k, r k • (R_k(ω) - ω)`. -/
private theorem hasDerivAt_mixture [∀ i, DecidableEq (X i)] {p : (∀ i, X i) → ℝ}
    (hp : ∑ y, p y = 1) (r : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun t => ∑ G, wt r t ∅ G • recombinator G p)
      (∑ k, r k • (recombinator {k} (∑ G, wt r t ∅ G • recombinator G p) -
        ∑ G, wt r t ∅ G • recombinator G p)) t := by
  have h1 := HasDerivAt.fun_sum (u := univ) fun G _ =>
    (hasDerivAt_wt r t ∅ G).smul_const (recombinator G p)
  convert h1 using 1
  simp only [recombinator_mixture hp, ← sum_sub_distrib, ← smul_sub, sum_smul, smul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun G k =>
    ((∏ j ∈ univ.erase k, fac r t ∅ G j) * dfac r t ∅ G k) • recombinator G p)]
  refine sum_congr rfl fun k _ => ?_
  -- compare the sets with and without the gap `k`
  set c : Finset (Fin n) → ℝ := fun G => ∏ j ∈ univ.erase k, fac r t ∅ G j with hc
  have hck : ∀ G, c (insert k G) = c G := fun G =>
    prod_congr rfl fun j hj => by simp [fac, ne_of_mem_erase hj]
  have hsplit : ∀ φ : Finset (Fin n) → (∀ i, X i) → ℝ,
      ∑ G, φ G = ∑ G with k ∉ G, (φ G + φ (insert k G)) := by
    intro φ
    rw [← sum_filter_add_sum_filter_not univ (fun G : Finset (Fin n) => k ∉ G) φ, sum_add_distrib]
    congr 1
    refine (sum_nbij' (fun G => insert k G) (fun G => G.erase k) ?_ ?_ ?_ ?_ ?_).symm
    · intro G _
      simp
    · intro G _
      simp
    · intro G hG
      simp only [mem_filter, mem_univ, true_and] at hG
      exact erase_insert hG
    · intro G hG
      simp only [mem_filter, mem_univ, true_and, not_not] at hG
      exact insert_erase hG
    · intro G _
      rfl
  rw [hsplit, hsplit]
  refine sum_congr rfl fun G hG => ?_
  simp only [mem_filter, mem_univ, true_and] at hG
  have h2 : wt r t ∅ G = c G * Real.exp (-(t * r k)) := by
    rw [wt, ← prod_erase_mul _ _ (mem_univ k)]
    congr 1
    simp [fac, hG]
  have h3 : ∏ j ∈ univ.erase k, fac r t ∅ G j = c G := rfl
  have h4 : ∏ j ∈ univ.erase k, fac r t ∅ (insert k G) j = c G := hck G
  rw [insert_idem, sub_self, smul_zero, smul_zero, add_zero, h3, h4, h2]
  simp only [dfac, notMem_empty, ite_false, hG, mem_insert_self, ite_true]
  module

open Classical in
/-- **Explicit solution for single-crossover recombination.** On a nonempty finite line of
sites, the interval partitions correspond bijectively to sets of gaps: $\mathcal S(G)$ is
the interval partition whose neighbouring sites lie in different blocks exactly at the gaps
in $G$. Write $\mathcal A_k=\mathcal S(\{k\})$. The partition rates are nonnegative, and
only the single-cut partitions $\mathcal A_k$ may have positive rate. The finite allele
sets allow each block marginal of the initial law $\omega_0$ to be computed by a finite sum.

Starting from one block, the partitioning process assigns zero probability to noninterval
partitions. Given any cut set observed with positive probability, existing cuts persist and
each remaining gap $k$ independently stays uncut for a further time $t\ge 0$ with probability
$q_k(t)=\exp(-t\varrho(\mathcal A_k))$. In particular, the probability of cut set $G$ at
time $t$ from the one-block partition is
$w_t(G)=\bigl(\prod_{k\in G}(1-q_k(t))\bigr)\bigl(\prod_{k\notin G}q_k(t)\bigr)$.

Writing $R_{\mathcal C}(p)=\bigotimes_{B\in\mathcal C}p^B$ for the product of block
marginals, the mean of $R_{\mathcal C}(\omega_0)$ under the partitioning process is the
probability law $\omega_t=\sum_G w_t(G)R_{\mathcal S(G)}(\omega_0)$. It starts at
$\omega_0$ and solves the recombination equation, with a right derivative at zero.

Source: E. Baake and M. Baake, “Ancestral lines under recombination”, in
*Probabilistic Structures in Evolution* (2021), doi:10.4171/ECR/17-1/17; locations in
arXiv:2002.08658v1, §4, Corollary 4.2. -/
theorem explicit_solution_of_single_crossover
    (p₀ : StdSimplex ℝ (∀ i, X i)) :
    let isInterval (C : 𝓟) : Prop :=
      ∀ B ∈ C.parts, Set.OrdConnected (B : Set (Fin (n + 1)))
    let cuts (C : 𝓟) : Finset (Fin n) :=
      univ.filter fun k : Fin n => C.part k.castSucc ≠ C.part k.succ
    let R (C : 𝓟) (p : (∀ i, X i) → ℝ) (x : ∀ i, X i) : ℝ :=
      ∏ B ∈ C.parts, marginalAt B p x
    ∃ e : Finset (Fin n) ≃ {C : 𝓟 // isInterval C},
      let S (G : Finset (Fin n)) : 𝓟 := (e G).1
      (∀ G, cuts (S G) = G) ∧
      ∀ (ρ : 𝓟 → ℝ) (_hρ : ∀ A, 0 ≤ ρ A)
          (_hsingle : ∀ A, 0 < ρ A → ∃ k : Fin n, A = S {k}),
        let Q : Matrix 𝓟 𝓟 ℝ := Matrix.of fun P T =>
          ∑ B ∈ P.parts, ∑ A : 𝓟, ρ A *
            ((if T.parts = P.parts.erase B ∪ (A.restrict (subset_univ B)).parts
              then 1 else 0) - (if T = P then 1 else 0))
        let a (t : ℝ) (C : 𝓟) : ℝ := ctmcTransition Q t ⊤ C
        let q (t : ℝ) (k : Fin n) : ℝ := Real.exp (-(t * ρ (S {k})))
        let w (t : ℝ) (G H : Finset (Fin n)) : ℝ :=
          if G ⊆ H then
            (∏ k ∈ H \ G, (1 - q t k)) * (∏ k ∈ Hᶜ, q t k)
          else 0
        let ω (t : ℝ) := ∑ C : 𝓟, a t C • R C p₀.weights
        ω 0 = p₀.weights ∧
          ∀ t : ℝ, 0 ≤ t →
            (∀ C : 𝓟, a t C = if isInterval C then w t ∅ (cuts C) else 0) ∧
            (∀ (u : ℝ) (G H : Finset (Fin n)), 0 ≤ u → 0 < a u (S G) →
              ctmcTransition Q t (S G) (S H) = w t G H) ∧
            ω t = (∑ G : Finset (Fin n), w t ∅ G • R (S G) p₀.weights) ∧
            (∀ x, 0 ≤ ω t x) ∧ (∑ x, ω t x = 1) ∧
            HasDerivWithinAt ω (∑ A : 𝓟, ρ A • (R A (ω t) - ω t)) (Set.Ici 0) t := by
  classical
  intro isInterval cuts R
  let e : Finset (Fin n) ≃ {C : 𝓟 // isInterval C} :=
    { toFun := fun G => ⟨pt G, ordConnected_pt G⟩
      invFun := fun C => cuts C.1
      left_inv := fun G => by
        ext k
        simp only [cuts, mem_filter, mem_univ, true_and]
        exact mem_iff_part_ne G k
      right_inv := fun C => Subtype.ext (pt_cuts C.2 fun k => by simp [cuts]) }
  have hcuts : ∀ G, cuts (pt G) = G := e.left_inv
  refine ⟨e, hcuts, fun ρ hρ hs => ?_⟩
  intro Q a q w ω
  set r : Fin n → ℝ := fun k => ρ (pt {k})
  have htr : ∀ t G T, ctmcTransition Q t (pt G) T =
      ∑ H, wt r t G H * if T = pt H then 1 else 0 := transition_eq hρ hs fun _ _ => rfl
  have hw : ∀ t G H, w t G H = wt r t G H := fun t G H => by
    rw [wt_eq]
    exact if_congr Iff.rfl rfl rfl
  have hGH : ∀ t G H, ctmcTransition Q t (pt G) (pt H) = wt r t G H := fun t G H => by
    rw [htr]
    simp [pt_injective.eq_iff]
  have ha : ∀ t C, a t C = ∑ H, wt r t ∅ H * if C = pt H then 1 else 0 := fun t C => by
    change ctmcTransition Q t ⊤ C = _
    rw [← pt_empty, htr]
  have hω : ∀ t, ω t = ∑ G, wt r t ∅ G • recombinator G p₀.weights := fun t => by
    change ∑ C, a t C • R C p₀.weights = _
    simp only [ha, sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun G _ => ?_
    simp only [mul_ite, mul_one, mul_zero, ite_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
    rfl
  have hp : ∑ y, p₀.weights y = 1 := by
    rw [← p₀.total, Finsupp.sum_fintype _ _ fun _ => rfl]
  refine ⟨?_, fun t ht => ⟨fun C => ?_, fun u G H _ _ => ?_, ?_, fun x => ?_, ?_, ?_⟩⟩
  · rw [hω]
    simp only [wt_zero, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, ite_true]
    exact recombinator_empty _
  · rw [ha]
    split_ifs with hC
    · have h1 : pt (cuts C) = C := congrArg Subtype.val (e.right_inv ⟨C, hC⟩)
      rw [hw]
      conv_lhs => rw [← h1]
      simp [pt_injective.eq_iff]
    · refine sum_eq_zero fun H _ => ?_
      rw [ite_eq_right, mul_zero]
      rintro rfl
      exact hC (ordConnected_pt H)
  · rw [hw]
    exact hGH t G H
  · rw [hω]
    exact sum_congr rfl fun G _ => by rw [hw]; rfl
  · rw [hω, Finset.sum_apply]
    refine sum_nonneg fun G _ => mul_nonneg ?_ (recombinator_nonneg (fun y => p₀.nonneg y) G x)
    exact prod_nonneg fun k _ => fac_nonneg (fun k => hρ _) ht _ _ k
  · rw [hω]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_comm]
    simp only [← mul_sum, sum_recombinator hp, mul_one]
    exact sum_wt r t
  · have h1 := hasDerivAt_mixture hp r t
    have h2 : ω = fun t => ∑ G, wt r t ∅ G • recombinator G p₀.weights := funext hω
    rw [h2]
    convert h1.hasDerivWithinAt using 1
    exact sum_rates hρ hs fun A => R A _ - _

end WantedExt.Biology.SingleCrossoverRecombinationWanted
