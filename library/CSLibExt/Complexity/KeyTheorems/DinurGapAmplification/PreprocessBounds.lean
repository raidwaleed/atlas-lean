/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.DinurGapAmplification.Regular
public import CSLibExt.Complexity.KeyTheorems.DinurGapAmplification.BuildExpander
import MathlibExt.Combinatorics.SimpleGraph.SpectralBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral estimates for preprocessing

Each variable's copies form an expander with equality constraints. A second expander acts
on all vertices with unrestricted tables; the disjoint union of the clouds and the original
matching need not have a spectral gap.

Source: I. Dinur, *The PCP Theorem by Gap Amplification*, ECCC TR05-046,
original version of 16 April 2005, §3.1.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification.Internal

open MathlibExt.Combinatorics MathlibExt.Combinatorics.SpectralExpander
open Matrix Finset

variable {V L R : Type} {D : ℕ}

@[expose] public def overlay (G : RotationMap V L) (H : RotationMap V R) :
    RotationMap V (L ⊕ R) where
  rot p := match p.2 with
    | .inl i => ((G.rot (p.1, i)).1, .inl (G.rot (p.1, i)).2)
    | .inr i => ((H.rot (p.1, i)).1, .inr (H.rot (p.1, i)).2)
  rot_rot := by
    rintro ⟨v, i | j⟩ <;> simp [G.rot_rot, H.rot_rot]

variable [Fintype V] [DecidableEq V]

public theorem overlay_bound [Fintype L] {G : RotationMap V (Fin D)} (H : RotationMap V L)
    (h : G.IsNDLambdaGraph (2 / 5)) (hL : Fintype.card L = D + 2) (hd : 4 ≤ D) :
    IsSpectralBound (overlay G H).adjMatrix (2 * (D : ℝ) + 1) := by
  intro f hf
  have he (v : V) : ((overlay G H).adjMatrix *ᵥ f) v =
      (G.adjMatrix *ᵥ f) v + (H.adjMatrix *ᵥ f) v := by
    simp only [RotationMap.adjMatrix_mulVec_apply, Fintype.sum_sum_type, overlay]
  have ha := h.2 f hf
  have hb := H.isNDLambdaGraph_one.2 f hf
  rw [Fintype.card_fin] at ha
  rw [hL, Nat.cast_add, Nat.cast_ofNat, mul_one] at hb
  have hn : 0 ≤ f ⬝ᵥ f := Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)
  calc
    _ ≤ 2 * ((G.adjMatrix *ᵥ f) ⬝ᵥ (G.adjMatrix *ᵥ f) +
          (H.adjMatrix *ᵥ f) ⬝ᵥ (H.adjMatrix *ᵥ f)) := by
      unfold dotProduct
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [he]
      nlinarith [sq_nonneg ((G.adjMatrix *ᵥ f) v - (H.adjMatrix *ᵥ f) v)]
    _ ≤ 2 * (((D : ℝ) * (2 / 5)) ^ 2 * (f ⬝ᵥ f) + (D + 2 : ℝ) ^ 2 * (f ⬝ᵥ f)) :=
      mul_le_mul_of_nonneg_left (add_le_add ha hb) (by norm_num)
    _ ≤ _ := by
      rw [← add_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hn
      have hD : (4 : ℝ) ≤ D := by exact_mod_cast hd
      nlinarith

private theorem small_class [Nonempty V] (G : RotationMap V (Fin D))
    (h : G.IsNDLambdaGraph (2 / 5)) (hd : 0 < D) (A : Finset V)
    (ha : 2 * A.card ≤ Fintype.card V) :
    A.card ≤ 10 * (univ.filter fun e : V × Fin D => e.1 ∈ A ∧ (G.rot e).1 ∉ A).card := by
  classical
  let z (x : V) := if x ∈ A then (1 : ℝ) else 0
  have hz : ∑ x, z x = (A.card : ℝ) := by simp [z]
  have hzz : z ⬝ᵥ z = (A.card : ℝ) := by simp [z, dotProduct]
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have hh := dotProduct_mulVec_le_of_isSpectralBound (by rw [Fintype.card_fin]; positivity)
    G.adjMatrix_mulVec_one h.2 z z
  simp only [Fintype.card_fin, hz, hzz] at hh
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hA : (2 : ℝ) * A.card ≤ Fintype.card V := by exact_mod_cast ha
  have hx : (D : ℝ) * A.card * A.card / Fintype.card V ≤ D * (A.card : ℝ) / 2 := by
    rw [div_le_iff₀ hn]
    nlinarith [mul_le_mul_of_nonneg_left hA (show 0 ≤ (D : ℝ) * A.card by positivity)]
  let out := univ.filter fun e : V × Fin D => e.1 ∈ A ∧ (G.rot e).1 ∉ A
  have hcut : (out.card : ℝ) = (D : ℝ) * A.card - z ⬝ᵥ (G.adjMatrix *ᵥ z) := by
    have ht : (out.card : ℝ) = ∑ x, ∑ i : Fin D, (z x - z x * z (G.rot (x, i)).1) := by
      unfold out
      rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [z]
      split_ifs <;> simp_all
    rw [ht, ← hz]
    simp only [dotProduct, RotationMap.adjMatrix_mulVec_apply, Finset.sum_sub_distrib,
      Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  have hle : (A.card : ℝ) ≤ 10 * out.card := by
    nlinarith [le_mul_of_one_le_left (Nat.cast_nonneg A.card) hD]
  exact_mod_cast hle

-- One letter covers all but at most ten sites per disagreeing directed edge.
public theorem cloud_round [Nonempty V] [Finite L] [Nonempty L] [DecidableEq L]
    (G : RotationMap V (Fin D)) (h : G.IsNDLambdaGraph (2 / 5)) (hd : 0 < D) (a : V → L) :
    ∃ s, (univ.filter fun v => a v ≠ s).card ≤
      10 * (univ.filter fun e : V × Fin D => a e.1 ≠ a (G.rot e).1).card := by
  let := Fintype.ofFinite L
  let A (s : L) := univ.filter fun v => a v = s
  let out (s : L) := univ.filter fun e : V × Fin D => e.1 ∈ A s ∧ (G.rot e).1 ∉ A s
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image univ (fun i => (A i).card) univ_nonempty
  refine ⟨s, ?_⟩
  have hb (i : L) (hi : i ≠ s) : (A i).card ≤ 10 * (out i).card := by
    apply small_class G h hd
    have hdj : Disjoint (A i) (A s) := Finset.disjoint_left.mpr fun x hx hy => hi
      (((Finset.mem_filter.mp hx).2 : a x = i).symm.trans (Finset.mem_filter.mp hy).2)
    have hcard := Finset.card_le_univ (A i ∪ A s)
    rw [Finset.card_union_of_disjoint hdj] at hcard
    have := hs i (Finset.mem_univ _)
    omega
  have hout : (∑ i, (out i).card) =
      (univ.filter fun e : V × Fin D => a e.1 ≠ a (G.rot e).1).card := by
    simp only [out, A, mem_filter, mem_univ, true_and, Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_eq_single (a e.1)]
    · simp [ne_comm]
    · intro b _ hne
      simp [Ne.symm hne]
    · simp
  have hin : (∑ i, if i = s then 0 else (A i).card) = (univ.filter fun v => a v ≠ s).card := by
    have he (i : L) : (if i = s then 0 else (A i).card) =
        ∑ v, if i ≠ s ∧ a v = i then 1 else 0 := by
      by_cases hi : i = s
      · simp [hi]
      · rw [ite_eq_right hi]
        unfold A
        rw [Finset.card_filter]
        exact Finset.sum_congr rfl (fun v _ => by simp [hi])
    simp only [he, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single (a v)]
    · simp
    · intro b _ hne
      simp [Ne.symm hne]
    · simp
  rw [← hin, ← hout, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hi
  · exact Nat.zero_le _
  · exact hb i hi

end MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification.Internal
