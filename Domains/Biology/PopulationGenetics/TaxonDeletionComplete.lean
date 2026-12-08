/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TaxonDeletion

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent taxon deletion commutes with the multispecies coalescent

Nute, Chou, Molloy and Warnow (2018, Lemma 2) show that when the set of taxa present for a gene
is independent of its gene tree, the observed gene tree (the gene tree restricted to the present
taxa) has the law of the multispecies coalescent on the species tree restricted to the present
taxa, whichever of the gene tree and the set of present taxa is generated first. Given the set
`Y` of present taxa, this is the statement below for that `Y`.

Source: M. Nute, J. Chou, E. K. Molloy and T. Warnow, "The performance of coalescent-based species
tree estimation methods under models of missing data", BMC Genomics 19 (Suppl. 5) (2018) 286,
Lemma 2.
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.TaxonDeletionWanted

open MeasureTheory Finset
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanBlockCounting
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Domains.Biology.PopulationGenetics.TaxonDeletion

/-! ### ODE uniqueness and Tavaré probability derivatives -/

private lemma eq_zero_of_hasDerivAt_neg_mul {c : ℝ} {f : ℝ → ℝ}
    (h0 : f 0 = 0) (hd : ∀ t, HasDerivAt f (-(c * f t)) t) (t : ℝ) : f t = 0 := by
  have hprod : ∀ s, HasDerivAt (fun u => Real.exp (c * u) * f u) 0 s := by
    intro s
    have he : HasDerivAt (fun u => Real.exp (c * u)) (Real.exp (c * s) * c) s := by
      have hlin : HasDerivAt (fun u : ℝ => c * u) c s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul c
      exact hlin.exp
    have hm := he.mul (hd s)
    convert hm using 1
    ring
  have hconst := is_const_of_deriv_eq_zero
    (fun s => (hprod s).differentiableAt) (fun s => (hprod s).deriv) t 0
  simp only [mul_zero, Real.exp_zero, h0] at hconst
  exact (mul_eq_zero.mp hconst).resolve_left (Real.exp_pos _).ne'

private lemma perm_toFinset_eq {α : Type*} [DecidableEq α] {l₁ l₂ : List α}
    (h : l₁.Perm l₂) : l₁.toFinset = l₂.toFinset := by
  ext x
  simp [h.mem_iff]

private lemma tavareProb_zero {m j : ℕ} (hj : j ∈ Icc 1 m) :
    tavareProb m j 0 = if j = m then 1 else 0 := by
  obtain ⟨hj1, hjm⟩ := mem_Icc.mp hj
  have h := exp_blockCountingGenerator_apply m 0 (Fin.last m) ⟨j, by omega⟩ hj1 (by
    change j ≤ m; exact hjm)
  simp only [Fin.val_last, zero_smul, NormedSpace.exp_zero] at h
  rw [← h, Matrix.one_apply]
  split_ifs with h1 h2
  · rfl
  · exact (h2 (congrArg Fin.val h1).symm).elim
  · exact (h1 (Fin.ext (by simp [*]))).elim
  · rfl

private lemma tavareProb_one (t : ℝ) : tavareProb 1 1 t = 1 := by
  have h := sum_tavareProb (m := 1) le_rfl t
  simpa using h

private lemma hasDerivAt_tavareProb {L j : ℕ} (hj : j ∈ Icc 1 (L + 2)) (t : ℝ) :
    HasDerivAt (fun s => tavareProb (L + 2) j s)
      (((L + 2).choose 2 : ℝ) *
        ((if j ≤ L + 1 then tavareProb (L + 1) j t else 0) - tavareProb (L + 2) j t)) t := by
  open scoped Matrix.Norms.Operator in
  let G := blockCountingGenerator (L + 2)
  let iM : Fin (L + 3) := Fin.last (L + 2)
  let iJ : Fin (L + 3) := ⟨j, by have := (mem_Icc.mp hj).2; omega⟩
  have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
  have hjm : j ≤ L + 2 := (mem_Icc.mp hj).2
  have hexp_eq : ∀ s : ℝ, tavareProb (L + 2) j s = NormedSpace.exp (s • G) iM iJ := fun s =>
    (exp_blockCountingGenerator_apply (L + 2) s iM iJ hj1 (by change j ≤ L + 2; exact hjm)).symm
  let eval : Matrix (Fin (L + 3)) (Fin (L + 3)) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M iM iJ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hd_mat : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • G))
      (G * NormedSpace.exp (t • G)) t := by
    have hcomm : NormedSpace.exp (t • G) * G = G * NormedSpace.exp (t • G) :=
      (Commute.smul_left (Commute.refl G) t).exp_left.eq
    rw [← hcomm]
    exact hasDerivAt_exp_smul_const G t
  have hd_entry := eval.hasFDerivAt.comp_hasDerivAt t hd_mat
  have hfun : (eval ∘ fun s : ℝ => NormedSpace.exp (s • G)) = fun s => tavareProb (L + 2) j s := by
    ext s; exact (hexp_eq s).symm
  rw [hfun] at hd_entry
  convert hd_entry using 1
  change _ = (G * NormedSpace.exp (t • G)) iM iJ
  rw [Matrix.mul_apply]
  let iPrev : Fin (L + 3) := ⟨L + 1, by omega⟩
  have hne : iPrev ≠ iM := by
    intro h; have := congrArg Fin.val h; dsimp [iPrev, iM] at this; omega
  have hsum : ∑ k : Fin (L + 3), G iM k * NormedSpace.exp (t • G) k iJ =
      G iM iPrev * NormedSpace.exp (t • G) iPrev iJ +
      G iM iM * NormedSpace.exp (t • G) iM iJ := by
    rw [← Finset.sum_subset (s₁ := {iPrev, iM}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hk1 : (k : ℕ) + 1 ≠ (iM : ℕ) := by
        intro h; apply hk.1; exact Fin.ext (by dsimp [iPrev, iM] at *; omega)
      have hk2 : k ≠ iM := hk.2
      simp [G, blockCountingGenerator, hk1, hk2]
  rw [hsum]
  have hGiM : G iM iM = -((L + 2).choose 2 : ℝ) := by
    simp [G, blockCountingGenerator, iM]
  have hGiP : G iM iPrev = ((L + 2).choose 2 : ℝ) := by
    simp [G, blockCountingGenerator, iM, iPrev]
  rw [hGiM, hGiP, ← hexp_eq t]
  have hprev : NormedSpace.exp (t • G) iPrev iJ =
      if j ≤ L + 1 then tavareProb (L + 1) j t else 0 := by
    by_cases hle : j ≤ L + 1
    · simp only [hle, ↓reduceIte]
      exact exp_blockCountingGenerator_apply (L + 2) t iPrev iJ hj1 (by
        change j ≤ L + 1; exact hle)
    · simp only [hle, ↓reduceIte]
      have hlt : iPrev < iJ := by change L + 1 < j; omega
      exact exp_smul_blockCountingGenerator_of_lt t hlt
  rw [hprev]
  ring

/-! ### Pair merging, first-step peeling of `randomJoining`, and `branchStep` ODE -/

private def pairMin {k : ℕ} (q : LineagePair k) : ℕ :=
  (q.1.map Fin.valEmbedding).min.getD 0

private def pairMax {k : ℕ} (q : LineagePair k) : ℕ :=
  (q.1.map Fin.valEmbedding).max.getD 0

private def mergePair {n k : ℕ} (bs : List (Finset (Fin n))) (q : LineagePair k) :
    List (Finset (Fin n)) :=
  mergeBlocks bs (pairMin q) (pairMax q)

private lemma pairMin_pairMax_of_lt {k : ℕ} {q : LineagePair k} {a b : Fin k}
    (hq : q.1 = {a, b}) (hlt : a < b) :
    pairMin q = a ∧ pairMax q = b := by
  have hmap : q.1.map Fin.valEmbedding = {(a : ℕ), (b : ℕ)} := by
    rw [hq, Finset.map_insert, Finset.map_singleton]; rfl
  have hle : (a : ℕ) ≤ (b : ℕ) := Nat.le_of_lt hlt
  have hmin : pairMin q = a := by
    simp only [pairMin, hmap, Finset.min_insert, Finset.min_singleton]
    rw [min_eq_left (WithTop.coe_le_coe.mpr hle)]
    rfl
  have hmax : pairMax q = b := by
    simp only [pairMax, hmap, Finset.max_insert, Finset.max_singleton]
    rw [max_eq_right (WithBot.coe_le_coe.mpr hle)]
    rfl
  exact ⟨hmin, hmax⟩

private lemma pairMin_lt_pairMax {k : ℕ} (q : LineagePair k) :
    pairMin q < pairMax q ∧ pairMax q < k := by
  obtain ⟨a, b, hab, hq⟩ := Finset.card_eq_two.mp q.2
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · obtain ⟨hmin, hmax⟩ := pairMin_pairMax_of_lt hq hlt
    rw [hmin, hmax]
    exact ⟨hlt, b.isLt⟩
  · have hq' : q.1 = {b, a} := by rw [hq, Finset.pair_comm]
    obtain ⟨hmin, hmax⟩ := pairMin_pairMax_of_lt hq' hgt
    rw [hmin, hmax]
    exact ⟨hgt, a.isLt⟩

private lemma pair_eq_min_max {k : ℕ} (q : LineagePair k) :
    q.1 = {⟨pairMin q, lt_trans (pairMin_lt_pairMax q).1 (pairMin_lt_pairMax q).2⟩,
      ⟨pairMax q, (pairMin_lt_pairMax q).2⟩} := by
  obtain ⟨a, b, hab, hq⟩ := Finset.card_eq_two.mp q.2
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · obtain ⟨hmin, hmax⟩ := pairMin_pairMax_of_lt hq hlt
    ext x
    simp [hq, hmin, hmax]
  · have hq' : q.1 = {b, a} := by rw [hq, Finset.pair_comm]
    obtain ⟨hmin, hmax⟩ := pairMin_pairMax_of_lt hq' hgt
    ext x
    simp [hq', hmin, hmax]

private lemma mergeBlocks_length {n : ℕ} {bs : List (Finset (Fin n))} {a b : ℕ}
    (hb : b < bs.length) :
    (mergeBlocks bs a b).length = bs.length - 1 := by
  simp only [mergeBlocks]
  rw [List.length_eraseIdx_of_lt (by simpa using hb), List.length_set]

private lemma mergePair_length {n k : ℕ} {bs : List (Finset (Fin n))}
    (hbs : bs.length = k) (q : LineagePair k) :
    (mergePair bs q).length = k - 1 := by
  rw [mergePair, mergeBlocks_length (hbs ▸ (pairMin_lt_pairMax q).2), hbs]

private lemma perm_getElem_cons_eraseIdx {α : Type*} :
    ∀ (l : List α) {i : ℕ} (hi : i < l.length), l.Perm (l[i] :: l.eraseIdx i)
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => List.Perm.refl _
  | a :: t, i + 1, hi => by
    have hi' : i < t.length := Nat.lt_of_succ_lt_succ hi
    exact ((perm_getElem_cons_eraseIdx t hi').cons a).trans (List.Perm.swap _ _ _)

private lemma mergeBlocks_perm_cons {n : ℕ} {bs : List (Finset (Fin n))} {a b : ℕ}
    (hab : a < b) (hb : b < bs.length) :
    (mergeBlocks bs a b).Perm
      ((bs[a] ∪ bs[b]) :: ((bs.eraseIdx b).eraseIdx a)) ∧
    bs.Perm (bs[a] :: bs[b] :: ((bs.eraseIdx b).eraseIdx a)) := by
  have ha : a < bs.length := lt_trans hab hb
  have ha_er : a < (bs.eraseIdx b).length := by
    rw [List.length_eraseIdx_of_lt hb]; omega
  have hget_a : (bs.eraseIdx b)[a]'ha_er = bs[a] := List.getElem_eraseIdx_of_lt ha_er hab
  have h1 : bs.Perm (bs[b] :: bs.eraseIdx b) := perm_getElem_cons_eraseIdx bs hb
  have h2 : (bs.eraseIdx b).Perm (bs[a] :: (bs.eraseIdx b).eraseIdx a) := by
    rw [← hget_a]
    exact perm_getElem_cons_eraseIdx (bs.eraseIdx b) ha_er
  have hbs_perm : bs.Perm (bs[a] :: bs[b] :: ((bs.eraseIdx b).eraseIdx a)) :=
    h1.trans ((h2.cons _).trans (List.Perm.swap _ _ _))
  have hset_er : (bs.set a (bs.getD a ∅ ∪ bs.getD b ∅)).eraseIdx b =
      (bs.eraseIdx b).set a (bs[a] ∪ bs[b]) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha,
      List.getElem?_eq_getElem hb, Option.getD_some]
    exact List.eraseIdx_set_gt hab
  have hmerge_perm : (mergeBlocks bs a b).Perm
      ((bs[a] ∪ bs[b]) :: ((bs.eraseIdx b).eraseIdx a)) := by
    rw [mergeBlocks, hset_er]
    have hlen : a < ((bs.eraseIdx b).set a (bs[a] ∪ bs[b])).length := by
      simpa using ha_er
    have h3 := perm_getElem_cons_eraseIdx ((bs.eraseIdx b).set a (bs[a] ∪ bs[b])) hlen
    simp only [List.getElem_set_self, List.eraseIdx_set_eq] at h3
    exact h3
  exact ⟨hmerge_perm, hbs_perm⟩

private lemma valEmbedding_map_cast {a b : ℕ} (hab : a = b) (q : LineagePair a) :
    (cast (congrArg LineagePair hab) q).1.map Fin.valEmbedding = q.1.map Fin.valEmbedding := by
  subst hab
  rfl

private def consHistory {L : ℕ} (q : LineagePair (L + 2)) (h : RankedHistory (L + 1)) :
    RankedHistory (L + 2) :=
  fun i =>
    match i with
    | ⟨0, _⟩ => q
    | ⟨j + 1, hj⟩ =>
      cast (congrArg LineagePair (by omega : L + 1 - j = L + 2 - (j + 1))) (h ⟨j, by omega⟩)

private def historyEquiv (L : ℕ) :
    LineagePair (L + 2) × RankedHistory (L + 1) ≃ RankedHistory (L + 2) where
  toFun p := consHistory p.1 p.2
  invFun h :=
    (h ⟨0, by omega⟩, fun j =>
      cast (congrArg LineagePair (by omega : L + 2 - (j.1 + 1) = L + 1 - j.1))
        (h ⟨j.1 + 1, by omega⟩))
  left_inv := by
    rintro ⟨q, h⟩
    ext1
    · rfl
    · funext ⟨j, hj⟩
      simp [consHistory]
  right_inv := by
    intro h
    funext ⟨i, hi⟩
    cases i with
    | zero => rfl
    | succ j => simp [consHistory]

private lemma integral_randomJoining_eq_sum {m : ℕ} (F : RankedHistory m → ℝ) :
    ∫ h, F h ∂randomJoining m =
      ((∏ k ∈ Icc 2 m, k.choose 2 : ℕ) : ℝ)⁻¹ * ∑ h : RankedHistory m, F h := by
  rw [integral_fintype (.of_finite)]
  simp only [Measure.real, randomJoining_singleton_eq_inv, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum]

private lemma integral_randomJoining_succ {L : ℕ} (F : RankedHistory (L + 2) → ℝ) :
    ∫ h, F h ∂randomJoining (L + 2) =
      (((L + 2).choose 2 : ℕ) : ℝ)⁻¹ *
        ∑ q : LineagePair (L + 2), ∫ h', F (consHistory q h') ∂randomJoining (L + 1) := by
  rw [integral_randomJoining_eq_sum]
  simp_rw [integral_randomJoining_eq_sum, ← Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (historyEquiv L)]
  have hprod : ∏ k ∈ Icc 2 (L + 2), k.choose 2 =
      (L + 2).choose 2 * ∏ k ∈ Icc 2 (L + 1), k.choose 2 := by
    rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ L + 2), mul_comm]
  rw [hprod, Nat.cast_mul, mul_inv, mul_assoc]
  rfl

private lemma mergeAlong_cons_succ {n L : ℕ} (bs : List (Finset (Fin n)))
    (q : LineagePair (L + 2)) (h : RankedHistory (L + 1)) (t : ℕ) :
    mergeAlong bs (consHistory q h) (t + 1) = mergeAlong (mergePair bs q) h t := by
  simp only [mergeAlong]
  have htake : (List.finRange (L + 2 - 1)).take (t + 1) =
      (0 : Fin (L + 1)) :: ((List.finRange (L + 1 - 1)).take t).map Fin.succ := by
    have hfr : List.finRange (L + 1) = (0 : Fin (L + 1)) :: (List.finRange L).map Fin.succ :=
      List.finRange_succ
    simpa [Nat.add_sub_cancel, List.take_succ_cons, List.map_take] using
      congrArg (List.take (t + 1)) hfr
  rw [htake, List.foldl_cons, List.foldl_map]
  have hstep : (fun (bs' : List (Finset (Fin n))) (i : Fin (L + 1 - 1)) =>
      let s := (consHistory q h (Fin.succ i)).1.map Fin.valEmbedding
      mergeBlocks bs' (s.min.getD 0) (s.max.getD 0)) =
    (fun (bs' : List (Finset (Fin n))) (i : Fin (L + 1 - 1)) =>
      let s := (h i).1.map Fin.valEmbedding
      mergeBlocks bs' (s.min.getD 0) (s.max.getD 0)) := by
    funext bs' i
    dsimp [consHistory, Fin.succ]
    rw [valEmbedding_map_cast (by omega : L + 1 - i.1 = L + 2 - (i.1 + 1))]
  change List.foldl (fun (bs' : List (Finset (Fin n))) (i : Fin (L + 1 - 1)) =>
      let s := (consHistory q h (Fin.succ i)).1.map Fin.valEmbedding
      mergeBlocks bs' (s.min.getD 0) (s.max.getD 0)) (mergePair bs q) _ = _
  rw [hstep]

private lemma cladesAlong_cons_succ {n L : ℕ} (bs : List (Finset (Fin n)))
    (q : LineagePair (L + 2)) (h : RankedHistory (L + 1)) (t : ℕ) :
    cladesAlong bs (consHistory q h) (t + 1) =
      bs.toFinset ∪ cladesAlong (mergePair bs q) h t := by
  ext c
  simp only [cladesAlong, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
  constructor
  · rintro ⟨u, hu, hc⟩
    cases u with
    | zero => exact Or.inl (by simpa [mergeAlong] using hc)
    | succ v =>
      rw [mergeAlong_cons_succ] at hc
      exact Or.inr ⟨v, by omega, hc⟩
  · rintro (hc | ⟨v, hv, hc⟩)
    · exact ⟨0, by omega, by simpa [mergeAlong] using hc⟩
    · refine ⟨v + 1, by omega, ?_⟩
      rw [mergeAlong_cons_succ]
      exact hc

private lemma mergeAlong_zero_eq {n m : ℕ} (bs : List (Finset (Fin n))) (h : RankedHistory m) :
    mergeAlong bs h 0 = bs := rfl

private lemma cladesAlong_zero_eq {n m : ℕ} (bs : List (Finset (Fin n))) (h : RankedHistory m) :
    cladesAlong bs h 0 = bs.toFinset := by
  simp [cladesAlong, mergeAlong]

private lemma toFinset_subset_cladesAlong {n m : ℕ} (bs : List (Finset (Fin n)))
    (h : RankedHistory m) (t : ℕ) :
    bs.toFinset ⊆ cladesAlong bs h t := by
  intro x hx
  simp only [cladesAlong, Finset.mem_biUnion, Finset.mem_range]
  exact ⟨0, Nat.zero_lt_succ t, by simpa [mergeAlong] using hx⟩

private lemma branchStep_zero {n m : ℕ} (hm : 1 ≤ m) (bs : List (Finset (Fin n)))
    (acc : Finset (Finset (Fin n)))
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    branchStep 0 m bs acc k = k m bs (acc ∪ bs.toFinset) := by
  rw [branchStep, Finset.sum_eq_single m]
  · rw [tavareProb_zero (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)]
    simp only [↓reduceIte, one_mul, Nat.sub_self, mergeAlong_zero_eq, cladesAlong_zero_eq,
      integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  · intro j hj hne
    rw [tavareProb_zero hj]
    simp only [hne, ↓reduceIte, zero_mul]
  · intro h
    exact (h (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)).elim

private lemma branchStep_one {n : ℕ} (t : ℝ) (bs : List (Finset (Fin n)))
    (acc : Finset (Finset (Fin n)))
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    branchStep t 1 bs acc k = k 1 bs (acc ∪ bs.toFinset) := by
  simp [branchStep, tavareProb_one, mergeAlong_zero_eq, cladesAlong_zero_eq]

private lemma branchStep_union_toFinset {n m : ℕ} (t : ℝ) (bs : List (Finset (Fin n)))
    (acc : Finset (Finset (Fin n)))
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    branchStep t m bs (acc ∪ bs.toFinset) k = branchStep t m bs acc k := by
  simp only [branchStep]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  dsimp only
  have hsub : bs.toFinset ⊆ cladesAlong bs h (m - j) := toFinset_subset_cladesAlong bs h (m - j)
  rw [Finset.union_assoc, Finset.union_eq_right.mpr hsub]

private lemma hasDerivAt_branchStep {n L : ℕ} (bs : List (Finset (Fin n)))
    (acc : Finset (Finset (Fin n)))
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) (t : ℝ) :
    HasDerivAt (fun s => branchStep s (L + 2) bs acc k)
      (∑ q : LineagePair (L + 2),
        (branchStep t (L + 1) (mergePair bs q) (acc ∪ bs.toFinset) k -
          branchStep t (L + 2) bs acc k)) t := by
  have hd : HasDerivAt (fun s => branchStep s (L + 2) bs acc k)
      (∑ j ∈ Icc 1 (L + 2),
        (((L + 2).choose 2 : ℝ) *
          ((if j ≤ L + 1 then tavareProb (L + 1) j t else 0) - tavareProb (L + 2) j t)) *
        ∫ h, k j (mergeAlong bs h (L + 2 - j)) (acc ∪ cladesAlong bs h (L + 2 - j))
          ∂randomJoining (L + 2)) t := by
    exact HasDerivAt.fun_sum fun j hj => (hasDerivAt_tavareProb hj t).mul_const _
  convert hd using 1
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_lineagePair, nsmul_eq_mul]
  have hneg : ∑ j ∈ Icc 1 (L + 2),
      ((L + 2).choose 2 : ℝ) * tavareProb (L + 2) j t *
        ∫ h, k j (mergeAlong bs h (L + 2 - j)) (acc ∪ cladesAlong bs h (L + 2 - j))
          ∂randomJoining (L + 2) =
      ((L + 2).choose 2 : ℝ) * branchStep t (L + 2) bs acc k := by
    rw [branchStep, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hpos : ∑ j ∈ Icc 1 (L + 2),
      ((L + 2).choose 2 : ℝ) * (if j ≤ L + 1 then tavareProb (L + 1) j t else 0) *
        ∫ h, k j (mergeAlong bs h (L + 2 - j)) (acc ∪ cladesAlong bs h (L + 2 - j))
          ∂randomJoining (L + 2) =
      ∑ q : LineagePair (L + 2),
        branchStep t (L + 1) (mergePair bs q) (acc ∪ bs.toFinset) k := by
    have hsplit : Icc 1 (L + 2) = insert (L + 2) (Icc 1 (L + 1)) :=
      (Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ L + 2)).symm
    rw [hsplit, Finset.sum_insert (by simp)]
    have htop : ¬ (L + 2 ≤ L + 1) := by omega
    simp only [htop, ↓reduceIte, mul_zero, zero_mul, zero_add]
    have hch : (((L + 2).choose 2 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ L + 2)).ne'
    have hterm : ∀ j ∈ Icc 1 (L + 1),
        ((L + 2).choose 2 : ℝ) * (if j ≤ L + 1 then tavareProb (L + 1) j t else 0) *
          ∫ h, k j (mergeAlong bs h (L + 2 - j)) (acc ∪ cladesAlong bs h (L + 2 - j))
            ∂randomJoining (L + 2) =
        ∑ q : LineagePair (L + 2),
          tavareProb (L + 1) j t *
            ∫ h', k j (mergeAlong (mergePair bs q) h' (L + 1 - j))
              (acc ∪ bs.toFinset ∪ cladesAlong (mergePair bs q) h' (L + 1 - j))
              ∂randomJoining (L + 1) := by
      intro j hj
      have hjle : j ≤ L + 1 := (Finset.mem_Icc.mp hj).2
      simp only [hjle, ↓reduceIte]
      rw [integral_randomJoining_succ]
      have hsub : L + 2 - j = (L + 1 - j) + 1 := by omega
      simp_rw [hsub, mergeAlong_cons_succ, cladesAlong_cons_succ, ← Finset.union_assoc]
      have hmul : ((L + 2).choose 2 : ℝ) * tavareProb (L + 1) j t *
          (((L + 2).choose 2 : ℕ) : ℝ)⁻¹ = tavareProb (L + 1) j t := by
        field_simp [hch]
      rw [← mul_assoc, hmul, Finset.mul_sum]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    rfl
  rw [← hpos, ← hneg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-! ### Permutation invariance and semigroup property of `branchStep` -/

private def PermInv {n : ℕ}
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) : Prop :=
  ∀ m bs₁ bs₂ acc, bs₁.Perm bs₂ → bs₁.length = m → k m bs₁ acc = k m bs₂ acc

private lemma perm_exists_equiv {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ σ : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁[i] = l₂[σ i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => i.elim0⟩
  | cons a _ ih =>
    obtain ⟨σ, hσ⟩ := ih
    refine ⟨{
      toFun := fun ⟨i, hi⟩ => match i with
        | 0 => ⟨0, by simp⟩
        | j + 1 => ⟨(σ ⟨j, by simpa using hi⟩).1 + 1, by simp⟩
      invFun := fun ⟨i, hi⟩ => match i with
        | 0 => ⟨0, by simp⟩
        | j + 1 => ⟨(σ.symm ⟨j, by simpa using hi⟩).1 + 1, by simp⟩
      left_inv := fun ⟨i, hi⟩ => by cases i <;> simp
      right_inv := fun ⟨i, hi⟩ => by cases i <;> simp
    }, fun ⟨i, hi⟩ => by
      cases i with
      | zero => rfl
      | succ j => exact hσ ⟨j, by simpa using hi⟩⟩
  | swap a b l =>
    refine ⟨Equiv.swap ⟨0, by simp⟩ ⟨1, by simp⟩, ?_⟩
    intro ⟨i, hi⟩
    rcases i with _ | _ | j
    · simp [Equiv.swap_apply_left]
    · simp [Equiv.swap_apply_right]
    · have h0 : (⟨j + 2, hi⟩ : Fin (b :: a :: l).length) ≠ ⟨0, by simp⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      have h1 : (⟨j + 2, hi⟩ : Fin (b :: a :: l).length) ≠ ⟨1, by simp⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      simp only [Equiv.swap_apply_of_ne_of_ne h0 h1]
      rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨σ₁, h₁⟩ := ih₁
    obtain ⟨σ₂, h₂⟩ := ih₂
    exact ⟨σ₁.trans σ₂, fun i => (h₁ i).trans (h₂ (σ₁ i))⟩

private def mapPair {m : ℕ} (σ : Fin m ≃ Fin m) : LineagePair m ≃ LineagePair m where
  toFun q := ⟨q.1.map σ.toEmbedding, by simp [q.2]⟩
  invFun q := ⟨q.1.map σ.symm.toEmbedding, by simp [q.2]⟩
  left_inv q := by
    ext x
    simp
  right_inv q := by
    ext x
    simp

private lemma mergePair_perm_of_equiv {n m : ℕ} {bs₁ bs₂ : List (Finset (Fin n))}
    (h1 : bs₁.length = m) (h2 : bs₂.length = m)
    (σ : Fin m ≃ Fin m) (hσ : ∀ i : Fin m, bs₁[i.1]'(by omega) = bs₂[(σ i).1]'(by omega))
    (q : LineagePair m) :
    (mergePair bs₁ q).Perm (mergePair bs₂ (mapPair σ q)) := by
  have hlt1 := pairMin_lt_pairMax q
  have hlt2 := pairMin_lt_pairMax (mapPair σ q)
  have hp1 := mergeBlocks_perm_cons hlt1.1 (by omega : pairMax q < bs₁.length)
  have hp2 := mergeBlocks_perm_cons hlt2.1 (by omega : pairMax (mapPair σ q) < bs₂.length)
  let i₁ : Fin m := ⟨pairMin q, lt_trans hlt1.1 hlt1.2⟩
  let j₁ : Fin m := ⟨pairMax q, hlt1.2⟩
  let i₂ : Fin m := ⟨pairMin (mapPair σ q), lt_trans hlt2.1 hlt2.2⟩
  let j₂ : Fin m := ⟨pairMax (mapPair σ q), hlt2.2⟩
  have hset : ({i₂, j₂} : Finset (Fin m)) = {σ i₁, σ j₁} := by
    have hq1 := pair_eq_min_max q
    have hq2 := pair_eq_min_max (mapPair σ q)
    change (mapPair σ q).1 = _ at hq2
    rw [← hq2]
    simp only [mapPair, Equiv.coe_fn_mk, hq1, Finset.map_insert, Finset.map_singleton]
    rfl
  have hpair_eq : (i₂ = σ i₁ ∧ j₂ = σ j₁) ∨ (i₂ = σ j₁ ∧ j₂ = σ i₁) := by
    have hi2 : i₂ ∈ ({σ i₁, σ j₁} : Finset (Fin m)) := by rw [← hset]; simp
    have hj2 : j₂ ∈ ({σ i₁, σ j₁} : Finset (Fin m)) := by rw [← hset]; simp
    have hne : i₂ ≠ j₂ := by
      intro h; have := congrArg Fin.val h; dsimp [i₂, j₂] at this; omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi2 hj2
    rcases hi2 with hi | hi <;> rcases hj2 with hj | hj
    · exact (hne (hi.trans hj.symm)).elim
    · exact Or.inl ⟨hi, hj⟩
    · exact Or.inr ⟨hi, hj⟩
    · exact (hne (hi.trans hj.symm)).elim
  have hperm_all : bs₁.Perm bs₂ := by
    have heq : bs₁ = (List.finRange m).map (fun i => bs₁[i.1]'(by omega)) := by
      apply List.ext_getElem (by simp [h1])
      intro i hi _; simp
    have heq2 : bs₂ = (List.finRange m).map (fun i => bs₂[i.1]'(by omega)) := by
      apply List.ext_getElem (by simp [h2])
      intro i hi _; simp
    have hmap : (List.finRange m).map (fun i => bs₁[i.1]'(by omega)) =
        ((List.finRange m).map σ).map (fun i => bs₂[i.1]'(by omega)) := by
      rw [List.map_map]
      exact List.map_congr_left fun i _ => hσ i
    have hfr_perm : ((List.finRange m).map σ).Perm (List.finRange m) := by
      rw [List.perm_iff_count]
      intro x
      have hnd1 : ((List.finRange m).map σ).Nodup := (List.nodup_finRange m).map σ.injective
      have hnd2 : (List.finRange m).Nodup := List.nodup_finRange m
      have hx1 : x ∈ (List.finRange m).map σ :=
        List.mem_map.mpr ⟨σ.symm x, List.mem_finRange _, σ.apply_symm_apply x⟩
      rw [List.count_eq_one_of_mem hnd1 hx1, List.count_eq_one_of_mem hnd2 (List.mem_finRange x)]
    exact (List.Perm.of_eq heq).trans
      ((List.Perm.of_eq hmap).trans ((hfr_perm.map _).trans (List.Perm.of_eq heq2.symm)))
  have hrest : ((bs₁.eraseIdx (pairMax q)).eraseIdx (pairMin q)).Perm
      ((bs₂.eraseIdx (pairMax (mapPair σ q))).eraseIdx (pairMin (mapPair σ q))) := by
    have hc : (bs₁[pairMin q]'(by omega) :: bs₁[pairMax q]'(by omega) ::
        (bs₁.eraseIdx (pairMax q)).eraseIdx (pairMin q)).Perm
        (bs₂[pairMin (mapPair σ q)]'(by omega) :: bs₂[pairMax (mapPair σ q)]'(by omega) ::
        (bs₂.eraseIdx (pairMax (mapPair σ q))).eraseIdx (pairMin (mapPair σ q))) :=
      hp1.2.symm.trans (hperm_all.trans hp2.2)
    rcases hpair_eq with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have ha : bs₁[pairMin q]'(by omega) = bs₂[pairMin (mapPair σ q)]'(by omega) :=
        (hσ i₁).trans (congrArg (fun k : Fin m => bs₂[k.1]'(by omega)) hi.symm)
      have hb : bs₁[pairMax q]'(by omega) = bs₂[pairMax (mapPair σ q)]'(by omega) :=
        (hσ j₁).trans (congrArg (fun k : Fin m => bs₂[k.1]'(by omega)) hj.symm)
      rw [ha, hb] at hc
      exact (List.perm_cons _).mp ((List.perm_cons _).mp hc)
    · have ha : bs₁[pairMin q]'(by omega) = bs₂[pairMax (mapPair σ q)]'(by omega) :=
        (hσ i₁).trans (congrArg (fun k : Fin m => bs₂[k.1]'(by omega)) hj.symm)
      have hb : bs₁[pairMax q]'(by omega) = bs₂[pairMin (mapPair σ q)]'(by omega) :=
        (hσ j₁).trans (congrArg (fun k : Fin m => bs₂[k.1]'(by omega)) hi.symm)
      rw [ha, hb] at hc
      exact (List.perm_cons _).mp ((List.perm_cons _).mp ((List.Perm.swap _ _ _).trans hc))
  have hunion : bs₁[pairMin q]'(by omega) ∪ bs₁[pairMax q]'(by omega) =
      bs₂[pairMin (mapPair σ q)]'(by omega) ∪ bs₂[pairMax (mapPair σ q)]'(by omega) := by
    rcases hpair_eq with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · have ha : bs₁[pairMin q]'(by omega) = bs₂[pairMin (mapPair σ q)]'(by omega) :=
        (hσ i₁).trans (congrArg (fun k : Fin m => bs₂[k.1]'(by omega)) hi.symm)
      have hb : bs₁[pairMax q]'(by omega) = bs₂[pairMax (mapPair σ q)]'(by omega) :=
        (hσ j₁).trans (congrArg (fun k : Fin m => bs₂[k.1]'(by omega)) hj.symm)
      rw [ha, hb]
    · have ha : bs₁[pairMin q]'(by omega) = bs₂[pairMax (mapPair σ q)]'(by omega) :=
        (hσ i₁).trans (congrArg (fun k : Fin m => bs₂[k.1]'(by omega)) hj.symm)
      have hb : bs₁[pairMax q]'(by omega) = bs₂[pairMin (mapPair σ q)]'(by omega) :=
        (hσ j₁).trans (congrArg (fun k : Fin m => bs₂[k.1]'(by omega)) hi.symm)
      rw [ha, hb, Finset.union_comm]
  exact hp1.1.trans (hunion ▸ (hrest.cons _).trans hp2.1.symm)

private lemma branchStep_perm {n : ℕ}
    {k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ} (hk : PermInv k) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ {bs₁ bs₂ : List (Finset (Fin n))}, bs₁.Perm bs₂ →
      bs₁.length = m → ∀ (acc : Finset (Finset (Fin n))) (t : ℝ),
        branchStep t m bs₁ acc k = branchStep t m bs₂ acc k := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro _ bs₁ bs₂ hperm h1 acc t
      rw [branchStep_one, branchStep_one, perm_toFinset_eq hperm]
      exact hk 1 bs₁ bs₂ _ hperm h1
    | succ L =>
      intro _ bs₁ bs₂ hperm h1 acc t
      have h2 : bs₂.length = L + 2 := hperm.length_eq.symm.trans h1
      obtain ⟨σ₀, hσ₀⟩ := perm_exists_equiv hperm
      let σ : Fin (L + 2) ≃ Fin (L + 2) :=
        (finCongr h1.symm).trans (σ₀.trans (finCongr h2))
      have hσ : ∀ i : Fin (L + 2), bs₁[i.1]'(by omega) = bs₂[(σ i).1]'(by omega) := fun i =>
        hσ₀ ⟨i.1, by omega⟩
      have h0 : branchStep 0 (L + 2) bs₁ acc k - branchStep 0 (L + 2) bs₂ acc k = 0 := by
        rw [branchStep_zero (by omega), branchStep_zero (by omega), perm_toFinset_eq hperm,
          hk (L + 2) bs₁ bs₂ _ hperm h1, sub_self]
      have hd : ∀ s, HasDerivAt
          (fun u => branchStep u (L + 2) bs₁ acc k - branchStep u (L + 2) bs₂ acc k)
          (-(((L + 2).choose 2 : ℝ) *
            (branchStep s (L + 2) bs₁ acc k - branchStep s (L + 2) bs₂ acc k))) s := by
        intro s
        have hsub := (hasDerivAt_branchStep (L := L) bs₁ acc k s).sub
          (hasDerivAt_branchStep (L := L) bs₂ acc k s)
        convert hsub using 1
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
          Finset.card_univ, card_lineagePair, nsmul_eq_mul, nsmul_eq_mul]
        have hsum_eq :
            ∑ q : LineagePair (L + 2),
              branchStep s (L + 1) (mergePair bs₁ q) (acc ∪ bs₁.toFinset) k =
            ∑ q : LineagePair (L + 2),
              branchStep s (L + 1) (mergePair bs₂ q) (acc ∪ bs₂.toFinset) k := by
          conv_rhs => rw [← Equiv.sum_comp (mapPair σ)]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [perm_toFinset_eq hperm]
          exact ih (by omega) (mergePair_perm_of_equiv h1 h2 σ hσ q)
            (mergePair_length h1 q) _ s
        rw [hsum_eq]
        ring
      exact sub_eq_zero.mp (eq_zero_of_hasDerivAt_neg_mul h0 hd t)

private lemma branchStep_add {n : ℕ}
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ {bs : List (Finset (Fin n))}, bs.length = m →
      ∀ (acc : Finset (Finset (Fin n))) (s t : ℝ),
        branchStep s m bs acc (fun j bs' acc' => branchStep t j bs' acc' k) =
          branchStep (s + t) m bs acc k := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro _ bs _ acc s t
      rw [branchStep_one, branchStep_one, branchStep_one]
      simp
    | succ L =>
      intro _ bs hbs acc s t
      have h0 : branchStep 0 (L + 2) bs acc (fun j bs' acc' => branchStep t j bs' acc' k) -
          branchStep (0 + t) (L + 2) bs acc k = 0 := by
        rw [branchStep_zero (by omega), zero_add, branchStep_union_toFinset, sub_self]
      have hd : ∀ u, HasDerivAt
          (fun r => branchStep r (L + 2) bs acc (fun j bs' acc' => branchStep t j bs' acc' k) -
            branchStep (r + t) (L + 2) bs acc k)
          (-(((L + 2).choose 2 : ℝ) *
            (branchStep u (L + 2) bs acc (fun j bs' acc' => branchStep t j bs' acc' k) -
              branchStep (u + t) (L + 2) bs acc k))) u := by
        intro u
        have h1 := hasDerivAt_branchStep (L := L) bs acc
          (fun j bs' acc' => branchStep t j bs' acc' k) u
        have h2 : HasDerivAt (fun r => branchStep (r + t) (L + 2) bs acc k)
            (∑ q : LineagePair (L + 2),
              (branchStep (u + t) (L + 1) (mergePair bs q) (acc ∪ bs.toFinset) k -
                branchStep (u + t) (L + 2) bs acc k)) u := by
          simpa only [Function.comp_def, mul_one] using
            (hasDerivAt_branchStep (L := L) bs acc k (u + t)).comp u
              ((hasDerivAt_id' u).add_const t)
        have hsub := h1.sub h2
        convert hsub using 1
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
          Finset.card_univ, card_lineagePair, nsmul_eq_mul, nsmul_eq_mul]
        have hsum_eq :
            ∑ q : LineagePair (L + 2),
              branchStep u (L + 1) (mergePair bs q) (acc ∪ bs.toFinset)
                (fun j bs' acc' => branchStep t j bs' acc' k) =
            ∑ q : LineagePair (L + 2),
              branchStep (u + t) (L + 1) (mergePair bs q) (acc ∪ bs.toFinset) k := by
          refine Finset.sum_congr rfl fun q _ => ?_
          exact ih (by omega) (mergePair_length hbs q) _ u t
        rw [hsum_eq]
        ring
      exact sub_eq_zero.mp (eq_zero_of_hasDerivAt_neg_mul h0 hd s)

/-! ### Restriction of blocks and sampling consistency of `branchStep` -/

private def restrictBlocks {n : ℕ} (Y : Finset (Fin n)) (bs : List (Finset (Fin n))) :
    List (Finset (Fin n)) :=
  (bs.map (· ∩ Y)).filter (· ≠ ∅)

private def liftCont {n : ℕ} (Y : Finset (Fin n))
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ :=
  fun _ bs acc => k (restrictBlocks Y bs).length (restrictBlocks Y bs) (restrictClusters Y acc)

private lemma restrictBlocks_perm {n : ℕ} (Y : Finset (Fin n))
    {bs₁ bs₂ : List (Finset (Fin n))} (h : bs₁.Perm bs₂) :
    (restrictBlocks Y bs₁).Perm (restrictBlocks Y bs₂) :=
  (h.map _).filter _

private lemma restrictBlocks_append {n : ℕ} (Y : Finset (Fin n))
    (bs₁ bs₂ : List (Finset (Fin n))) :
    restrictBlocks Y (bs₁ ++ bs₂) = restrictBlocks Y bs₁ ++ restrictBlocks Y bs₂ := by
  simp [restrictBlocks]

private lemma restrictClusters_union {n : ℕ} (Y : Finset (Fin n))
    (A B : Finset (Finset (Fin n))) :
    restrictClusters Y (A ∪ B) = restrictClusters Y A ∪ restrictClusters Y B := by
  ext s
  simp only [restrictClusters, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hne, ⟨t, htA | htB, rfl⟩⟩
    · exact Or.inl ⟨hne, t, htA, rfl⟩
    · exact Or.inr ⟨hne, t, htB, rfl⟩
  · rintro (⟨hne, t, htA, rfl⟩ | ⟨hne, t, htB, rfl⟩)
    · exact ⟨hne, t, Or.inl htA, rfl⟩
    · exact ⟨hne, t, Or.inr htB, rfl⟩

private lemma restrictClusters_toFinset {n : ℕ} (Y : Finset (Fin n))
    (bs : List (Finset (Fin n))) :
    restrictClusters Y bs.toFinset = (restrictBlocks Y bs).toFinset := by
  ext s
  simp [restrictClusters, restrictBlocks, and_comm]

private lemma restrictBlocks_mergePair_ghost {n m : ℕ} (Y : Finset (Fin n))
    {bs : List (Finset (Fin n))} (hbs : bs.length = m) (q : LineagePair m)
    (hghost : bs[pairMin q]'(by have := pairMin_lt_pairMax q; omega) ∩ Y = ∅ ∨
      bs[pairMax q]'(by have := pairMin_lt_pairMax q; omega) ∩ Y = ∅) :
    (restrictBlocks Y (mergePair bs q)).Perm (restrictBlocks Y bs) := by
  have hlt := pairMin_lt_pairMax q
  have hp := mergeBlocks_perm_cons hlt.1 (by omega : pairMax q < bs.length)
  have h1 := restrictBlocks_perm Y hp.1
  have h2 := restrictBlocks_perm Y hp.2
  refine h1.trans (List.Perm.trans ?_ h2.symm)
  rcases hghost with hmin | hmax
  · by_cases hne : bs[pairMax q]'(by omega) ∩ Y = ∅ <;>
      simp [restrictBlocks, Finset.union_inter_distrib_right, hmin, hne]
  · by_cases hne : bs[pairMin q]'(by omega) ∩ Y = ∅ <;>
      simp [restrictBlocks, Finset.union_inter_distrib_right, hmax, hne]

private lemma active_pair_bijection {n m m' : ℕ} (Y : Finset (Fin n))
    {bs : List (Finset (Fin n))} (hbs : bs.length = m)
    (hm' : (restrictBlocks Y bs).length = m') :
    ∃ (I : Finset (Fin m)) (e : LineagePair m' ≃ {q : LineagePair m // q.1 ⊆ I}),
      (∀ q : LineagePair m, ¬ q.1 ⊆ I →
        (restrictBlocks Y (mergePair bs q)).Perm (restrictBlocks Y bs)) ∧
      (∀ q' : LineagePair m',
        (restrictBlocks Y (mergePair bs (e q').1)).Perm
          (mergePair (restrictBlocks Y bs) q')) := by
  let I : Finset (Fin m) := Finset.univ.filter fun i : Fin m => bs[i.1]'(by omega) ∩ Y ≠ ∅
  have hbs_eq : bs = (List.finRange m).map (fun i : Fin m => bs[i.1]'(by omega)) := by
    apply List.ext_getElem (by simp [hbs])
    intro i hi _; simp
  let p : Fin m → Bool := (fun s : Finset (Fin n) => decide (s ≠ ∅)) ∘
    (fun s : Finset (Fin n) => s ∩ Y) ∘ fun i : Fin m => bs[i.1]'(by omega)
  have hcardI : I.card = m' := by
    rw [← hm']
    conv_rhs => rw [hbs_eq]
    simp only [restrictBlocks, List.map_map, List.filter_map, List.length_map]
    change I.card = ((List.finRange m).filter p).length
    have hnd : ((List.finRange m).filter p).Nodup := (List.nodup_finRange m).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext i
    simp [I, p]
  let iso : Fin m' ≃o I := I.orderIsoOfFin hcardI
  let f : Fin m' ↪ Fin m := ⟨fun j => (iso j).1, fun a b h =>
    iso.injective (Subtype.ext h)⟩
  have hf_mono : StrictMono f := fun a b h => iso.strictMono h
  have hf_mem : ∀ j : Fin m', f j ∈ I := fun j => (iso j).2
  have hrb_eq : restrictBlocks Y bs =
      (List.finRange m').map (fun j : Fin m' => bs[(f j).1]'(by omega) ∩ Y) := by
    have hfilt : (List.finRange m).filter p = (List.finRange m').map f := by
      have hperm : ((List.finRange m).filter p).Perm ((List.finRange m').map f) := by
        rw [List.perm_iff_count]
        intro x
        have hnd1 : ((List.finRange m).filter p).Nodup := (List.nodup_finRange m).filter _
        have hnd2 : ((List.finRange m').map f).Nodup :=
          (List.nodup_finRange m').map f.injective
        by_cases hx : x ∈ I
        · have hx1 : x ∈ (List.finRange m).filter p := by simpa [p, I] using hx
          have hx2 : x ∈ (List.finRange m').map f := by
            rw [List.mem_map]
            refine ⟨iso.symm ⟨x, hx⟩, List.mem_finRange _, ?_⟩
            change (iso (iso.symm ⟨x, hx⟩)).1 = x
            simp
          rw [List.count_eq_one_of_mem hnd1 hx1, List.count_eq_one_of_mem hnd2 hx2]
        · have hx1 : x ∉ (List.finRange m).filter p := by simpa [p, I] using hx
          have hx2 : x ∉ (List.finRange m').map f := by
            rw [List.mem_map]; rintro ⟨j, _, rfl⟩; exact hx (hf_mem j)
          rw [List.count_eq_zero_of_not_mem hx1, List.count_eq_zero_of_not_mem hx2]
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _))
        ((List.pairwise_lt_finRange m).filter _)
        (List.pairwise_map.mpr ((List.pairwise_lt_finRange m').imp fun h => hf_mono h))
    conv_lhs => rw [hbs_eq]
    simp only [restrictBlocks, List.map_map, List.filter_map]
    change List.map (fun i : Fin m => bs[i.1]'(by omega) ∩ Y) ((List.finRange m).filter p) = _
    rw [hfilt, List.map_map]
    rfl
  let e : LineagePair m' ≃ {q : LineagePair m // q.1 ⊆ I} :=
    { toFun := fun q' =>
        ⟨⟨q'.1.map f, by simp [q'.2]⟩, fun x hx => by
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
          exact hf_mem j⟩
      invFun := fun q =>
        ⟨q.1.1.preimage f (fun a _ b _ h => f.injective h), by
          have hmap_pre : (q.1.1.preimage f (fun a _ b _ h => f.injective h)).map f = q.1.1 := by
            ext x
            rw [Finset.mem_map]
            constructor
            · rintro ⟨j, hj, rfl⟩
              exact Finset.mem_preimage.mp hj
            · intro hx
              have hfx : f (iso.symm ⟨x, q.2 hx⟩) = x := by
                change (iso (iso.symm ⟨x, q.2 hx⟩)).1 = x
                simp
              refine ⟨iso.symm ⟨x, q.2 hx⟩, Finset.mem_preimage.mpr ?_, hfx⟩
              rwa [hfx]
          have hcard : (q.1.1.preimage f (fun a _ b _ h => f.injective h)).card = q.1.1.card := by
            rw [← Finset.card_map f, hmap_pre]
          rw [hcard, q.1.2]⟩
      left_inv := fun q' => by
        apply Subtype.ext
        ext j
        simp
      right_inv := fun q => by
        apply Subtype.ext
        apply Subtype.ext
        ext x
        change x ∈ (q.1.1.preimage f (fun a _ b _ h => f.injective h)).map f ↔ x ∈ q.1.1
        rw [Finset.mem_map]
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact Finset.mem_preimage.mp hj
        · intro hx
          have hfx : f (iso.symm ⟨x, q.2 hx⟩) = x := by
            change (iso (iso.symm ⟨x, q.2 hx⟩)).1 = x
            simp
          refine ⟨iso.symm ⟨x, q.2 hx⟩, Finset.mem_preimage.mpr ?_, hfx⟩
          rwa [hfx] }
  refine ⟨I, e, ?_, ?_⟩
  · intro q hnot
    have hq := pair_eq_min_max q
    have hlt := pairMin_lt_pairMax q
    have hgh : bs[pairMin q]'(by omega) ∩ Y = ∅ ∨ bs[pairMax q]'(by omega) ∩ Y = ∅ := by
      by_contra hall
      push Not at hall
      apply hnot
      rw [hq]
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.nonempty_iff_ne_empty.mp hall.1
      · simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.nonempty_iff_ne_empty.mp hall.2
    exact restrictBlocks_mergePair_ghost Y hbs q hgh
  · intro q'
    have hlt' := pairMin_lt_pairMax q'
    have hlt := pairMin_lt_pairMax (e q').1
    have hq_eq : (e q').1.1 =
        {f ⟨pairMin q', lt_trans hlt'.1 hlt'.2⟩, f ⟨pairMax q', hlt'.2⟩} := by
      change q'.1.map f = _
      rw [pair_eq_min_max q', Finset.map_insert, Finset.map_singleton]
    have hlt_f : f ⟨pairMin q', lt_trans hlt'.1 hlt'.2⟩ < f ⟨pairMax q', hlt'.2⟩ :=
      hf_mono (show (⟨pairMin q', lt_trans hlt'.1 hlt'.2⟩ : Fin m') < ⟨pairMax q', hlt'.2⟩ from
        hlt'.1)
    obtain ⟨hmin_eq, hmax_eq⟩ := pairMin_pairMax_of_lt hq_eq hlt_f
    have hp1 := mergeBlocks_perm_cons hlt.1 (by omega : pairMax (e q').1 < bs.length)
    have hp2 := mergeBlocks_perm_cons hlt'.1 (by omega : pairMax q' < (restrictBlocks Y bs).length)
    have hrb_min : (restrictBlocks Y bs)[pairMin q']'(by omega) =
        bs[pairMin (e q').1]'(by omega) ∩ Y := by
      simp [hrb_eq, hmin_eq]
    have hrb_max : (restrictBlocks Y bs)[pairMax q']'(by omega) =
        bs[pairMax (e q').1]'(by omega) ∩ Y := by
      simp [hrb_eq, hmax_eq]
    have hne_min : bs[pairMin (e q').1]'(by omega) ∩ Y ≠ ∅ := by
      have := hf_mem ⟨pairMin q', lt_trans hlt'.1 hlt'.2⟩
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at this
      simpa [hmin_eq] using this
    have hne_max : bs[pairMax (e q').1]'(by omega) ∩ Y ≠ ∅ := by
      have := hf_mem ⟨pairMax q', hlt'.2⟩
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at this
      simpa [hmax_eq] using this
    have hne_union :
        (bs[pairMin (e q').1]'(by omega) ∩ Y) ∪ (bs[pairMax (e q').1]'(by omega) ∩ Y) ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.mp
        ((Finset.nonempty_iff_ne_empty.mpr hne_min).mono Finset.subset_union_left)
    have hrest_perm :
        (restrictBlocks Y ((bs.eraseIdx (pairMax (e q').1)).eraseIdx (pairMin (e q').1))).Perm
          (((restrictBlocks Y bs).eraseIdx (pairMax q')).eraseIdx (pairMin q')) := by
      have hfull : (restrictBlocks Y bs).Perm
          ((bs[pairMin (e q').1]'(by omega) ∩ Y) :: (bs[pairMax (e q').1]'(by omega) ∩ Y) ::
            restrictBlocks Y ((bs.eraseIdx (pairMax (e q').1)).eraseIdx (pairMin (e q').1))) := by
        have := restrictBlocks_perm Y hp1.2
        simpa [restrictBlocks, hne_min, hne_max] using this
      have hfull2 := hp2.2
      rw [hrb_min, hrb_max] at hfull2
      have hcomb := hfull.symm.trans hfull2
      exact (List.perm_cons _).mp ((List.perm_cons _).mp hcomb)
    have hlhs : (restrictBlocks Y (mergePair bs (e q').1)).Perm
        (((bs[pairMin (e q').1]'(by omega) ∩ Y) ∪ (bs[pairMax (e q').1]'(by omega) ∩ Y)) ::
          restrictBlocks Y ((bs.eraseIdx (pairMax (e q').1)).eraseIdx (pairMin (e q').1))) := by
      have := restrictBlocks_perm Y hp1.1
      simpa [restrictBlocks, mergePair, Finset.union_inter_distrib_right, hne_union] using this
    have hrhs := hp2.1
    rw [hrb_min, hrb_max] at hrhs
    exact hlhs.trans ((hrest_perm.cons _).trans hrhs.symm)

private lemma branchStep_restrict_empty {n : ℕ} (Y : Finset (Fin n))
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ {bs : List (Finset (Fin n))}, bs.length = m →
      restrictBlocks Y bs = [] → ∀ (acc : Finset (Finset (Fin n))) (t : ℝ),
        branchStep t m bs acc (liftCont Y k) = k 0 [] (restrictClusters Y acc) := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro _ bs _ hEmpty acc t
      rw [branchStep_one]
      simp [liftCont, hEmpty, restrictClusters_union, restrictClusters_toFinset]
    | succ L =>
      intro _ bs hbs hEmpty acc t
      have h0 : branchStep 0 (L + 2) bs acc (liftCont Y k) -
          k 0 [] (restrictClusters Y acc) = 0 := by
        rw [branchStep_zero (by omega)]
        simp [liftCont, hEmpty, restrictClusters_union, restrictClusters_toFinset]
      have hd : ∀ s, HasDerivAt
          (fun u => branchStep u (L + 2) bs acc (liftCont Y k) - k 0 [] (restrictClusters Y acc))
          (-(((L + 2).choose 2 : ℝ) *
            (branchStep s (L + 2) bs acc (liftCont Y k) - k 0 [] (restrictClusters Y acc)))) s := by
        intro s
        have h1 := (hasDerivAt_branchStep (L := L) bs acc (liftCont Y k) s).sub
          (hasDerivAt_const s (k 0 [] (restrictClusters Y acc)))
        convert h1 using 1
        rw [sub_zero, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          card_lineagePair, nsmul_eq_mul]
        have hterm : ∀ q : LineagePair (L + 2),
            branchStep s (L + 1) (mergePair bs q) (acc ∪ bs.toFinset) (liftCont Y k) =
              k 0 [] (restrictClusters Y acc) := by
          intro q
          have hgh : bs[pairMin q]'(by have := pairMin_lt_pairMax q; omega) ∩ Y = ∅ ∨
              bs[pairMax q]'(by have := pairMin_lt_pairMax q; omega) ∩ Y = ∅ := by
            left
            have hmem : bs[pairMin q]'(by have := pairMin_lt_pairMax q; omega) ∈ bs :=
              List.getElem_mem _
            by_contra hne
            have hmem' : bs[pairMin q]'(by have := pairMin_lt_pairMax q; omega) ∩ Y ∈
                restrictBlocks Y bs := by
              simp only [restrictBlocks, List.mem_filter, List.mem_map, decide_eq_true_eq]
              exact ⟨⟨_, hmem, rfl⟩, hne⟩
            rw [hEmpty] at hmem'
            simp at hmem'
          have hmp : restrictBlocks Y (mergePair bs q) = [] :=
            List.Perm.eq_nil ((restrictBlocks_mergePair_ghost Y hbs q hgh).trans (by rw [hEmpty]))
          rw [ih (by omega) (mergePair_length hbs q) hmp _ s,
            restrictClusters_union, restrictClusters_toFinset, hEmpty]
          simp
        rw [Finset.sum_congr rfl (fun q _ => hterm q), Finset.sum_const, Finset.card_univ,
          card_lineagePair, nsmul_eq_mul]
        ring
      exact sub_eq_zero.mp (eq_zero_of_hasDerivAt_neg_mul h0 hd t)

private lemma branchStep_restrict {n : ℕ} (Y : Finset (Fin n))
    {k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ} (hk : PermInv k) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ {bs : List (Finset (Fin n))}, bs.length = m →
      1 ≤ (restrictBlocks Y bs).length →
      ∀ (acc : Finset (Finset (Fin n))) (t : ℝ),
        branchStep t m bs acc (liftCont Y k) =
          branchStep t (restrictBlocks Y bs).length (restrictBlocks Y bs)
            (restrictClusters Y acc) k := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro _ bs _ hNonempty acc t
      have hm' : (restrictBlocks Y bs).length = 1 := by
        have hle : (restrictBlocks Y bs).length ≤ bs.length := by
          simpa [restrictBlocks] using List.length_filter_le (· ≠ ∅) (bs.map (· ∩ Y))
        omega
      rw [branchStep_one, hm', branchStep_one]
      simp [liftCont, hm', restrictClusters_union, restrictClusters_toFinset]
    | succ L =>
      intro _ bs hbs hNonempty acc t
      set bs' := restrictBlocks Y bs
      set m' := bs'.length
      have h0 : branchStep 0 (L + 2) bs acc (liftCont Y k) -
          branchStep 0 m' bs' (restrictClusters Y acc) k = 0 := by
        rw [branchStep_zero (by omega), branchStep_zero hNonempty]
        simp [liftCont, bs', m', restrictClusters_union, restrictClusters_toFinset]
      have hd : ∀ s, HasDerivAt
          (fun u => branchStep u (L + 2) bs acc (liftCont Y k) -
            branchStep u m' bs' (restrictClusters Y acc) k)
          (-(((L + 2).choose 2 : ℝ) *
            (branchStep s (L + 2) bs acc (liftCont Y k) -
              branchStep s m' bs' (restrictClusters Y acc) k))) s := by
        intro s
        obtain ⟨I, e, hghost, hact⟩ := active_pair_bijection Y hbs (rfl : bs'.length = m')
        have hd_lhs := hasDerivAt_branchStep (L := L) bs acc (liftCont Y k) s
        have hsplit_sum :
            ∑ q : LineagePair (L + 2),
              branchStep s (L + 1) (mergePair bs q) (acc ∪ bs.toFinset) (liftCont Y k) =
            (∑ q : {q : LineagePair (L + 2) // q.1 ⊆ I},
              branchStep s (L + 1) (mergePair bs q.1) (acc ∪ bs.toFinset) (liftCont Y k)) +
            (∑ q ∈ Finset.univ.filter (fun q : LineagePair (L + 2) => ¬ q.1 ⊆ I),
              branchStep s (L + 1) (mergePair bs q) (acc ∪ bs.toFinset) (liftCont Y k)) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun q : LineagePair (L + 2) => q.1 ⊆ I)]
          congr 1
          rw [Finset.sum_subtype (p := fun q : LineagePair (L + 2) => q.1 ⊆ I)
            (Finset.univ.filter fun q : LineagePair (L + 2) => q.1 ⊆ I) (fun _ => by simp)]
        have hghost_sum :
            ∑ q ∈ Finset.univ.filter (fun q : LineagePair (L + 2) => ¬ q.1 ⊆ I),
              branchStep s (L + 1) (mergePair bs q) (acc ∪ bs.toFinset) (liftCont Y k) =
            (((L + 2).choose 2 : ℝ) - (m'.choose 2 : ℝ)) *
              branchStep s m' bs' (restrictClusters Y acc) k := by
          have hterm : ∀ q ∈ Finset.univ.filter (fun q : LineagePair (L + 2) => ¬ q.1 ⊆ I),
              branchStep s (L + 1) (mergePair bs q) (acc ∪ bs.toFinset) (liftCont Y k) =
                branchStep s m' bs' (restrictClusters Y acc) k := by
            intro q hq
            have hnot : ¬ q.1 ⊆ I := (Finset.mem_filter.mp hq).2
            have hp := hghost q hnot
            have hlen : (restrictBlocks Y (mergePair bs q)).length = m' := hp.length_eq
            rw [ih (by omega) (mergePair_length hbs q) (by omega) _ s,
              restrictClusters_union, restrictClusters_toFinset]
            have h1 := branchStep_perm hk hNonempty hp hlen
              (restrictClusters Y acc ∪ bs'.toFinset) s
            rw [hlen]
            exact h1.trans (branchStep_union_toFinset s bs' (restrictClusters Y acc) k)
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hcard_tot : (Finset.univ.filter (fun q : LineagePair (L + 2) => q.1 ⊆ I)).card +
              (Finset.univ.filter (fun q : LineagePair (L + 2) => ¬ q.1 ⊆ I)).card =
              (L + 2).choose 2 := by
            rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, card_lineagePair]
          have hcard_act : (Finset.univ.filter (fun q : LineagePair (L + 2) => q.1 ⊆ I)).card =
              m'.choose 2 := by
            rw [← Fintype.card_subtype, ← Fintype.card_congr e, card_lineagePair]
          have hle : m'.choose 2 ≤ (L + 2).choose 2 := by omega
          have hsub : (Finset.univ.filter (fun q : LineagePair (L + 2) => ¬ q.1 ⊆ I)).card =
              (L + 2).choose 2 - m'.choose 2 := by omega
          rw [hsub, Nat.cast_sub hle]
        rcases eq_or_lt_of_le hNonempty with hm1 | hm2
        · have hm'1 : m' = 1 := hm1.symm
          have hact0 : ∑ q : {q : LineagePair (L + 2) // q.1 ⊆ I},
              branchStep s (L + 1) (mergePair bs q.1) (acc ∪ bs.toFinset) (liftCont Y k) = 0 := by
            rw [← Equiv.sum_comp e]
            have : IsEmpty (LineagePair m') := by
              rw [hm'1]; exact ⟨fun q => by
                have := q.2
                have hle : q.1.card ≤ Fintype.card (Fin 1) := Finset.card_le_univ _
                simp at hle; omega⟩
            simp
          have hd_rhs :
              HasDerivAt (fun u => branchStep u m' bs' (restrictClusters Y acc) k) 0 s := by
            simp_rw [hm'1, branchStep_one]
            exact hasDerivAt_const s _
          have hsub := hd_lhs.sub hd_rhs
          convert hsub using 1
          rw [sub_zero, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            card_lineagePair, nsmul_eq_mul, hsplit_sum, hact0, zero_add, hghost_sum]
          have hch1 : (m'.choose 2 : ℝ) = 0 := by simp [hm'1]
          rw [hch1]
          ring
        · obtain ⟨M, hM⟩ : ∃ M, m' = M + 2 := ⟨m' - 2, by omega⟩
          have hd_rhs : HasDerivAt (fun u => branchStep u m' bs' (restrictClusters Y acc) k)
              (∑ q' : LineagePair m',
                (branchStep s (m' - 1) (mergePair bs' q')
                  (restrictClusters Y acc ∪ bs'.toFinset) k -
                  branchStep s m' bs' (restrictClusters Y acc) k)) s := by
            have haux : ∀ k' : ℕ, k' = M + 2 →
                HasDerivAt (fun u => branchStep u k' bs' (restrictClusters Y acc) k)
                  (∑ q' : LineagePair k',
                    (branchStep s (k' - 1) (mergePair bs' q')
                      (restrictClusters Y acc ∪ bs'.toFinset) k -
                      branchStep s k' bs' (restrictClusters Y acc) k)) s := by
              rintro _ rfl
              exact hasDerivAt_branchStep (L := M) bs' (restrictClusters Y acc) k s
            exact haux m' hM
          have hact_sum :
              ∑ q : {q : LineagePair (L + 2) // q.1 ⊆ I},
                branchStep s (L + 1) (mergePair bs q.1) (acc ∪ bs.toFinset) (liftCont Y k) =
              ∑ q' : LineagePair m',
                branchStep s (m' - 1) (mergePair bs' q')
                  (restrictClusters Y acc ∪ bs'.toFinset) k := by
            rw [← Equiv.sum_comp e]
            refine Finset.sum_congr rfl fun q' _ => ?_
            have hp := hact q'
            have hlen : (restrictBlocks Y (mergePair bs (e q').1)).length = m' - 1 :=
              hp.length_eq.trans (mergePair_length rfl q')
            rw [ih (by omega) (mergePair_length hbs (e q').1) (by omega) _ s,
              restrictClusters_union, restrictClusters_toFinset]
            have h1 := branchStep_perm hk (by omega) hp hlen
              (restrictClusters Y acc ∪ bs'.toFinset) s
            simpa [hlen] using h1
          have hsub := hd_lhs.sub hd_rhs
          convert hsub using 1
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
            Finset.card_univ, Finset.card_univ, card_lineagePair, card_lineagePair,
            nsmul_eq_mul, nsmul_eq_mul, hsplit_sum, hact_sum, hghost_sum]
          ring
      exact sub_eq_zero.mp (eq_zero_of_hasDerivAt_neg_mul h0 hd t)

/-! ### Restriction of `exitLaw` and root `randomJoining` -/

private lemma mergeAlong_length {n m : ℕ} (bs : List (Finset (Fin n))) (h : RankedHistory m)
    (u : ℕ) (hb : bs.length = m) (hu : u ≤ m - 1) :
    (mergeAlong bs h u).length = m - u := by
  induction m generalizing bs u with
  | zero => simp [mergeAlong, hb]
  | succ m ih =>
    cases m with
    | zero =>
      have : u = 0 := by omega
      subst this
      simp [mergeAlong, hb]
    | succ L =>
      cases u with
      | zero => simp [mergeAlong, hb]
      | succ u' =>
        have heq : consHistory ((historyEquiv L).symm h).1 ((historyEquiv L).symm h).2 = h :=
          (historyEquiv L).apply_symm_apply h
        rw [← heq, mergeAlong_cons_succ]
        have h1 := ih (mergePair bs ((historyEquiv L).symm h).1)
          ((historyEquiv L).symm h).2 u' (mergePair_length hb _) (by omega)
        omega

private lemma exitLaw_congr {n : ℕ} (T : SpeciesTree n)
    (k₁ k₂ : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ)
    (h : ∀ m bs acc, 1 ≤ m → bs.length = m → k₁ m bs acc = k₂ m bs acc) :
    exitLaw T k₁ = exitLaw T k₂ := by
  induction T generalizing k₁ k₂ with
  | leaf i => exact h 1 [{i}] {{i}} le_rfl rfl
  | node l r t ihl ihr =>
    refine ihl _ _ fun ml bl al hml hbl => ihr _ _ fun mr br ar hmr hbr => ?_
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun hist => ?_)
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjm : j ≤ ml + mr := (Finset.mem_Icc.mp hj).2
    have hlen : (mergeAlong (bl ++ br) hist (ml + mr - j)).length = j := by
      have := mergeAlong_length (bl ++ br) hist (ml + mr - j) (by simp [hbl, hbr]) (by omega)
      omega
    exact h j _ _ hj1 hlen

private lemma exitLaw_addRootLength {n : ℕ} (t : ℝ) (T : SpeciesTree n)
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ) :
    exitLaw (addRootLength t T) k =
      exitLaw T (fun m bs acc => branchStep t m bs acc k) := by
  cases T with
  | leaf i =>
    simp [addRootLength, exitLaw, branchStep_one]
  | node l r s =>
    simp only [addRootLength, exitLaw]
    refine exitLaw_congr l _ _ fun ml bl al hml hbl =>
      exitLaw_congr r _ _ fun mr br ar hmr hbr => ?_
    exact (branchStep_add k (by omega) (by simp [hbl, hbr]) (al ∪ ar) s t).symm

private lemma mergeAlong_restrictBlocks_empty {n m : ℕ} (Y : Finset (Fin n))
    (bs : List (Finset (Fin n))) (h : RankedHistory m) (u : ℕ)
    (hb : bs.length = m) (hu : u ≤ m - 1) (hEmpty : restrictBlocks Y bs = []) :
    restrictBlocks Y (mergeAlong bs h u) = [] := by
  induction m generalizing bs u with
  | zero => simp [mergeAlong, hEmpty]
  | succ m ih =>
    cases m with
    | zero =>
      have : u = 0 := by omega
      subst this
      simp [mergeAlong, hEmpty]
    | succ L =>
      cases u with
      | zero => simp [mergeAlong, hEmpty]
      | succ u' =>
        have heq : consHistory ((historyEquiv L).symm h).1 ((historyEquiv L).symm h).2 = h :=
          (historyEquiv L).apply_symm_apply h
        rw [← heq, mergeAlong_cons_succ]
        set q := ((historyEquiv L).symm h).1
        have hgh : bs[pairMin q]'(by have := pairMin_lt_pairMax q; omega) ∩ Y = ∅ ∨
            bs[pairMax q]'(by have := pairMin_lt_pairMax q; omega) ∩ Y = ∅ := by
          left
          have hmem : bs[pairMin q]'(by have := pairMin_lt_pairMax q; omega) ∈ bs :=
            List.getElem_mem _
          by_contra hne
          have hmem' : bs[pairMin q]'(by have := pairMin_lt_pairMax q; omega) ∩ Y ∈
              restrictBlocks Y bs := by
            simp only [restrictBlocks, List.mem_filter, List.mem_map, decide_eq_true_eq]
            exact ⟨⟨_, hmem, rfl⟩, hne⟩
          rw [hEmpty] at hmem'
          simp at hmem'
        have hmp : restrictBlocks Y (mergePair bs q) = [] :=
          List.Perm.eq_nil ((restrictBlocks_mergePair_ghost Y hb q hgh).trans (by rw [hEmpty]))
        exact ih (mergePair bs q) ((historyEquiv L).symm h).2 u'
          (mergePair_length hb q) (by omega) hmp

private lemma cladesAlong_restrictClusters_empty {n m : ℕ} (Y : Finset (Fin n))
    (bs : List (Finset (Fin n))) (h : RankedHistory m) (t : ℕ)
    (hb : bs.length = m) (ht : t ≤ m - 1) (hEmpty : restrictBlocks Y bs = []) :
    restrictClusters Y (cladesAlong bs h t) = ∅ := by
  ext s
  simp only [restrictClusters, cladesAlong, Finset.mem_erase, Finset.mem_image,
    Finset.mem_biUnion, Finset.mem_range, List.mem_toFinset, Finset.notMem_empty, iff_false]
  rintro ⟨hne, b, ⟨u, hu, hbu⟩, rfl⟩
  have hu' : u ≤ m - 1 := by omega
  have hme := mergeAlong_restrictBlocks_empty Y bs h u hb hu' hEmpty
  have hmem : b ∩ Y ∈ restrictBlocks Y (mergeAlong bs h u) := by
    simp only [restrictBlocks, List.mem_filter, List.mem_map, decide_eq_true_eq]
    exact ⟨⟨b, hbu, rfl⟩, hne⟩
  rw [hme] at hmem
  simp at hmem

private lemma exitLaw_restrict_none_const {n : ℕ} (Y : Finset (Fin n)) (T : SpeciesTree n)
    (hnone : restrictTree Y T = none) (c : ℝ)
    (k : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ)
    (hk : ∀ m bs acc, 1 ≤ m → bs.length = m → restrictBlocks Y bs = [] →
      restrictClusters Y acc = ∅ → k m bs acc = c) :
    exitLaw T k = c := by
  induction T generalizing k c with
  | leaf i =>
    simp only [restrictTree] at hnone
    have hi : i ∉ Y := by
      by_contra h
      simp [h] at hnone
    have hinter : ({i} : Finset (Fin n)) ∩ Y = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hx⟩
      exact hi hx
    exact hk 1 [{i}] {{i}} le_rfl rfl
      (by simp [restrictBlocks, hinter]) (by simp [restrictClusters, hinter])
  | node l r t ihl ihr =>
    simp only [restrictTree] at hnone
    cases hl : restrictTree Y l with
    | some l' => cases hr : restrictTree Y r <;> simp [hl, hr] at hnone
    | none =>
      cases hr : restrictTree Y r with
      | some r' => simp [hl, hr] at hnone
      | none =>
        refine ihl hl c _ fun ml bl al hml hbl hbl0 hal0 => ?_
        refine ihr hr c _ fun mr br ar hmr hbr hbr0 har0 => ?_
        rw [branchStep, ← one_mul c, ← sum_tavareProb (show 1 ≤ ml + mr by omega) t,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        congr 1
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjm : j ≤ ml + mr := (Finset.mem_Icc.mp hj).2
        have heq : ∀ h : RankedHistory (ml + mr),
            k j (mergeAlong (bl ++ br) h (ml + mr - j))
              (al ∪ ar ∪ cladesAlong (bl ++ br) h (ml + mr - j)) = c := by
          intro h
          have hlen : (mergeAlong (bl ++ br) h (ml + mr - j)).length = j := by
            have := mergeAlong_length (bl ++ br) h (ml + mr - j) (by simp [hbl, hbr]) (by omega)
            omega
          have hbe : restrictBlocks Y (bl ++ br) = [] := by
            rw [restrictBlocks_append, hbl0, hbr0]; rfl
          have hme := mergeAlong_restrictBlocks_empty Y (bl ++ br) h (ml + mr - j)
            (by simp [hbl, hbr]) (by omega) hbe
          have hce := cladesAlong_restrictClusters_empty Y (bl ++ br) h (ml + mr - j)
            (by simp [hbl, hbr]) (by omega) hbe
          have hae : restrictClusters Y (al ∪ ar ∪ cladesAlong (bl ++ br) h (ml + mr - j)) = ∅ := by
            rw [restrictClusters_union, restrictClusters_union, hal0, har0, hce]
            simp
          exact hk j _ _ hj1 hlen hme hae
        simp_rw [heq]
        simp

private lemma mergeAlong_restrictBlocks_pos {n : ℕ} (Y : Finset (Fin n)) :
    ∀ {m : ℕ} (bs : List (Finset (Fin n))) (h : RankedHistory m) (u : ℕ),
      bs.length = m → u ≤ m - 1 → 1 ≤ (restrictBlocks Y bs).length →
      1 ≤ (restrictBlocks Y (mergeAlong bs h u)).length := by
  intro m
  induction m with
  | zero =>
    intro bs h u hb _ hp
    simp [restrictBlocks, List.eq_nil_of_length_eq_zero hb] at hp
  | succ m ih =>
    cases m with
    | zero =>
      intro bs h u hb hu hp
      have : u = 0 := by omega
      subst this
      simpa [mergeAlong] using hp
    | succ L =>
      intro bs h u hb hu hp
      cases u with
      | zero => simpa [mergeAlong] using hp
      | succ u' =>
        have heq : consHistory ((historyEquiv L).symm h).1 ((historyEquiv L).symm h).2 = h :=
          (historyEquiv L).apply_symm_apply h
        rw [← heq, mergeAlong_cons_succ]
        set q := ((historyEquiv L).symm h).1
        obtain ⟨I, e, hgh, hact⟩ := active_pair_bijection Y hb rfl
        by_cases hsub : q.1 ⊆ I
        · have h1 := hact (e.symm ⟨q, hsub⟩)
          simp only [Equiv.apply_symm_apply] at h1
          have hlen' : (restrictBlocks Y (mergePair bs q)).length =
              (restrictBlocks Y bs).length - 1 :=
            h1.length_eq.trans (mergePair_length rfl _)
          have h2le : 2 ≤ (restrictBlocks Y bs).length := by
            have hcard := (e.symm ⟨q, hsub⟩).2
            have hle : (e.symm ⟨q, hsub⟩).1.card ≤
                Fintype.card (Fin (restrictBlocks Y bs).length) := Finset.card_le_univ _
            simp at hle
            omega
          exact ih _ _ u' (mergePair_length hb q) (by omega) (by omega)
        · have h1 := hgh q hsub
          exact ih _ _ u' (mergePair_length hb q) (by omega) (by rw [h1.length_eq]; exact hp)

private lemma exitLaw_restrict_some_congr {n : ℕ} (Y : Finset (Fin n)) (T : SpeciesTree n) :
    ∀ {T' : SpeciesTree n} (_hY : restrictTree Y T = some T')
      (k₁ k₂ : ℕ → List (Finset (Fin n)) → Finset (Finset (Fin n)) → ℝ)
      (_hk₂ : PermInv k₂)
      (_hagree : ∀ m bs acc, 1 ≤ m → bs.length = m → 1 ≤ (restrictBlocks Y bs).length →
        k₁ m bs acc = liftCont Y k₂ m bs acc),
      exitLaw T k₁ = exitLaw T' k₂ := by
  induction T with
  | leaf i =>
    intro T' hY k₁ k₂ _ hagree
    simp only [restrictTree] at hY
    split_ifs at hY with hi
    · injection hY with hT'
      subst hT'
      have hinter : ({i} : Finset (Fin n)) ∩ Y = {i} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hi⟩⟩
      have hrb : restrictBlocks Y [{i}] = [{i}] := by simp [restrictBlocks, hinter]
      have hrc : restrictClusters Y {{i}} = {{i}} := by simp [restrictClusters, hinter]
      rw [exitLaw, exitLaw, hagree 1 [{i}] {{i}} le_rfl rfl (by simp [hrb])]
      simp [liftCont, hrb, hrc]
  | node l r t ihl ihr =>
    intro T' hY k₁ k₂ hk₂ hagree
    simp only [restrictTree] at hY
    cases hl : restrictTree Y l with
    | none =>
      cases hr : restrictTree Y r with
      | none => simp [hl, hr] at hY
      | some r' =>
        simp only [hl, hr, Option.some.injEq] at hY
        subst hY
        rw [exitLaw_addRootLength]
        refine exitLaw_restrict_none_const Y l hl _ _ fun ml bl al hml hbl hbl0 hal0 => ?_
        refine ihr hr _ (fun m bs acc => branchStep t m bs acc k₂)
          (fun m bs₁ bs₂ acc hp hlen => by
            rcases Nat.eq_zero_or_pos m with rfl | hm
            · simp [branchStep]
            · exact branchStep_perm hk₂ hm hp hlen acc t)
          fun mr br ar hmr hbr hbr_pos => ?_
        have hlen_app : (bl ++ br).length = ml + mr := by simp [hbl, hbr]
        have hrb_app : restrictBlocks Y (bl ++ br) = restrictBlocks Y br := by
          rw [restrictBlocks_append, hbl0, List.nil_append]
        have hrc_app : restrictClusters Y (al ∪ ar) = restrictClusters Y ar := by
          rw [restrictClusters_union, hal0, Finset.empty_union]
        have hbs_eq : branchStep t (ml + mr) (bl ++ br) (al ∪ ar) k₁ =
            branchStep t (ml + mr) (bl ++ br) (al ∪ ar) (liftCont Y k₂) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun hist => ?_)
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjm : j ≤ ml + mr := (Finset.mem_Icc.mp hj).2
          have hlen := mergeAlong_length (bl ++ br) hist (ml + mr - j) hlen_app (by omega)
          have hne_rb := mergeAlong_restrictBlocks_pos Y (bl ++ br) hist (ml + mr - j)
            hlen_app (by omega) (by rw [hrb_app]; exact hbr_pos)
          exact hagree j _ _ hj1 (by omega) hne_rb
        rw [hbs_eq, branchStep_restrict Y hk₂ (by omega) hlen_app (by rw [hrb_app]; exact hbr_pos),
          hrb_app, hrc_app]
        rfl
    | some l' =>
      cases hr : restrictTree Y r with
      | none =>
        simp only [hl, hr, Option.some.injEq] at hY
        subst hY
        rw [exitLaw_addRootLength]
        refine ihl hl _ (fun m bs acc => branchStep t m bs acc k₂)
          (fun m bs₁ bs₂ acc hp hlen => by
            rcases Nat.eq_zero_or_pos m with rfl | hm
            · simp [branchStep]
            · exact branchStep_perm hk₂ hm hp hlen acc t)
          fun ml bl al hml hbl hbl_pos => ?_
        refine exitLaw_restrict_none_const Y r hr _ _ fun mr br ar hmr hbr hbr0 har0 => ?_
        have hlen_app : (bl ++ br).length = ml + mr := by simp [hbl, hbr]
        have hrb_app : restrictBlocks Y (bl ++ br) = restrictBlocks Y bl := by
          rw [restrictBlocks_append, hbr0, List.append_nil]
        have hrc_app : restrictClusters Y (al ∪ ar) = restrictClusters Y al := by
          rw [restrictClusters_union, har0, Finset.union_empty]
        have hbs_eq : branchStep t (ml + mr) (bl ++ br) (al ∪ ar) k₁ =
            branchStep t (ml + mr) (bl ++ br) (al ∪ ar) (liftCont Y k₂) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun hist => ?_)
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjm : j ≤ ml + mr := (Finset.mem_Icc.mp hj).2
          have hlen := mergeAlong_length (bl ++ br) hist (ml + mr - j) hlen_app (by omega)
          have hne_rb := mergeAlong_restrictBlocks_pos Y (bl ++ br) hist (ml + mr - j)
            hlen_app (by omega) (by rw [hrb_app]; exact hbl_pos)
          exact hagree j _ _ hj1 (by omega) hne_rb
        rw [hbs_eq, branchStep_restrict Y hk₂ (by omega) hlen_app (by rw [hrb_app]; exact hbl_pos),
          hrb_app, hrc_app]
        rfl
      | some r' =>
        simp only [hl, hr, Option.some.injEq] at hY
        subst hY
        simp only [exitLaw]
        refine ihl hl _
          (fun ml' bl' al' => exitLaw r' fun mr' br' ar' =>
            branchStep t (ml' + mr') (bl' ++ br') (al' ∪ ar') k₂)
          (fun ml' bl₁ bl₂ al' hp hlen => by
            refine exitLaw_congr r' _ _ fun mr' br' ar' hmr' hbr' => ?_
            exact branchStep_perm hk₂ (by omega) (hp.append_right br') (by simp [hlen, hbr']) _ t)
          fun ml bl al hml hbl hbl_pos => ?_
        refine ihr hr _
          (fun mr' br' ar' => branchStep t ((restrictBlocks Y bl).length + mr')
            (restrictBlocks Y bl ++ br') (restrictClusters Y al ∪ ar') k₂)
          (fun mr' br₁ br₂ ar' hp hlen => by
            exact branchStep_perm hk₂ (by omega) (hp.append_left (restrictBlocks Y bl))
              (by simp [hlen]) _ t)
          fun mr br ar hmr hbr hbr_pos => ?_
        have hlen_app : (bl ++ br).length = ml + mr := by simp [hbl, hbr]
        have hrb_app : restrictBlocks Y (bl ++ br) = restrictBlocks Y bl ++ restrictBlocks Y br :=
          restrictBlocks_append Y bl br
        have hrb_pos : 1 ≤ (restrictBlocks Y (bl ++ br)).length := by
          rw [hrb_app, List.length_append]; omega
        have hbs_eq : branchStep t (ml + mr) (bl ++ br) (al ∪ ar) k₁ =
            branchStep t (ml + mr) (bl ++ br) (al ∪ ar) (liftCont Y k₂) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun hist => ?_)
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjm : j ≤ ml + mr := (Finset.mem_Icc.mp hj).2
          have hlen := mergeAlong_length (bl ++ br) hist (ml + mr - j) hlen_app (by omega)
          have hne_rb := mergeAlong_restrictBlocks_pos Y (bl ++ br) hist (ml + mr - j)
            hlen_app (by omega) hrb_pos
          exact hagree j _ _ hj1 (by omega) hne_rb
        rw [hbs_eq, branchStep_restrict Y hk₂ (by omega) hlen_app hrb_pos,
          hrb_app, List.length_append, restrictClusters_union]
        rfl

private noncomputable def rootStep {n : ℕ} (E : Finset (Finset (Fin n)) → Prop) [DecidablePred E]
    (m : ℕ) (bs : List (Finset (Fin n))) (acc : Finset (Finset (Fin n))) : ℝ :=
  ∫ h, (if E (acc ∪ cladesAlong bs h (m - 1)) then 1 else 0) ∂randomJoining m

private lemma rootStep_one {n : ℕ} (E : Finset (Finset (Fin n)) → Prop) [DecidablePred E]
    (bs : List (Finset (Fin n))) (acc : Finset (Finset (Fin n))) :
    rootStep E 1 bs acc = if E (acc ∪ bs.toFinset) then 1 else 0 := by
  simp [rootStep, cladesAlong_zero_eq]

private lemma rootStep_union_toFinset {n : ℕ} (E : Finset (Finset (Fin n)) → Prop) [DecidablePred E]
    (m : ℕ) (bs : List (Finset (Fin n))) (acc : Finset (Finset (Fin n))) :
    rootStep E m bs (acc ∪ bs.toFinset) = rootStep E m bs acc := by
  simp only [rootStep]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  dsimp only
  have hsub := toFinset_subset_cladesAlong bs h (m - 1)
  rw [Finset.union_assoc, Finset.union_eq_right.mpr hsub]

private lemma rootStep_succ {n L : ℕ} (E : Finset (Finset (Fin n)) → Prop) [DecidablePred E]
    (bs : List (Finset (Fin n))) (acc : Finset (Finset (Fin n))) :
    rootStep E (L + 2) bs acc =
      (((L + 2).choose 2 : ℕ) : ℝ)⁻¹ *
        ∑ q : LineagePair (L + 2), rootStep E (L + 1) (mergePair bs q) (acc ∪ bs.toFinset) := by
  rw [rootStep, integral_randomJoining_succ]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [rootStep, Nat.add_sub_cancel]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  dsimp only
  rw [show L + 2 - 1 = L + 1 by omega, cladesAlong_cons_succ, ← Finset.union_assoc]

private lemma rootStep_perm {n : ℕ} (E : Finset (Finset (Fin n)) → Prop) [DecidablePred E] :
    PermInv (rootStep E) := by
  intro m
  induction m with
  | zero =>
    intro bs₁ bs₂ acc hp _
    simp [rootStep, cladesAlong_zero_eq, perm_toFinset_eq hp]
  | succ m ih =>
    cases m with
    | zero =>
      intro bs₁ bs₂ acc hp _
      simp [rootStep_one, perm_toFinset_eq hp]
    | succ L =>
      intro bs₁ bs₂ acc hp h1
      have h2 : bs₂.length = L + 2 := hp.length_eq.symm.trans h1
      obtain ⟨σ₀, hσ₀⟩ := perm_exists_equiv hp
      let σ : Fin (L + 2) ≃ Fin (L + 2) :=
        (finCongr h1.symm).trans (σ₀.trans (finCongr h2))
      have hσ : ∀ i : Fin (L + 2), bs₁[i.1]'(by omega) = bs₂[(σ i).1]'(by omega) := fun i =>
        hσ₀ ⟨i.1, by omega⟩
      rw [rootStep_succ, rootStep_succ]
      congr 1
      conv_rhs => rw [← Equiv.sum_comp (mapPair σ)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [perm_toFinset_eq hp]
      exact ih _ _ _ (mergePair_perm_of_equiv h1 h2 σ hσ q) (mergePair_length h1 q)

private lemma branchStep_rootStep {n : ℕ} (E : Finset (Finset (Fin n)) → Prop) [DecidablePred E] :
    ∀ {m : ℕ}, 1 ≤ m → ∀ {bs : List (Finset (Fin n))}, bs.length = m →
      ∀ (acc : Finset (Finset (Fin n))) (t : ℝ),
        branchStep t m bs acc (rootStep E) = rootStep E m bs acc := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro _ bs _ acc t
      rw [branchStep_one, rootStep_one, rootStep_one]
      simp
    | succ L =>
      intro _ bs hbs acc t
      have h0 : branchStep 0 (L + 2) bs acc (rootStep E) - rootStep E (L + 2) bs acc = 0 := by
        rw [branchStep_zero (by omega), rootStep_union_toFinset, sub_self]
      have hd : ∀ s, HasDerivAt
          (fun u => branchStep u (L + 2) bs acc (rootStep E) - rootStep E (L + 2) bs acc)
          (-(((L + 2).choose 2 : ℝ) *
            (branchStep s (L + 2) bs acc (rootStep E) - rootStep E (L + 2) bs acc))) s := by
        intro s
        have h1 := (hasDerivAt_branchStep (L := L) bs acc (rootStep E) s).sub
          (hasDerivAt_const s (rootStep E (L + 2) bs acc))
        convert h1 using 1
        rw [sub_zero, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          card_lineagePair, nsmul_eq_mul]
        have hsum :
            ∑ q : LineagePair (L + 2),
              branchStep s (L + 1) (mergePair bs q) (acc ∪ bs.toFinset) (rootStep E) =
            ((L + 2).choose 2 : ℝ) * rootStep E (L + 2) bs acc := by
          have hch : (((L + 2).choose 2 : ℕ) : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ L + 2)).ne'
          have heq : ∑ q : LineagePair (L + 2),
              branchStep s (L + 1) (mergePair bs q) (acc ∪ bs.toFinset) (rootStep E) =
            ∑ q : LineagePair (L + 2),
              rootStep E (L + 1) (mergePair bs q) (acc ∪ bs.toFinset) :=
            Finset.sum_congr rfl fun q _ => ih (by omega) (mergePair_length hbs q) _ s
          rw [heq, rootStep_succ, ← mul_assoc, mul_inv_cancel₀ hch, one_mul]
        rw [hsum]
        ring
      exact sub_eq_zero.mp (eq_zero_of_hasDerivAt_neg_mul h0 hd t)

private lemma exitLaw_rootStep_eq_geneTreeProb {n : ℕ} (T : SpeciesTree n)
    (E : Finset (Finset (Fin n)) → Prop) [DecidablePred E] :
    exitLaw T (rootStep E) = geneTreeProb T E := by
  cases T with
  | leaf i =>
    simp [exitLaw, geneTreeProb, rootStep_one]
  | node l r t =>
    simp only [exitLaw, geneTreeProb]
    refine exitLaw_congr l _ _ fun ml bl al hml hbl =>
      exitLaw_congr r _ _ fun mr br ar hmr hbr => ?_
    exact branchStep_rootStep E (by omega) (by simp [hbl, hbr]) (al ∪ ar) t

private lemma rootStep_restrict {n : ℕ} (Y : Finset (Fin n))
    (E : Finset (Finset (Fin n)) → Prop) [DecidablePred E] :
    ∀ {m : ℕ}, 1 ≤ m → ∀ {bs : List (Finset (Fin n))}, bs.length = m →
      1 ≤ (restrictBlocks Y bs).length →
      ∀ (acc : Finset (Finset (Fin n))),
        rootStep (fun G => E (restrictClusters Y G)) m bs acc =
          rootStep E (restrictBlocks Y bs).length (restrictBlocks Y bs)
            (restrictClusters Y acc) := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro _ bs _ hNonempty acc
      have hm' : (restrictBlocks Y bs).length = 1 := by
        have hle : (restrictBlocks Y bs).length ≤ bs.length := by
          simpa [restrictBlocks] using List.length_filter_le (· ≠ ∅) (bs.map (· ∩ Y))
        omega
      rw [rootStep_one, hm', rootStep_one, restrictClusters_union, restrictClusters_toFinset]
    | succ L =>
      intro _ bs hbs hNonempty acc
      set bs' := restrictBlocks Y bs
      set m' := bs'.length
      obtain ⟨I, e, hghost, hact⟩ := active_pair_bijection Y hbs (rfl : bs'.length = m')
      have hch : (((L + 2).choose 2 : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ L + 2)).ne'
      rw [rootStep_succ]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun q : LineagePair (L + 2) => q.1 ⊆ I)]
      have hghost_sum :
          ∑ q ∈ Finset.univ.filter (fun q : LineagePair (L + 2) => ¬ q.1 ⊆ I),
            rootStep (fun G => E (restrictClusters Y G)) (L + 1) (mergePair bs q)
              (acc ∪ bs.toFinset) =
          (((L + 2).choose 2 : ℝ) - (m'.choose 2 : ℝ)) *
            rootStep E m' bs' (restrictClusters Y acc) := by
        have hterm : ∀ q ∈ Finset.univ.filter (fun q : LineagePair (L + 2) => ¬ q.1 ⊆ I),
            rootStep (fun G => E (restrictClusters Y G)) (L + 1) (mergePair bs q)
              (acc ∪ bs.toFinset) =
              rootStep E m' bs' (restrictClusters Y acc) := by
          intro q hq
          have hnot : ¬ q.1 ⊆ I := (Finset.mem_filter.mp hq).2
          have hp := hghost q hnot
          have hlen : (restrictBlocks Y (mergePair bs q)).length = m' := hp.length_eq
          rw [ih (by omega) (mergePair_length hbs q) (by omega),
            restrictClusters_union, restrictClusters_toFinset]
          have h1 := rootStep_perm E m' _ _ (restrictClusters Y acc ∪ bs'.toFinset) hp hlen
          rw [hlen]
          exact h1.trans (rootStep_union_toFinset E m' bs' (restrictClusters Y acc))
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard_tot : (Finset.univ.filter (fun q : LineagePair (L + 2) => q.1 ⊆ I)).card +
            (Finset.univ.filter (fun q : LineagePair (L + 2) => ¬ q.1 ⊆ I)).card =
            (L + 2).choose 2 := by
          rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, card_lineagePair]
        have hcard_act : (Finset.univ.filter (fun q : LineagePair (L + 2) => q.1 ⊆ I)).card =
            m'.choose 2 := by
          rw [← Fintype.card_subtype, ← Fintype.card_congr e, card_lineagePair]
        have hle : m'.choose 2 ≤ (L + 2).choose 2 := by omega
        have hsub : (Finset.univ.filter (fun q : LineagePair (L + 2) => ¬ q.1 ⊆ I)).card =
            (L + 2).choose 2 - m'.choose 2 := by omega
        rw [hsub, Nat.cast_sub hle]
      have hact_sum :
          ∑ q ∈ Finset.univ.filter (fun q : LineagePair (L + 2) => q.1 ⊆ I),
            rootStep (fun G => E (restrictClusters Y G)) (L + 1) (mergePair bs q)
              (acc ∪ bs.toFinset) =
          (m'.choose 2 : ℝ) * rootStep E m' bs' (restrictClusters Y acc) := by
        rw [Finset.sum_subtype (p := fun q : LineagePair (L + 2) => q.1 ⊆ I)
          (Finset.univ.filter fun q : LineagePair (L + 2) => q.1 ⊆ I)
          (fun _ => by simp), ← Equiv.sum_comp e]
        rcases eq_or_lt_of_le hNonempty with hm1 | hm2
        · have hm'1 : m' = 1 := hm1.symm
          have : IsEmpty (LineagePair m') := by
            rw [hm'1]; exact ⟨fun q => by
              have := q.2
              have hle : q.1.card ≤ Fintype.card (Fin 1) := Finset.card_le_univ _
              simp at hle; omega⟩
          simp [hm'1]
        · obtain ⟨M, hM⟩ : ∃ M, m' = M + 2 := ⟨m' - 2, by omega⟩
          have hterm : ∀ q' : LineagePair m',
              rootStep (fun G => E (restrictClusters Y G)) (L + 1) (mergePair bs (e q').1)
                (acc ∪ bs.toFinset) =
              rootStep E (m' - 1) (mergePair bs' q') (restrictClusters Y acc ∪ bs'.toFinset) := by
            intro q'
            have hp := hact q'
            have hlen : (restrictBlocks Y (mergePair bs (e q').1)).length = m' - 1 :=
              hp.length_eq.trans (mergePair_length rfl q')
            rw [ih (by omega) (mergePair_length hbs (e q').1) (by omega),
              restrictClusters_union, restrictClusters_toFinset]
            have h1 := rootStep_perm E (m' - 1) _ _ (restrictClusters Y acc ∪ bs'.toFinset) hp hlen
            simpa [hlen] using h1
          rw [Finset.sum_congr rfl (fun q' _ => hterm q')]
          have haux : ∀ k' : ℕ, k' = M + 2 →
              ∑ q' : LineagePair k',
                rootStep E (k' - 1) (mergePair bs' q') (restrictClusters Y acc ∪ bs'.toFinset) =
              (k'.choose 2 : ℝ) * rootStep E k' bs' (restrictClusters Y acc) := by
            rintro _ rfl
            have hch' : (((M + 2).choose 2 : ℕ) : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ M + 2)).ne'
            rw [rootStep_succ, ← mul_assoc, mul_inv_cancel₀ hch', one_mul]
            rfl
          exact haux m' hM
      rw [hact_sum, hghost_sum]
      have hsum_eq :
          (m'.choose 2 : ℝ) * rootStep E m' bs' (restrictClusters Y acc) +
            (((L + 2).choose 2 : ℝ) - (m'.choose 2 : ℝ)) *
              rootStep E m' bs' (restrictClusters Y acc) =
          (((L + 2).choose 2 : ℕ) : ℝ) * rootStep E m' bs' (restrictClusters Y acc) := by ring
      rw [hsum_eq, ← mul_assoc, inv_mul_cancel₀ hch, one_mul]

/-- **Independent taxon deletion commutes with the multispecies coalescent** (Nute, Chou, Molloy
and Warnow 2018, Lemma 2). Let `T` be a model species tree on the taxa `Fin n` (`Admissible`:
each taxon labels exactly one leaf and every internal branch has positive length), and let `Y` be
a set of taxa such that `T` restricted to `Y` (`restrictTree`) is the species tree `T'`. Then for
every event `E` of gene trees, the probability under the multispecies coalescent on `T` that the
gene tree restricted to `Y` (`restrictClusters`) lies in `E` is the probability of `E` under the
multispecies coalescent on `T'`. -/
public theorem geneTreeProb_restrictClusters {n : ℕ} {T : SpeciesTree n}
    (hT : Admissible T) {Y : Finset (Fin n)} {T' : SpeciesTree n}
    (hY : restrictTree Y T = some T') (E : Finset (Finset (Fin n)) → Prop) [DecidablePred E] :
    geneTreeProb T (fun G => E (restrictClusters Y G)) = geneTreeProb T' E := by
  have _ : Admissible T := hT
  rw [← exitLaw_rootStep_eq_geneTreeProb T, ← exitLaw_rootStep_eq_geneTreeProb T']
  refine exitLaw_restrict_some_congr Y T hY (rootStep fun G => E (restrictClusters Y G))
    (rootStep E) (rootStep_perm E) fun m bs acc hm hbs hrb => ?_
  exact rootStep_restrict Y E hm hbs hrb acc

end WantedExt.Biology.PopulationGenetics.TaxonDeletionWanted
