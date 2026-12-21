/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.CancerGenomics.ConnectedKSetLogRank

import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate

/-!
# NP-hardness of the max k-set log-rank problem

This module proves `maxKSetLogRank_npHard`.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.ConnectedKSetLogRankWanted

open Domains.Biology.CancerGenomics.ConnectedKSetLogRank

section Helpers

open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Computability

-- The only observed death has two patients at risk, exactly one of whom is mutated.
private theorem logRank_penultimate {m : ℕ} (x c : Fin m → Bool) (death last : Fin m)
    (hd : death.val + 2 = m) (hl : last.val + 1 = m)
    (hc : ∀ j, c j = decide (j = death)) (hx : x death = true) (hz : x last = false) :
    logRank x c = 1 / 2 := by
  classical
  have hdis : Disjoint (Finset.univ.filter fun j : Fin m => j < death)
      ({death, last} : Finset (Fin m)) := by
    refine Finset.disjoint_left.mpr fun j hj he => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with hjd | hjl
    · exact (lt_irrefl _ (hjd ▸ hj)).elim
    · have hl' : last.val < death.val := hjl ▸ hj
      omega
  have heq : (Finset.univ.filter fun j : Fin m => j < death) ∪ {death, last} =
      Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, iff_true]
    by_cases h : j < death
    · exact Or.inl h
    · right
      have hj := j.isLt
      change ¬ j.val < death.val at h
      by_cases h' : j.val = death.val
      · exact Or.inl (Fin.ext h')
      · exact Or.inr (Fin.ext (by omega))
  have hne : death ≠ last := fun h => by
    have := congrArg Fin.val h
    omega
  have hsum : mutatedCount x = mutatedBefore x death + 1 := by
    unfold mutatedCount mutatedBefore
    rw [← heq, Finset.sum_union hdis, Finset.sum_insert (by simpa using hne)]
    simp [hx, hz, heq]
  have hd' : (m : ℝ) = (death.val : ℝ) + 2 := by exact_mod_cast hd.symm
  have hm : (m : ℝ) - (death.val : ℝ) = 2 := by linarith
  rw [logRank, Finset.sum_eq_single death]
  · rw [hc, hx, hsum, Nat.cast_add, hm]
    norm_num
  · intro j _ hj
    simp [hc, hj]
  · simp

-- If r patients are mutated, r (p² + 1 - r) - p² = (r - 1) (p² - r).
-- Two fixed mutations exclude the smaller equality case.
private theorem threshold_iff_full {m p : ℕ} (x c : Fin m → Bool) (last : Fin m)
    (hm : m = p ^ 2 + 1) (hz : x last = false)
    (htwo : 2 ≤ mutatedCount x) (hrank : logRank x c = 1 / 2) :
    (1 : ℝ) / (2 * (p : ℝ)) ≤
      logRank x c / Real.sqrt ((mutatedCount x : ℝ) * (m - mutatedCount x)) ↔
      ∀ j, j ≠ last → x j = true := by
  classical
  let r := mutatedCount x
  have hsum : r = ∑ j ∈ Finset.univ.erase last, (x j).toNat := by
    have h := Finset.sum_erase_add (Finset.univ : Finset (Fin m))
      (fun j => (x j).toNat) (Finset.mem_univ last)
    simpa [r, mutatedCount, hz] using h.symm
  have hcard : (Finset.univ.erase last : Finset (Fin m)).card = p ^ 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ last)]
    simp [hm]
  have hle : ∀ j ∈ Finset.univ.erase last, (x j).toNat ≤ 1 := fun j _ => Bool.toNat_le _
  have hr : r ≤ p ^ 2 := by
    rw [hsum, ← hcard]
    simpa using Finset.sum_le_sum hle
  have hfull : r = p ^ 2 ↔ ∀ j, j ≠ last → x j = true := by
    rw [hsum, ← hcard, ← Nat.mul_one (Finset.univ.erase last).card,
      ← Finset.sum_const_nat (m := 1), Finset.sum_eq_sum_iff_of_le hle]
    all_goals simp
  rw [← hfull, hrank]
  change (1 : ℝ) / (2 * (p : ℝ)) ≤ (1 / 2) / Real.sqrt ((r : ℝ) * (m - r)) ↔ _
  have hp : (0 : ℝ) < p := by
    exact_mod_cast (show 0 < p by
      by_contra! h
      have hp₀ : p = 0 := by omega
      simp [hp₀] at hr
      change 2 ≤ r at htwo
      omega)
  have hr₁ : (1 : ℝ) < r := by exact_mod_cast (show 1 < r from htwo)
  have hr₂ : (r : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast hr
  have hm' : (m : ℝ) = (p : ℝ) ^ 2 + 1 := by exact_mod_cast hm
  rw [hm']
  have hprod : 0 < (r : ℝ) * ((p : ℝ) ^ 2 + 1 - r) :=
    mul_pos (by linarith) (by linarith)
  rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.2 hprod)]
  constructor
  · intro h
    have hs : Real.sqrt ((r : ℝ) * ((p : ℝ) ^ 2 + 1 - r)) ≤ p := by linarith
    have hsq := Real.sq_sqrt hprod.le
    have hfac : 0 ≤ ((r : ℝ) - 1) * ((p : ℝ) ^ 2 - r) :=
      mul_nonneg (by linarith) (sub_nonneg.2 hr₂)
    have hzero : ((r : ℝ) - 1) * ((p : ℝ) ^ 2 - r) = 0 := by
      have := mul_nonneg (sub_nonneg.mpr hs)
        (add_nonneg hp.le (Real.sqrt_nonneg ((r : ℝ) * ((p : ℝ) ^ 2 + 1 - r))))
      nlinarith only [this, hsq, hfac]
    rcases mul_eq_zero.mp hzero with h₀ | h₀
    · linarith
    · have : (r : ℝ) = (p : ℝ) ^ 2 := by linarith
      exact_mod_cast this
  · intro h
    have h' : (r : ℝ) = (p : ℝ) ^ 2 := by exact_mod_cast h
    rw [h']
    ring_nf
    rw [Real.sqrt_sq hp.le]

-- One column per encoded pair. Every selected vertex covers a nonedge column.
private def hits (n : ℕ) (bits : List Bool) (g j : ℕ) : Bool :=
  !bits.getD j false ||
    decide (g = ((pairs n).getD j (0, 0)).1 ∨ g = ((pairs n).getD j (0, 0)).2)

-- With q graph columns, the padding makes the number of nonfinal patients a square.
private def padding (q : ℕ) : ℕ := q * q + 3 * q + 4

private def coverInstance (k n : ℕ) (bits : List Bool) : KSetInstance :=
  let q := bits.length
  (List.replicate (q + padding q - 1) false ++ [true, false],
    (List.range n).map (fun g =>
      ((List.range q).map (hits n bits g) ++ List.replicate (padding q) true) ++ [false]),
    k, false, 1, 2 * (q + 2))

private theorem coverInstance_patients (k n : ℕ) (bits : List Bool) :
    (coverInstance k n bits).numPatients = bits.length + padding bits.length + 1 := by
  change (List.replicate _ false ++ [true, false]).length = _
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  have : 0 < padding bits.length := by simp [padding]
  omega

private theorem coverInstance_genes (k n : ℕ) (bits : List Bool) :
    (coverInstance k n bits).numGenes = n := by
  change ((List.range n).map _).length = n
  rw [List.length_map, List.length_range]

private theorem coverInstance_wellFormed (k n : ℕ) (bits : List Bool) :
    (coverInstance k n bits).WellFormed := by
  constructor
  · change ∀ r ∈ (coverInstance k n bits).2.1,
      r.length = (coverInstance k n bits).numPatients
    rw [coverInstance_patients]
    rintro r hr
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hr
    simp [Nat.add_assoc]
  · change 0 < 2 * (bits.length + 2)
    positivity

private theorem coverInstance_censoring (k n : ℕ) (bits : List Bool)
    (j : Fin (coverInstance k n bits).numPatients) :
    (coverInstance k n bits).censoring j =
      decide (j.val + 2 = (coverInstance k n bits).numPatients) := by
  have hj := j.isLt
  have hm := coverInstance_patients k n bits
  let a := List.replicate (bits.length + padding bits.length - 1) false
  have hidx : j.val < (a ++ [true, false]).length := by
    have ha : (a ++ [true, false]).length = (coverInstance k n bits).numPatients := rfl
    rwa [ha]
  change (a ++ [true, false])[j.val]'hidx = _
  have ha : a.length = bits.length + padding bits.length - 1 := List.length_replicate
  by_cases h : j.val < bits.length + padding bits.length - 1
  · have h' : j.val < a.length := ha.symm ▸ h
    rw [List.getElem_append_left h']
    change (List.replicate _ false)[j.val] = _
    rw [List.getElem_replicate]
    exact (decide_eq_false (by omega)).symm
  · have h' : a.length ≤ j.val := by rw [ha]; omega
    rw [List.getElem_append_right h']
    have hd : j.val - (bits.length + padding bits.length - 1) = 0 ∨
        j.val - (bits.length + padding bits.length - 1) = 1 := by
      have : 0 < padding bits.length := by simp [padding]
      omega
    have hp : 0 < padding bits.length := by simp [padding]
    rcases hd with hd | hd
    · have h₀ : j.val - a.length = 0 := by rw [ha]; exact hd
      have htrue : j.val + 2 = (coverInstance k n bits).numPatients := by omega
      simp [h₀, htrue]
    · have h₁ : j.val - a.length = 1 := by rw [ha]; exact hd
      have hfalse : j.val + 2 ≠ (coverInstance k n bits).numPatients := by omega
      simp [h₁, hfalse]

private theorem coverInstance_mutation (k n : ℕ) (bits : List Bool)
    (g : Fin (coverInstance k n bits).numGenes) (j : Fin (coverInstance k n bits).numPatients) :
    (coverInstance k n bits).mutation g j =
      if j.val < bits.length then hits n bits g.val j.val
      else decide (j.val + 1 < (coverInstance k n bits).numPatients) := by
  have hg : g.val < n := g.isLt.trans_le (coverInstance_genes k n bits).le
  have hj := j.isLt
  have hm := coverInstance_patients k n bits
  have hrow : (coverInstance k n bits).2.1[g.val] =
      ((List.range bits.length).map (hits n bits g.val) ++
        List.replicate (padding bits.length) true) ++ [false] := by
    change ((List.range n).map _)[g.val] = _
    simp
  unfold KSetInstance.mutation
  rw [List.get_eq_getElem, hrow]
  have hj' : j.val < (((List.range bits.length).map (hits n bits g.val) ++
      List.replicate (padding bits.length) true) ++ [false]).length := by simpa only
      [List.length_append, List.length_map, List.length_range, List.length_replicate,
        List.length_cons, List.length_nil, Nat.zero_add] using (show
          j.val < bits.length + padding bits.length + 1 by omega)
  rw [List.getD_eq_getElem _ _ hj']
  split
  · rename_i h
    have h' : j.val < ((List.range bits.length).map (hits n bits g.val) ++
        List.replicate (padding bits.length) true).length := by
      simp
      omega
    rw [List.getElem_append_left h', List.getElem_append_left (by simpa using h)]
    simp
  · rename_i h
    by_cases hj' : j.val + 1 < (coverInstance k n bits).numPatients
    · rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simpa using Nat.le_of_not_gt h)]
      simp [hj']
    · rw [List.getElem_append_right (by simp; omega)]
      simp [hj', show j.val - (bits.length + padding bits.length) = 0 by omega]

private theorem coverage_true {G : Type*} {m : ℕ} (M : G → Fin m → Bool)
    (S : Finset G) (j : Fin m) : coverage M S j = true ↔ ∃ g ∈ S, M g j = true := by
  simp only [coverage, decide_eq_true_eq]

private theorem fullCoverage_iff_cover {k n : ℕ} {bits : List Bool}
    (hlen : bits.length = (pairs n).length)
    (S : Finset (Fin (coverInstance k n bits).numGenes)) (hS : S.Nonempty) :
    (∀ j : Fin (coverInstance k n bits).numPatients,
      j.val + 1 < (coverInstance k n bits).numPatients →
      coverage (coverInstance k n bits).mutation S j = true) ↔
      (toGraph n bits).IsVertexCover
        (S.map (finCongr (coverInstance_genes k n bits)).toEmbedding :
          Set (Fin n)) := by
  classical
  let e := (finCongr (coverInstance_genes k n bits)).toEmbedding
  change _ ↔ (toGraph n bits).IsVertexCover (↑(S.map e) : Set (Fin n))
  have hm := coverInstance_patients k n bits
  have hp : 0 < padding bits.length := by simp [padding]
  have hmem (a : Fin n) : a ∈ S.map e ↔ ∃ g ∈ S, g.val = a.val := by
    simp only [Finset.mem_map]
    exact exists_congr fun g => and_congr_right fun _ => ⟨fun h => congrArg Fin.val h,
      fun h => Fin.ext h⟩
  constructor
  · intro hall
    have hit {u v : Fin n} (h : u.val < v.val) (ha : (toGraph n bits).Adj u v) :
        u ∈ S.map e ∨ v ∈ S.map e := by
      have hpair : (u.val, v.val) ∈ pairs n := mem_pairs.mpr ⟨h, v.isLt⟩
      let t := (pairs n).idxOf (u.val, v.val)
      have ht : t < (pairs n).length := List.idxOf_lt_length_of_mem hpair
      have hbit : bits.getD t false = true := by
        rw [List.getD_eq_getElem _ _ (by omega), ← adjBits_eq_getElem hlen h v.isLt]
        exact ha.2
      have hab : (pairs n).getD t (0, 0) = (u.val, v.val) := by
        rw [List.getD_eq_getElem _ _ ht]
        exact List.getElem_idxOf ht
      let j : Fin (coverInstance k n bits).numPatients := ⟨t, by omega⟩
      obtain ⟨g, hg, hgj⟩ := (coverage_true _ _ _).1 (hall j (by change t + 1 < _; omega))
      rw [coverInstance_mutation, ite_eq_left (show t < bits.length by omega)] at hgj
      change hits n bits g.val t = true at hgj
      simp only [hits, hbit, hab, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hgj
      exact hgj.imp (fun h => (hmem u).2 ⟨g, hg, h⟩) (fun h => (hmem v).2 ⟨g, hg, h⟩)
    intro u v hadj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hadj.1) with h | h
    · exact hit h hadj
    · exact (hit h hadj.symm).symm
  · intro hcov j hj
    apply (coverage_true _ _ _).2
    by_cases h : j.val < bits.length
    · have hm' (g : Fin (coverInstance k n bits).numGenes) :
          (coverInstance k n bits).mutation g j = hits n bits g.val j.val := by
        simp [coverInstance_mutation, h]
      cases hb : bits.getD j.val false with
      | false =>
        obtain ⟨g, hg⟩ := hS
        exact ⟨g, hg, by rw [hm', hits, hb]; rfl⟩
      | true =>
        have hjp : j.val < (pairs n).length := hlen ▸ h
        generalize he : (pairs n)[j.val]'hjp = uv
        obtain ⟨u, v⟩ := uv
        have he' : (pairs n).getD j.val (0, 0) = (u, v) := by
          rwa [List.getD_eq_getElem _ _ hjp]
        have hp' : (u, v) ∈ pairs n := he ▸ List.getElem_mem hjp
        obtain ⟨huv, hv⟩ := mem_pairs.mp hp'
        let U : Fin n := ⟨u, huv.trans hv⟩
        let V : Fin n := ⟨v, hv⟩
        have hadj : (toGraph n bits).Adj U V := by
          refine ⟨fun h => huv.ne (congrArg Fin.val h), ?_⟩
          rw [adjBits_eq_getElem hlen huv hv]
          have hidx := (pairs_nodup n).idxOf_getElem j.val hjp
          rw [he] at hidx
          rw [← List.getD_eq_getElem _ _ (by rw [hidx]; exact h), hidx]
          exact hb
        rcases hcov hadj with hU | hV
        · obtain ⟨g, hg, hgu⟩ := (hmem U).1 hU
          refine ⟨g, hg, ?_⟩
          rw [hm', hits, he']
          have hhit : g.val = u ∨ g.val = v := Or.inl hgu
          change (!_ || decide (g.val = u ∨ g.val = v)) = true
          rw [decide_eq_true hhit, Bool.or_true]
        · obtain ⟨g, hg, hgv⟩ := (hmem V).1 hV
          refine ⟨g, hg, ?_⟩
          rw [hm', hits, he']
          have hhit : g.val = u ∨ g.val = v := Or.inr hgv
          change (!_ || decide (g.val = u ∨ g.val = v)) = true
          rw [decide_eq_true hhit, Bool.or_true]
    · obtain ⟨g, hg⟩ := hS
      exact ⟨g, hg, by simp [coverInstance_mutation, h, hj]⟩

private theorem coverInstance_feasible {k n : ℕ} {bits : List Bool}
    (hk : 0 < k) (hlen : bits.length = (pairs n).length) :
    (coverInstance k n bits).Feasible ↔
      ∃ S : Finset (Fin n), S.card = k ∧ (toGraph n bits).IsVertexCover (S : Set (Fin n)) := by
  classical
  let i := coverInstance k n bits
  let e : Fin i.numGenes ≃ Fin n := finCongr (coverInstance_genes k n bits)
  change (∃ S : Finset (Fin i.numGenes), S.card = k ∧ i.threshold ≤ score i.mutation i.censoring S)
    ↔ _
  have hscore (S : Finset (Fin i.numGenes)) (hS : S.card = k) :
      i.threshold ≤ score i.mutation i.censoring S ↔
        (toGraph n bits).IsVertexCover (↑(S.map e.toEmbedding) : Set (Fin n)) := by
    have hn : S.Nonempty := Finset.card_pos.mp (hS.symm ▸ hk)
    have hm : i.numPatients = _ := coverInstance_patients k n bits
    have hp : 3 ≤ padding bits.length := by unfold padding; omega
    let last : Fin i.numPatients := ⟨bits.length + padding bits.length, by omega⟩
    let death : Fin i.numPatients := ⟨bits.length + padding bits.length - 1, by omega⟩
    let prev : Fin i.numPatients := ⟨bits.length + padding bits.length - 2, by omega⟩
    let x := coverage i.mutation S
    have hl : last.val + 1 = i.numPatients := hm.symm
    have hd : death.val + 2 = i.numPatients := by dsimp [death]; omega
    have hv : prev.val + 3 = i.numPatients := by
      change bits.length + padding bits.length - 2 + 3 = i.numPatients
      omega
    have hc (j : Fin i.numPatients) : i.censoring j = decide (j = death) := by
      rw [coverInstance_censoring]
      congr 1
      exact propext ⟨fun h => Fin.ext (by
        have h' : j.val + 2 = i.numPatients := h
        omega), fun h => h.symm ▸ hd⟩
    have hx (j : Fin i.numPatients) (h : bits.length ≤ j.val) :
        x j = decide (j.val + 1 < i.numPatients) := by
      change coverage (coverInstance k n bits).mutation S j = _
      rw [Bool.eq_iff_iff, coverage_true, decide_eq_true_eq]
      simp only [coverInstance_mutation, ite_eq_right (Nat.not_lt.mpr h), decide_eq_true_eq]
      exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => by
        obtain ⟨g, hg⟩ := hn
        exact ⟨g, hg, hj⟩⟩
    have hlast : x last = false := by rw [hx last (by dsimp [last]; omega)]; simp [hl]
    have hdeath : x death = true := by
      rw [hx death (by dsimp [death]; omega)]
      exact decide_eq_true (by omega)
    have hprev : x prev = true := by
      rw [hx prev (by dsimp [prev]; omega)]
      exact decide_eq_true (by omega)
    have hne : death ≠ prev := fun h => by
      have := congrArg Fin.val h
      omega
    have htwo : 2 ≤ mutatedCount x := by
      calc
        2 = ∑ j ∈ ({death, prev} : Finset (Fin i.numPatients)), (x j).toNat := by
          simp [Finset.sum_insert, hne, hdeath, hprev]
        _ ≤ mutatedCount x := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    have hp' : i.numPatients = (bits.length + 2) ^ 2 + 1 := by
      rw [hm]
      unfold padding
      ring
    have hthreshold : i.threshold = (1 : ℝ) / (2 * ((bits.length + 2 : ℕ) : ℝ)) := by
      simp [i, coverInstance, KSetInstance.threshold]
    rw [hthreshold, score, threshold_iff_full x i.censoring last hp' hlast htwo
      (logRank_penultimate x i.censoring death last hd hl hc hdeath hlast)]
    convert fullCoverage_iff_cover hlen S hn using 2
    rename_i j
    have hj : j ≠ last ↔ j.val + 1 < i.numPatients := ⟨fun h => by
      have hj := j.isLt
      by_contra! h'
      exact h (Fin.ext (by omega)), fun h h' => by subst j; omega⟩
    rw [hj]
  constructor
  · rintro ⟨S, hS, hs⟩
    exact ⟨S.map e.toEmbedding, by simpa using hS, (hscore S hS).mp hs⟩
  · rintro ⟨S, hS, hs⟩
    let T := S.map e.symm.toEmbedding
    have hT : T.card = k := by simpa [T] using hS
    refine ⟨T, hT, (hscore T hT).mpr ?_⟩
    simpa [T, Finset.map_map] using hs

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode polySize)
open MetaMathlibExt.Complexity.NPComplete.CardinalitySubsetSum (polyFramedLength)

private abbrev Word := List Bool

private theorem polyCongr {α : Type} [BitstringEncoding α] {f g : Word → α}
    (hf : IsPolyTime f) (he : ∀ s, f s = g s) : IsPolyTime g :=
  funext he ▸ hf

private theorem polyIdentity : IsPolyTime (id : Word → Word) :=
  ⟨Turing.idComputableInPolyTime _⟩

private theorem polyLength {f : Word → Word} (hf : IsPolyTime f) :
    IsPolyTime fun s => encodeNat (f s).length := by
  have he (u : Word) : firstFrame (delimit u) = u := by
    simpa only [List.append_nil] using firstFrame_delimit u []
  simpa only [Function.comp_def, he] using (hf.comp polyFramedLength).comp polyFirstFrame

private theorem polyLengthLt {f g : Word → Word} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => decide ((f s).length < (g s).length) := by
  simpa using polyNatLt (polyLength hf) (polyLength hg)

private theorem encodeList_flatMap {α : Type} [BitstringEncoding α] (xs : List α) :
    bitEncode xs = xs.flatMap (delimit ∘ bitEncode) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change delimit (bitEncode a) ++ bitEncode xs = _
    rw [ih]
    rfl

private theorem length_filter_range (n t : ℕ) :
    ((List.range n).filter (t < ·)).length = n - 1 - t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : t < n <;> simp [h] <;> omega

-- At reversed index t, count the indices greater than t to recover the vertex number.
private theorem polyDescending :
    IsPolyTime fun s => encodeNat ((afterFrame s).length - 1 - (firstFrame s).length) := by
  have h : IsPolyTime fun s =>
      (List.range (afterFrame s).length).flatMap fun i =>
        if (firstFrame s).length < i then [false] else [] :=
    by simpa only [List.length_replicate] using
      polyTabulate polyAfterFrame polyFirstFrame
        (f := fun i t => if t.length < i.length then [false] else [])
        (by simpa only [decide_eq_true_eq] using
          polyIte (polyLengthLt polyAfterFrame polyFirstFrame) (polyConst [false]) (polyConst []))
  apply polyCongr (polyLength h)
  intro s
  rw [← length_filter_range]
  congr 1
  generalize (List.range (afterFrame s).length) = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.filter_cons]
    by_cases hi : (firstFrame s).length < i <;> simp [hi, Nat.add_comm]

private theorem reverse_range_map (n : ℕ) :
    (List.range n).reverse = (List.range n).map (fun j => n - 1 - j) := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    rw [List.getElem_reverse, List.getElem_map]
    simp

private theorem polyPairs : IsPolyTime fun s : Word => bitEncode (pairs s.length) := by
  have hj : IsPolyTime fun s => encodeNat ((afterFrame (afterFrame s)).length - 1 -
      (firstFrame s).length) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack polyFirstFrame (polyAfterFrame.comp polyAfterFrame)).comp polyDescending
  have hi := polyLength (polyAfterFrame.comp polyFirstFrame)
  have hc : IsPolyTime fun s =>
      if (firstFrame (afterFrame s)).length <
          (afterFrame (afterFrame s)).length - 1 - (firstFrame s).length
      then delimit (delimit (encodeNat (firstFrame (afterFrame s)).length) ++
          encodeNat ((afterFrame (afterFrame s)).length - 1 - (firstFrame s).length))
      else [] := by
    simpa using polyIte (polyNatLt hi hj) ((polyPack hi hj).comp polyDelimit) (polyConst [])
  let cell (j s : Word) :=
    if (firstFrame s).length < (afterFrame s).length - 1 - j.length then
      delimit (delimit (encodeNat (firstFrame s).length) ++
        encodeNat ((afterFrame s).length - 1 - j.length))
    else []
  let row (i s : Word) := (List.range s.length).flatMap fun j =>
    cell (List.replicate j false) (delimit i ++ s)
  have hrow : IsPolyTime fun s => row (firstFrame s) (afterFrame s) := by
    apply polyCongr (polyTabulate polyAfterFrame polyIdentity (f := cell) hc)
    intro s
    simp [row, cell]
  have h := polyTabulate polyIdentity polyIdentity (f := row) hrow
  convert h using 2 with s
  simp only [row, cell, id_eq, List.length_replicate, firstFrame_delimit, afterFrame_delimit]
  rw [encodeList_flatMap, pairs, List.flatMap_assoc]
  apply List.flatMap_congr
  intro i _
  rw [reverse_range_map, List.filter_map, List.flatMap_map, List.flatMap_map]
  have he (a b : ℕ) : bitEncode (a, b) = delimit (encodeNat a) ++ encodeNat b := rfl
  simp only [Function.comp_def, he]
  generalize List.range s.length = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    by_cases h : i < s.length - 1 - j
    · simp [h, ih]
    · simp [h, ih]

private theorem frameAt_encode {α : Type} [BitstringEncoding α] (xs : List α) (j : ℕ) :
    frameAt (encodeNat j) (bitEncode xs) = (xs.map bitEncode).getD j [] := by
  change frameAt (encodeNat j) (((xs.map bitEncode).map delimit).flatten) = _
  rw [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]

private theorem polyHit {n b g j : Word → Word} (hn : IsPolyTime n) (hb : IsPolyTime b)
    (hg : IsPolyTime g) (hj : IsPolyTime j) :
    IsPolyTime fun s => hits (n s).length (b s) (g s).length (j s).length := by
  let a s := frameAt (encodeNat (j s).length) (bitEncode (pairs (n s).length))
  have ha : IsPolyTime a := polyFrameAt (polyLength hj) (hn.comp polyPairs)
  have hbit : IsPolyTime (fun s =>
      (frameAt (encodeNat (j s).length) (bitEncode (b s))).headD false) :=
    polyHead (polyFrameAt (polyLength hj) (hb.comp polyEncode))
  have h₁ := polyNatEq (polyLength hg) (ha.comp polyFirstFrame)
  have h₂ := polyNatEq (polyLength hg) (ha.comp polyAfterFrame)
  apply polyCongr (IsPolyTime.combine Bool.or (polyNotB hbit) (IsPolyTime.combine Bool.or h₁ h₂))
  intro s
  have hb' : (frameAt (encodeNat (j s).length) (bitEncode (b s))).headD false =
      (b s).getD (j s).length false := by
    rw [frameAt_encode]
    by_cases h : (j s).length < (b s).length
    · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h,
        List.getElem_map]
      rfl
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)]
  have ha' : (firstFrame (a s), afterFrame (a s)) =
      (encodeNat (((pairs (n s).length).getD (j s).length (0, 0)).1),
       encodeNat (((pairs (n s).length).getD (j s).length (0, 0)).2)) := by
    simp only [a, frameAt_encode]
    by_cases h : (j s).length < (pairs (n s).length).length
    · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h,
        List.getElem_map]
      change (firstFrame (delimit _ ++ _), afterFrame (delimit _ ++ _)) = _
      simp
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_none (Nat.le_of_not_gt h)]
      rfl
  change (!_ || _) = hits _ _ _ _
  rw [hb', hits]
  have hfst : firstFrame (a s) = encodeNat (((pairs (n s).length).getD
      (j s).length (0, 0)).1) := congrArg Prod.fst ha'
  have hsnd : afterFrame (a s) = encodeNat (((pairs (n s).length).getD
      (j s).length (0, 0)).2) := congrArg Prod.snd ha'
  simp only [Function.comp_def, hfst, hsnd, decode_encodeNat]
  congr 1

private def unaryPrefix : Word → Word :=
  scan (fun active b : Bool => (active && b, if active && b then [false] else []))
    (fun _ => []) true

private def suffix : Word → Word :=
  scan (fun active b : Bool => (active && b, if active then [] else [b]))
    (fun _ => []) true

private theorem unary_fields (n : ℕ) (s : Word) :
    unaryPrefix (List.replicate n true ++ false :: s) = List.replicate n false ∧
    suffix (List.replicate n true ++ false :: s) = s := by
  have h (s : Word) :
      scan (fun active b : Bool => (active && b, if active && b then [false] else []))
          (fun _ => []) false s = [] ∧
        scan (fun active b : Bool => (active && b, if active then [] else [b]))
          (fun _ => []) false s = s := by
    induction s with
    | nil => exact ⟨rfl, rfl⟩
    | cons b s ih =>
      exact ⟨ih.1, congrArg (b :: ·) ih.2⟩
  induction n with
  | zero => exact h s
  | succ n ih =>
    exact ⟨congrArg (false :: ·) ih.1, ih.2⟩

private def marks (b : Bool) : Word → Word :=
  scan (fun (_ : Unit) a => ((), if a = b then [true] else [])) (fun _ => []) ()

private theorem marks_head (b : Bool) (s : Word) :
    (marks b s).headD false = s.any (· == b) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases h : a = b
    · subst a
      change ((if b = b then [true] else []) ++ marks b s).headD false = _
      simp
    · change ((if a = b then [true] else []) ++ marks b s).headD false =
        (a == b || s.any (· == b))
      rw [ite_eq_right h, List.nil_append, ih]
      simp [h]

private theorem polyAnyBit (b : Bool) : IsPolyTime fun s : Word => s.any (· == b) := by
  simpa only [marks_head] using polyHead (f := marks b) (polyScan _ _ _)

private theorem unary_present (s : Word) :
    s.any (! ·) = true ↔ ∃ n r, s = List.replicate n true ++ false :: r := by
  induction s with
  | nil => simp
  | cons b s ih =>
    cases b
    · exact ⟨fun _ => ⟨0, s, rfl⟩, fun _ => rfl⟩
    · simp only [List.any_cons, Bool.not_true, Bool.false_or]
      rw [ih]
      constructor
      · rintro ⟨n, r, rfl⟩
        exact ⟨n + 1, r, rfl⟩
      · rintro ⟨n, r, h⟩
        cases n with
        | zero => simp at h
        | succ n => exact ⟨n, r, List.cons.inj h |>.2⟩

private theorem polyCensorList : IsPolyTime fun b : Word =>
    List.replicate (b.length + padding b.length - 1) false ++ [true, false] := by
  open Polynomial in
  apply polyAppend _ (polyConst _)
  convert polySize (X ^ 2 + C 4 * X + C 3) using 2 with b
  simp [padding, pow_two]
  omega

private theorem polyTruePad :
    IsPolyTime fun b : Word => List.replicate (padding b.length) true := by
  let on := scan (fun (_ : Unit) _ => ((), [true])) (fun _ => []) ()
  have h (s : Word) : on s = List.replicate s.length true := by
    induction s with
    | nil => rfl
    | cons b s ih =>
      change true :: on s = _
      rw [ih]
      rfl
  open Polynomial in
  apply polyCongr ((polySize (X ^ 2 + C 3 * X + C 4)).comp (g := on) (polyScan _ _ _))
  intro s
  simp [h, padding, pow_two]

private theorem polyRows : IsPolyTime fun s =>
    bitEncode ((List.range (firstFrame s).length).map (fun g =>
      ((List.range (afterFrame s).length).map (hits (firstFrame s).length (afterFrame s) g) ++
        List.replicate (padding (afterFrame s).length) true) ++ [false])) := by
  let row (g s : Word) :=
    ((List.range (afterFrame s).length).map (hits (firstFrame s).length (afterFrame s) g.length) ++
      List.replicate (padding (afterFrame s).length) true) ++ [false]
  let bit (j w : Word) := [hits (firstFrame (afterFrame w)).length (afterFrame (afterFrame w))
    (firstFrame w).length j.length]
  have hhit : IsPolyTime fun w => bit (firstFrame w) (afterFrame w) :=
    (polyHit ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
      ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
      (polyAfterFrame.comp polyFirstFrame) polyFirstFrame).comp isPolyTime_singleton
  have hcols : IsPolyTime fun w =>
      (List.range (afterFrame (afterFrame w)).length).map
        (hits (firstFrame (afterFrame w)).length (afterFrame (afterFrame w))
          (firstFrame w).length) := by
    apply polyCongr
      (polyTabulate (polyAfterFrame.comp polyAfterFrame) polyIdentity (f := bit) hhit)
    intro w
    simp only [bit, Function.comp_def, id_eq, List.length_replicate]
    generalize List.range (afterFrame (afterFrame w)).length = js
    induction js with
    | nil => rfl
    | cons j js ih => simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ih]
  have hr : IsPolyTime fun w => row (firstFrame w) (afterFrame w) :=
    polyAppend (polyAppend hcols ((polyAfterFrame.comp polyAfterFrame).comp polyTruePad))
      (polyConst [false])
  rw [show (fun s => bitEncode ((List.range (firstFrame s).length).map (fun g =>
    ((List.range (afterFrame s).length).map (hits (firstFrame s).length (afterFrame s) g) ++
      List.replicate (padding (afterFrame s).length) true) ++ [false]))) =
      (fun s => (List.range (firstFrame s).length).flatMap (fun g =>
        delimit (bitEncode (row (List.replicate g false) s)))) from by
          funext s
          simp [encodeList_flatMap, List.flatMap_map, row, Function.comp_def]]
  exact polyTabulate polyFirstFrame polyIdentity (f := fun g s => delimit (bitEncode (row g s)))
    ((hr.comp polyEncode).comp polyDelimit)

private theorem polyCoverInstance {a n b : Word → Word} (ha : IsPolyTime a)
    (hn : IsPolyTime n) (hb : IsPolyTime b) :
    IsPolyTime fun s => bitEncode (coverInstance (a s).length (n s).length (b s)) := by
  have hc := (hb.comp polyCensorList).comp (polyEncode (α := List Bool))
  have hr := (polyPack hn hb).comp polyRows
  have hq : IsPolyTime fun s => encodeNat (2 * ((b s).length + 2)) := by
    simpa using polyEncodeMul (polyConst (encodeNat 2))
      (polyEncodeAdd (polyLength hb) (polyConst (encodeNat 2)))
  let thresholdPrefix := delimit (bitEncode false) ++ delimit (encodeNat 1)
  have h := polyPack hc (polyPack hr (polyPack (polyLength ha)
    (polyAppend (polyConst thresholdPrefix) hq)))
  apply polyCongr h
  intro s
  simp only [Function.comp_def, firstFrame_delimit, afterFrame_delimit, thresholdPrefix]
  have hencode {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (x : α) (y : β) :
      bitEncode (x, y) = delimit (bitEncode x) ++ bitEncode y := rfl
  simp only [coverInstance, hencode, BinaryNatEncoding.bitEncode_nat, List.append_assoc]

private def zeroCover : KSetInstance :=
  ([false, true, false], [[true, true, false]], 0, false, 0, 1)

private theorem zeroCover_accepts : maxKSetLogRankDec (bitEncode zeroCover) = true := by
  rw [maxKSetLogRankDec_bitEncode]
  refine ⟨by simp [zeroCover, KSetInstance.WellFormed], ?_⟩
  refine ⟨∅, rfl, ?_⟩
  rw [score_empty]
  simp [zeroCover, KSetInstance.threshold]

private theorem empty_rejects : maxKSetLogRankDec [] = false := rfl

private def reduceCover (s : Word) : Word :=
  let a := unaryPrefix s
  let n := unaryPrefix (suffix s)
  let b := suffix (suffix s)
  if s.any (! ·) && (suffix s).any (! ·) &&
      frameCountEq (encodeNat b.length) (bitEncode (pairs n.length)) then
    if a.isEmpty then
      if b.any id then [] else bitEncode zeroCover
    else bitEncode (coverInstance a.length n.length b)
  else []

private theorem reduceCover_poly : IsPolyTime reduceCover := by
  have ha : IsPolyTime unaryPrefix := polyScan _ _ _
  have hs : IsPolyTime suffix := polyScan _ _ _
  have hn := hs.comp ha
  have hb := hs.comp hs
  have hzero : IsPolyTime (fun s : Word => s.any (! ·)) := by
    simpa using polyAnyBit false
  have hone : IsPolyTime (fun s : Word => s.any id) := by
    have he : (fun x : Bool => x == true) = id := funext fun x => by cases x <;> rfl
    simpa only [he] using polyAnyBit true
  have hvalid := (hzero.combine Bool.and (hs.comp hzero)).combine Bool.and
    (polyFrameCountEq (polyLength hb) (hn.comp polyPairs))
  exact polyIte hvalid (polyIte (ha.comp polyIsEmpty)
    (polyIte (hb.comp hone) (polyConst []) (polyConst (bitEncode zeroCover)))
    (polyCoverInstance ha hn hb)) (polyConst [])

private theorem vertexCover_zero {n : ℕ} {b : Word}
    (h : b.length = (pairs n).length) :
    (∃ S : Finset (Fin n), S.card = 0 ∧ (toGraph n b).IsVertexCover (S : Set (Fin n))) ↔
      b.any id = false := by
  classical
  simp only [Finset.card_eq_zero, exists_eq_left]
  constructor
  · intro hcov
    apply Bool.eq_false_iff.mpr
    intro hany
    obtain ⟨a, ha, ha'⟩ := List.any_eq_true.mp hany
    obtain ⟨j, hj, hbj⟩ := List.mem_iff_getElem.mp ha
    have hp : j < (pairs n).length := h ▸ hj
    generalize he : (pairs n)[j]'hp = uv
    obtain ⟨u, v⟩ := uv
    have hm : (u, v) ∈ pairs n := he ▸ List.getElem_mem hp
    obtain ⟨hu, hv⟩ := mem_pairs.mp hm
    let U : Fin n := ⟨u, hu.trans hv⟩
    let V : Fin n := ⟨v, hv⟩
    have hadj : (toGraph n b).Adj U V := by
      refine ⟨fun h => hu.ne (congrArg Fin.val h), ?_⟩
      rw [adjBits_eq_getElem h hu hv]
      have hi := (pairs_nodup n).idxOf_getElem j hp
      rw [he] at hi
      simpa [hi, hbj] using ha'
    simpa using hcov hadj
  · intro hb u v hadj
    have impossible {u v : Fin n} (h' : u.val < v.val) (ha : (toGraph n b).Adj u v) : False := by
      have ht := ha.2
      rw [adjBits_eq_getElem h h' v.isLt] at ht
      exact (Bool.eq_false_iff.mp hb) (List.any_eq_true.mpr
        ⟨_, List.getElem_mem _, ht⟩)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hadj.1) with h' | h'
    · exact (impossible h' hadj).elim
    · exact (impossible h' hadj.symm).elim

private theorem reduceCover_correct (x : Word) :
    vertexCoverDec x = maxKSetLogRankDec (reduceCover x) := by
  classical
  cases h : decodeKG x with
  | none =>
    rw [show vertexCoverDec x = false from kgDec_of_decodeKG_eq_none h]
    have hinvalid : (x.any (! ·) && (suffix x).any (! ·)) = false := by
      apply Bool.eq_false_iff.mpr
      intro hab
      have ⟨h₁, h₂⟩ : x.any (! ·) = true ∧ (suffix x).any (! ·) = true := by
        simpa only [Bool.and_eq_true] using hab
      obtain ⟨k, r, rfl⟩ := (unary_present x).mp h₁
      rw [(unary_fields k r).2] at h₂
      obtain ⟨n, b, rfl⟩ := (unary_present r).mp h₂
      change decodeKG (encodeKG k n b) = none at h
      simp at h
    simp [reduceCover, hinvalid, empty_rejects]
  | some t =>
    obtain ⟨k, n, b⟩ := t
    obtain rfl := decodeKG_eq_some_iff.mp h
    rw [Bool.eq_iff_iff]
    change kgDec _ (encodeKG k n b) = true ↔ _
    rw [kgDec_encodeKG_eq_true]
    have h₁ : (encodeKG k n b).any (! ·) = true := (unary_present _).2 ⟨k, _, rfl⟩
    have h₂ : (List.replicate n true ++ false :: b).any (! ·) = true :=
      (unary_present _).2 ⟨n, _, rfl⟩
    have hc : frameCountEq (encodeNat b.length) (bitEncode (pairs n)) =
        decide ((pairs n).length = b.length) := by
      rw [frameCountEq_decode (bitDecode_bitEncode (pairs n))]
      simp [decode_encodeNat]
    unfold reduceCover
    rw [h₁, show suffix (encodeKG k n b) = _ from (unary_fields k _).2, h₂,
      (unary_fields n b).1, (unary_fields n b).2,
      show unaryPrefix (encodeKG k n b) = _ from (unary_fields k _).1]
    simp only [Bool.true_and, List.length_replicate, hc]
    by_cases hlen : b.length = (pairs n).length
    · simp only [hlen, decide_true, ite_true, true_and]
      cases k with
      | zero =>
        simp only [List.replicate_zero, List.isEmpty_nil, ite_true]
        rw [vertexCover_zero hlen]
        cases b.any id <;> simp [zeroCover_accepts, empty_rejects]
      | succ k =>
        simp only [List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true, ite_false]
        rw [maxKSetLogRankDec_bitEncode, coverInstance_feasible (Nat.succ_pos _) hlen]
        simp [coverInstance_wellFormed]
    · simp [hlen, Ne.symm hlen, empty_rejects]

end Helpers

/-- **The max $k$-set log-rank problem is NP-hard** (Altieri, Hansen and Vandin, Theorem 1).
Given $m$ patients sorted by survival time with censoring indicators $c_j \in \{0, 1\}$, an
$n \times m$ binary mutation matrix $M$ over genes $G$, a size $k$ and a rational threshold $B$,
the problem asks whether some set $S \subseteq G$ of $k$ genes has score

$$w(S) = \frac{V(x^S, c)}{\sqrt{m_1 (m - m_1)}} \ge B,$$

where $x^S_j = 1$ when some gene of $S$ is mutated in patient $j$, $m_1 = \sum_j x^S_j$, $V$ is the
log-rank statistic of Eq. (1), and $w(S) = 0$ when $m_1 = 0$ or $m_1 = m$. This decision problem,
over the canonical bitstring encoding of instances (`maxKSetLogRankDec`), is NP-hard
(`Cslib.Complexity.NPHard`): every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: F. Altieri, T. V. Hansen and F. Vandin, *NoMAS: a computational approach to find mutated
subnetworks associated with survival in genome-wide cancer studies*, Frontiers in Genetics 10
(2019) 265 (PMC6468148), Section 2.1, Theorem 1. -/
public theorem maxKSetLogRank_npHard :
    Cslib.Complexity.NPHard maxKSetLogRankDec
    := by
  exact Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.Karp.vertexCoverDec_npHard
    ⟨reduceCover, reduceCover_poly, reduceCover_correct⟩

end WantedExt.Biology.CancerGenomics.ConnectedKSetLogRankWanted
