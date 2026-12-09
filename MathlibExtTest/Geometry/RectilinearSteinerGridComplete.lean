/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.RectilinearSteinerGridComplete

namespace MathlibExtTest.Geometry.RectilinearSteinerGridComplete

open Finset RectilinearSteiner SimpleGraph

private def p0 : Fin 2 → ℝ := ![0, 0]
private def p1 : Fin 2 → ℝ := ![2, 1]
private def p2 : Fin 2 → ℝ := ![1, 2]
private def pS : Fin 2 → ℝ := ![1, 1]

private lemma p0_ne_p1 : p0 ≠ p1 := fun h => by
  have := congr_fun h 0; simp [p0, p1] at this

private lemma p0_ne_p2 : p0 ≠ p2 := fun h => by
  have := congr_fun h 0; simp [p0, p2] at this

private lemma p1_ne_p2 : p1 ≠ p2 := fun h => by
  have := congr_fun h 0; simp [p1, p2] at this

private lemma pS_ne_p0 : pS ≠ p0 := fun h => by
  have := congr_fun h 0; simp [pS, p0] at this

private lemma pS_ne_p1 : pS ≠ p1 := fun h => by
  have := congr_fun h 0; simp [pS, p1] at this

private lemma pS_ne_p2 : pS ≠ p2 := fun h => by
  have := congr_fun h 1; simp [pS, p2] at this

private noncomputable def triS : Finset (Fin 2 → ℝ) := {p0, p1, p2}

private lemma triS_nonempty : triS.Nonempty := ⟨p0, by simp [triS]⟩

/-- The star tree on `{p0, p1, p2, pS}` centered at the Hanan-grid point `pS = (1, 1)`
has rectilinear length `2 + 1 + 1 = 4`. -/
private lemma four_mem_steinerCosts : (4 : ℝ) ∈ steinerCosts triS := by
  classical
  let V : Finset (Fin 2 → ℝ) := insert pS triS
  have hSV : triS ⊆ V := subset_insert pS triS
  let c : V := ⟨pS, mem_insert_self pS triS⟩
  let v0 : V := ⟨p0, hSV (by simp [triS])⟩
  let v1 : V := ⟨p1, hSV (by simp [triS])⟩
  let v2 : V := ⟨p2, hSV (by simp [triS])⟩
  obtain ⟨G, hG_adj⟩ : ∃ G : SimpleGraph V,
      ∀ u v : V, G.Adj u v ↔ (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c) :=
    ⟨{ Adj := fun u v => (u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c)
       symm := ⟨fun _ _ h => h.symm⟩
       loopless := ⟨fun _ h => by rcases h with ⟨h1, hne⟩ | ⟨h1, hne⟩ <;> exact hne h1⟩ },
      fun _ _ => Iff.rfl⟩
  have hG_conn : G.Connected := by
    have : Nonempty V := ⟨c⟩
    refine Connected.mk fun u v => ?_
    have huc : G.Reachable u c := by
      by_cases h : u = c
      · rw [h]
      · exact Adj.reachable ((hG_adj u c).mpr (Or.inr ⟨rfl, h⟩))
    have hcv : G.Reachable c v := by
      by_cases h : v = c
      · rw [h]
      · exact Adj.reachable ((hG_adj c v).mpr (Or.inl ⟨rfl, h⟩))
    exact huc.trans hcv
  have hedges : G.edgeFinset = {s(c, v0), s(c, v1), s(c, v2)} := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, mem_insert, mem_singleton, Sym2.eq_iff]
      change G.Adj x y ↔ _
      rw [hG_adj]
      have hx : x = c ∨ x = v0 ∨ x = v1 ∨ x = v2 := by
        rcases x with ⟨px, hpx⟩
        simp only [V, triS, mem_insert, mem_singleton] at hpx
        rcases hpx with rfl | rfl | rfl | rfl <;> simp [c, v0, v1, v2]
      have hy : y = c ∨ y = v0 ∨ y = v1 ∨ y = v2 := by
        rcases y with ⟨py, hpy⟩
        simp only [V, triS, mem_insert, mem_singleton] at hpy
        rcases hpy with rfl | rfl | rfl | rfl <;> simp [c, v0, v1, v2]
      have hc0 : c ≠ v0 := fun h => pS_ne_p0 (congr_arg Subtype.val h)
      have hc1 : c ≠ v1 := fun h => pS_ne_p1 (congr_arg Subtype.val h)
      have hc2 : c ≠ v2 := fun h => pS_ne_p2 (congr_arg Subtype.val h)
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
        simp [hc0, hc1, hc2, hc0.symm, hc1.symm, hc2.symm]
  have he01 : s(c, v0) ≠ s(c, v1) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact p0_ne_p1 (congr_arg Subtype.val h)
    · exact pS_ne_p1 (congr_arg Subtype.val h)
  have he02 : s(c, v0) ≠ s(c, v2) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact p0_ne_p2 (congr_arg Subtype.val h)
    · exact pS_ne_p2 (congr_arg Subtype.val h)
  have he12 : s(c, v1) ≠ s(c, v2) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact p1_ne_p2 (congr_arg Subtype.val h)
    · exact pS_ne_p2 (congr_arg Subtype.val h)
  have hG_tree : G.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hG_conn, ?_⟩
    have hcardE : G.edgeFinset.card = 3 := by
      rw [hedges, Finset.card_insert_of_notMem (by simp [he01, he02]),
        Finset.card_insert_of_notMem (by simp [he12]), Finset.card_singleton]
    have hcardV : Fintype.card V = 4 := by
      rw [Fintype.card_coe]
      simp [V, triS, pS_ne_p0, pS_ne_p1, pS_ne_p2, p0_ne_p1, p0_ne_p2, p1_ne_p2]
    have hnat : Nat.card V = 4 := by rw [Nat.card_eq_fintype_card, hcardV]
    have hnatE : Nat.card G.edgeSet = 3 := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
      exact hcardE
    omega
  refine ⟨V, hSV, mem_spanningCosts.mpr ⟨G, hG_tree, ?_⟩⟩
  rw [SimpleGraph.edgeWeightSum, hedges]
  rw [Finset.sum_insert (by simp [he01, he02]), Finset.sum_insert (by simp [he12]),
    Finset.sum_singleton]
  simp only [rectilinearWeight_mk, Fin.sum_univ_two, c, v0, v1, v2, pS, p0, p1, p2,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Positive nonzero test: for `S = {(0,0), (2,1), (1,2)}` in `ℝ²`, Hanan's theorem
(`hananGrid_minimum`) guarantees that `exhaustiveLength S hS` attains the global minimum
of `steinerCosts S`, with `exhaustiveLength S hS ≤ 4`. -/
theorem test_hananGrid_minimum_positive :
    IsLeast (steinerCosts triS) (exhaustiveLength triS triS_nonempty) ∧
    exhaustiveLength triS triS_nonempty ≤ 4 := by
  have hmin := hananGrid_minimum triS triS_nonempty
  exact ⟨hmin, hmin.2 four_mem_steinerCosts⟩

/-- Genuine negative boundary test: without Hanan-grid Steiner points (using only spanning
trees on `triS = {(0,0), (2,1), (1,2)}`), the MST length `mstLength triS` is at least `5`,
strictly larger than the Steiner cost `4`, so `¬ IsLeast (steinerCosts triS) (mstLength triS)`. -/
theorem test_hananGrid_negative_without_steiner :
    ¬ IsLeast (steinerCosts triS) (mstLength triS triS_nonempty) := by
  classical
  intro hleast
  have hle4 : mstLength triS triS_nonempty ≤ 4 := hleast.2 four_mem_steinerCosts
  obtain ⟨G, hG, hcost⟩ := mem_spanningCosts.mp
    (min'_mem _ (spanningCosts_nonempty triS_nonempty))
  have hcardS : triS.card = 3 := by
    simp [triS, p0_ne_p1, p0_ne_p2, p1_ne_p2]
  have hcardE : G.edgeFinset.card = 2 := by
    have h := hG.card_edgeFinset
    have hv : Fintype.card triS = 3 := by simpa using hcardS
    omega
  let u0 : triS := ⟨p0, by simp [triS]⟩
  let u1 : triS := ⟨p1, by simp [triS]⟩
  let u2 : triS := ⟨p2, by simp [triS]⟩
  have hge2 : ∀ e ∈ G.edgeFinset, (2 : ℝ) ≤ rectilinearWeight triS e := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hne : x ≠ y := (SimpleGraph.mem_edgeFinset.mp he).ne
      have hx : x = u0 ∨ x = u1 ∨ x = u2 := by
        rcases x with ⟨px, hpx⟩
        simp only [triS, mem_insert, mem_singleton] at hpx
        rcases hpx with rfl | rfl | rfl <;> simp [u0, u1, u2]
      have hy : y = u0 ∨ y = u1 ∨ y = u2 := by
        rcases y with ⟨py, hpy⟩
        simp only [triS, mem_insert, mem_singleton] at hpy
        rcases hpy with rfl | rfl | rfl <;> simp [u0, u1, u2]
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first
        | exact (hne rfl).elim
        | (simp only [rectilinearWeight_mk, Fin.sum_univ_two, u0, u1, u2, p0, p1, p2,
            Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num)
  have he0_ex : ∃ e0 ∈ G.edgeFinset, rectilinearWeight triS e0 = 3 := by
    have hne01 : u0 ≠ u1 := fun h => p0_ne_p1 (congr_arg Subtype.val h)
    obtain ⟨p⟩ := hG.1 u0 u1
    generalize u1 = v at p hne01
    cases p with
    | nil => exact absurd rfl hne01
    | @cons _ w _ hw _ =>
      refine ⟨s(u0, w), SimpleGraph.mem_edgeFinset.mpr hw, ?_⟩
      have hne : u0 ≠ w := hw.ne
      have hwc : w = u0 ∨ w = u1 ∨ w = u2 := by
        rcases w with ⟨pw, hpw⟩
        simp only [triS, mem_insert, mem_singleton] at hpw
        rcases hpw with rfl | rfl | rfl <;> simp [u0, u1, u2]
      rcases hwc with rfl | rfl | rfl
      · exact (hne rfl).elim
      · simp only [rectilinearWeight_mk, Fin.sum_univ_two, u0, u1, p0, p1,
          Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
      · simp only [rectilinearWeight_mk, Fin.sum_univ_two, u0, u2, p0, p2,
          Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  obtain ⟨e0, he0, hw0⟩ := he0_ex
  have hrem_card : (G.edgeFinset.erase e0).card = 1 := by
    rw [Finset.card_erase_of_mem he0, hcardE]
  obtain ⟨e1, he1_eq⟩ := Finset.card_eq_one.mp hrem_card
  have he1_mem : e1 ∈ G.edgeFinset :=
    Finset.mem_of_mem_erase (by rw [he1_eq]; exact mem_singleton_self e1)
  have hsum_ge5 : (5 : ℝ) ≤ G.edgeWeightSum (rectilinearWeight triS) := by
    rw [SimpleGraph.edgeWeightSum, ← Finset.add_sum_erase _ _ he0, he1_eq, Finset.sum_singleton,
      hw0]
    linarith [hge2 e1 he1_mem]
  have hmst_eq : G.edgeWeightSum (rectilinearWeight triS) = mstLength triS triS_nonempty := hcost
  linarith

end MathlibExtTest.Geometry.RectilinearSteinerGridComplete
