/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Combinatorics.Digraph.ReadabilityBoundsComplete

namespace MathlibExt.Combinatorics.Digraph.OverlapReadability.ReadabilityBoundsCompleteTest

open Filter Topology

/-! ### Nonzero positive test for `bipReadability_le_p4Number_of_isTree` -/

/-- A single edge `K_{1, 1}` on `Unit ⊕ Unit` is a tree with `bipReadability = 1 ≤ p4Number`. -/
private def singleEdge : Unit → Unit → Prop := fun _ _ => True

private theorem singleEdge_isTree : (bipGraph singleEdge).IsTree := by
  constructor
  · constructor
    intro x y
    rcases x with ⟨⟩ | ⟨⟩ <;> rcases y with ⟨⟩ | ⟨⟩
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by simp [bipGraph, bipAdj, singleEdge])
    · exact SimpleGraph.Adj.reachable (by simp [bipGraph, bipAdj, singleEdge])
    · exact SimpleGraph.Reachable.refl _
  · intro v p hp
    have hlen : 3 ≤ p.length := hp.three_le_length
    have hnd : p.support.tail.Nodup := hp.support_nodup
    have hcard : p.support.tail.length ≤ Fintype.card (Unit ⊕ Unit) :=
      hnd.length_le_card
    have hsup : p.support.tail.length = p.length := by
      simp [SimpleGraph.Walk.length_support]
    have h2 : Fintype.card (Unit ⊕ Unit) = 2 := by decide
    omega

example : bipReadability singleEdge ≤ p4Number singleEdge :=
  bipReadability_le_p4Number_of_isTree singleEdge singleEdge_isTree

example : 0 < bipReadability singleEdge ∧ bipReadability singleEdge ≤ p4Number singleEdge := by
  refine ⟨?_, bipReadability_le_p4Number_of_isTree singleEdge singleEdge_isTree⟩
  obtain ⟨β, ℓs, ℓp, h⟩ := bipReadability_spec singleEdge
  have hov : 0 < ov (ℓs ()) (ℓp ()) := (h.2.2 () ()).mp trivial
  have hle : ov (ℓs ()) (ℓp ()) ≤ (ℓs ()).length := ov_le_length_left
  rw [h.1 ()] at hle
  omega

/-! ### Positive tests for `tendsto_card_bipReadability_lt_div_log` -/

example : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop,
      (Nat.card {G : Fin n → Fin n → Prop //
        (bipReadability G : ℝ) < c * n / Real.log n} : ℝ) / 2 ^ (n ^ 2) < 1 / 2 := by
  obtain ⟨c, hc, ht⟩ := tendsto_card_bipReadability_lt_div_log
  exact ⟨c, hc, ht.eventually (gt_mem_nhds (by norm_num))⟩

/-! ### Positive tests for `tendsto_card_readability_lt_div_log` -/

example : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop,
      (Nat.card {G : Fin n → Fin n → Prop //
        (readability (⟨G⟩ : Digraph (Fin n)) : ℝ) < c * n / Real.log n} : ℝ) /
        2 ^ (n ^ 2) < 1 / 2 := by
  obtain ⟨c, hc, ht⟩ := tendsto_card_readability_lt_div_log
  exact ⟨c, hc, ht.eventually (gt_mem_nhds (by norm_num))⟩

/-! ### Negative boundary tests -/

/-- `K_{2, 2}` has a 4-cycle and therefore fails the `IsTree` hypothesis of
`bipReadability_le_p4Number_of_isTree`. -/
example : ¬ (bipGraph (fun (_ _ : Fin 2) => True)).IsTree := by
  intro hT
  have hadj : ∀ s p : Fin 2,
      (bipGraph (fun (_ _ : Fin 2) => True)).Adj (Sum.inl s) (Sum.inr p) := by
    intro s p; simp [bipGraph, bipAdj]
  let w : (bipGraph (fun (_ _ : Fin 2) => True)).Walk (Sum.inl 0) (Sum.inl 0) :=
    SimpleGraph.Walk.cons (hadj 0 0)
      (SimpleGraph.Walk.cons (hadj 1 0).symm
        (SimpleGraph.Walk.cons (hadj 1 1)
          (SimpleGraph.Walk.cons (hadj 0 1).symm SimpleGraph.Walk.nil)))
  have hcyc : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨by simp [w]⟩, by simp [w], by simp [w]⟩
  exact hT.isAcyclic w hcyc

/-- Replacing the sublinear threshold `c * n / log n` in `tendsto_card_bipReadability_lt_div_log`
with `2 ^ (n ^ 2)` makes the fraction identically `1` for all `n ≥ 1`, so it does not tend to
`0`. -/
example : ¬ Tendsto (fun n : ℕ =>
    (Nat.card {G : Fin n → Fin n → Prop //
      (bipReadability G : ℝ) < (2 : ℝ) ^ (n ^ 2)} : ℝ) / 2 ^ (n ^ 2)) atTop (𝓝 0) := by
  classical
  have hbound : ∀ (n : ℕ) (G : Fin n → Fin n → Prop), bipReadability G ≤ 2 ^ (n ^ 2) - 1 := by
    intro n G
    let w : Fin n → Fin n → ℕ := fun u v => n * u.val + v.val + 1
    have hwinj : ∀ u u' v v', w u v = w u' v' → u = u' ∧ v = v' := by
      intro u u' v v' h
      have h1 : n * u.val + v.val = n * u'.val + v'.val := by dsimp [w] at h; omega
      have hu : u.val = u'.val := by
        have hlt1 := u.isLt; have hlt2 := v.isLt; have hlt3 := v'.isLt
        nlinarith
      exact ⟨Fin.ext hu, Fin.ext (by nlinarith)⟩
    have hhub : hub G ≤ n ^ 2 := by
      refine Nat.sInf_le ⟨w, ?_, ?_, ?_⟩
      · intro u v _
        refine ⟨Nat.succ_pos _, ?_⟩
        have h1 : u.val + 1 ≤ n := u.isLt
        have h2 : v.val + 1 ≤ n := v.isLt
        dsimp [w]
        nlinarith
      · intro k _ _ u v hpath
        have hstep : ∀ x y, Relation.ReflTransGen (bipAdj (layer G w k)) x y →
            x = y ∨ ∃ s p, layer G w k s p ∧
              (x = Sum.inl s ∨ x = Sum.inr p) ∧ (y = Sum.inl s ∨ y = Sum.inr p) := by
          intro x y hxy
          induction hxy with
          | refl => exact Or.inl rfl
          | @tail b c _ hlast ih =>
            have hbc : ∃ s p, layer G w k s p ∧
                (b = Sum.inl s ∨ b = Sum.inr p) ∧ (c = Sum.inl s ∨ c = Sum.inr p) := by
              rcases b with s | p <;> rcases c with s' | p' <;> simp only [bipAdj] at hlast
              · exact ⟨s, p', hlast, Or.inl rfl, Or.inr rfl⟩
              · exact ⟨s', p, hlast, Or.inr rfl, Or.inl rfl⟩
            rcases hbc with ⟨s, p, hsp, hb, hc⟩
            rcases ih with rfl | ⟨s', p', hsp', hx', _⟩
            · exact Or.inr ⟨s, p, hsp, hb, hc⟩
            · have ⟨hs, hp⟩ := hwinj s s' p p' (hsp.2.trans hsp'.2.symm)
              subst hs; subst hp
              exact Or.inr ⟨s, p, hsp, hx', hc⟩
        rcases hstep _ _ hpath with h | ⟨s, p, hsp, hx, hy⟩
        · exact absurd h (by simp)
        · rcases hx with hx | hx <;> rcases hy with hy | hy
          · cases hx; cases hy
          · cases hx; cases hy; exact hsp
          · cases hx
          · cases hx
      · intro k _ _ j _ _
        refine ⟨fun u u' hne ⟨v, hv⟩ htw => ?_, fun v v' hne ⟨u, hu⟩ htw => ?_⟩
        · have hv' : layer G w k u' v := (htw v).mp hv
          exact absurd (hwinj u u' v v (hv.2.trans hv'.2.symm)).1 hne
        · have hu' : layer G w k u v' := (htw u).mp hu
          exact absurd (hwinj u u v v' (hu.2.trans hu'.2.symm)).2 hne
    exact (bipReadability_le_two_pow_hub_sub_one G).trans
      (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hhub) 1)
  have hall : ∀ n : ℕ, 1 ≤ n →
      (Nat.card {G : Fin n → Fin n → Prop //
        (bipReadability G : ℝ) < (2 : ℝ) ^ (n ^ 2)} : ℝ) / 2 ^ (n ^ 2) = 1 := by
    intro n _
    have hev : ∀ G : Fin n → Fin n → Prop, (bipReadability G : ℝ) < (2 : ℝ) ^ (n ^ 2) := by
      intro G
      have h1 : bipReadability G < 2 ^ (n ^ 2) :=
        lt_of_le_of_lt (hbound n G) (Nat.sub_lt (Nat.two_pow_pos (n ^ 2)) Nat.one_pos)
      exact_mod_cast h1
    have hcard : Nat.card {G : Fin n → Fin n → Prop //
        (bipReadability G : ℝ) < (2 : ℝ) ^ (n ^ 2)} = 2 ^ (n ^ 2) := by
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv hev)]
      simp [Nat.card_eq_fintype_card, ← pow_mul, sq]
    rw [hcard]
    push_cast
    exact div_self (by positivity)
  intro ht
  have h1 : Tendsto (fun n : ℕ =>
      (Nat.card {G : Fin n → Fin n → Prop //
        (bipReadability G : ℝ) < (2 : ℝ) ^ (n ^ 2)} : ℝ) / 2 ^ (n ^ 2)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop 1] with n hn; exact (hall n hn).symm)
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique ht h1
  norm_num at h01

end MathlibExt.Combinatorics.Digraph.OverlapReadability.ReadabilityBoundsCompleteTest
