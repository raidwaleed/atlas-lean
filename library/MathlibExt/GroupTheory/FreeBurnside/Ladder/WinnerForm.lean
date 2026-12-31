/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Ladder.WinnerState
import Mathlib.Tactic

/-!
# The winner form of a word

All ladders with the local cut rule of a word agree, so the winner form of a word, the word of its
ladder with every site in its winner state, does not depend on the ladder (compare Section 5 of
Atkarskaya, Rips and Tent, arXiv:2303.15997v5).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal.Data

variable {D : Data} {n r K₀ : ℕ}

/- Words with a common long power at the start that are equal modulo the relators of ranks at most
`i` are equal, if both are suffixes of canonical words of rank `i`. -/
theorem suffix_unique {i : ℕ} (hb : D.Base) (hih : ∀ j, 1 ≤ j → j ≤ i → D.IH n j)
    (h : D.IH n i) {c : Word} (hcp : Primitive c) (hcnot : ∀ j, 1 ≤ j → j ≤ i → c ∉ D.Root j)
    {L L' W W' U U' : Word} (hW : L ++ W ∈ D.Can i) (hW' : L' ++ W' ∈ D.Can i)
    (h1 : W = wpow c τ ++ U) (h1' : W' = wpow c τ ++ U') (heq : D.Equiv n i W W') : W = W' := by
  have hcnot' : ∀ j, 1 ≤ j → j ≤ i → FreeGroup.invRev c ∉ D.Root j := fun j hj1 hj2 hj =>
    hcnot j hj1 hj2 (by
      have := (hih j hj1 hj2).root_inv _ hj
      rwa [FreeGroup.invRev_invRev] at this)
  have e1 : FreeGroup.invRev W ++ FreeGroup.invRev L ∈ D.Can i := by
    have := invRev_mem_Can hb hih h hW
    rwa [FreeGroup.invRev_append] at this
  have e2 : FreeGroup.invRev W' ++ FreeGroup.invRev L' ∈ D.Can i := by
    have := invRev_mem_Can hb hih h hW'
    rwa [FreeGroup.invRev_append] at this
  have e3 := prefix_unique h (primitive_invRev hcp) hcnot' e1 e2
    (V := FreeGroup.invRev U) (V' := FreeGroup.invRev U')
    (by rw [h1, FreeGroup.invRev_append, invRev_wpow])
    (by rw [h1', FreeGroup.invRev_append, invRev_wpow]) (equiv_invRev heq)
  have := congrArg FreeGroup.invRev e3
  rwa [FreeGroup.invRev_invRev, FreeGroup.invRev_invRev] at this

namespace Ladder

variable {Λ Λ' : Ladder} {A : Word}

private theorem pre_congr {s : ℕ → Bool} {k : ℕ}
    (hW : ∀ j, j ≤ k → ∀ s s', Λ.W j s s' = Λ'.W j s s') : ∀ j, j ≤ k → Λ.pre s j = Λ'.pre s j
  | 0, _ => by simp only [pre, hW 0 (Nat.zero_le _)]
  | j + 1, hj => by
    simp only [pre, pre_congr hW j (by omega), hW (j + 1) hj]

/- **Two ladders with the local cut rule of one word agree**: the same number of sites, the same
roots, the same `K` and the same blocks. -/
private theorem IsCut.eq_of_isCut (C : Λ.IsCut D n r K₀ A) (C' : Λ'.IsCut D n r K₀ A)
    (H : D.RootData n r) (hr : 2 ≤ r) (hn : 584 ≤ n) :
    Λ.t = Λ'.t ∧ (∀ j, 1 ≤ j → j ≤ Λ.t → Λ.b j = Λ'.b j) ∧
      (∀ j, 1 ≤ j → j ≤ Λ.t → Λ.K j = Λ'.K j) ∧ ∀ j, j ≤ Λ.t → ∀ s s', Λ.W j s s' = Λ'.W j s s'
    := by
  have hR := H.roots r (by omega) le_rfl
  have h := H.ih (r - 1) (by omega) le_rfl
  have V := C.good.toValid
  have V' := C'.good.toValid
  have hAA : A <+: A := List.prefix_refl A
  have hsite := C.same_site C' H hr hn hAA hAA
  have hsite' := C'.same_site C H hr hn hAA hAA
  -- the numbers of sites
  have ht : Λ.t = Λ'.t := by
    rcases Nat.eq_zero_or_pos Λ.t with h0 | h0
    · rcases Nat.eq_zero_or_pos Λ'.t with h0' | h0'
      · omega
      · exact absurd (hsite' Λ'.t h0' le_rfl (C'.upTo_prefix hR h0' le_rfl)).1 (by omega)
    · have h1 := (hsite Λ.t h0 le_rfl (C.upTo_prefix hR h0 le_rfl)).1
      have h2 := (hsite' Λ'.t (by omega) le_rfl (C'.upTo_prefix hR (by omega) le_rfl)).1
      omega
  have hb : ∀ j, 1 ≤ j → j ≤ Λ.t → Λ.b j = Λ'.b j := fun j h1 h2 =>
    (hsite j h1 h2 (C.upTo_prefix hR h1 h2)).2.1.symm
  have hK : ∀ j, 1 ≤ j → j ≤ Λ.t → Λ.K j = Λ'.K j := fun j h1 h2 => by
    rw [C.K_eq j h1 h2, C'.K_eq j h1 (by omega)]
  refine ⟨ht, hb, hK, fun j hj s s' => ?_⟩
  rcases Nat.lt_or_ge j Λ.t with hjt | hjt
  · exact C.same_block C' H hr hn hAA hAA hjt (C.upTo_prefix hR (by omega) hjt) s s'
  obtain rfl : j = Λ.t := by omega
  -- the last block
  have hlast : ∀ {Λ : Ladder}, Λ.Valid D n r → ∀ s s', Λ.W Λ.t s s' = Λ.W Λ.t s false :=
    fun V s s' => by
      cases s'
      · rfl
      · exact V.last s
  have hl' := hlast V' s s'
  rw [← ht] at hl'
  rw [hlast V, hl']
  rcases Nat.eq_zero_or_pos Λ.t with h0 | h0
  · -- no site: the only block is the word
    have hfirst : ∀ {Λ : Ladder}, Λ.Valid D n r → ∀ s s', Λ.W 0 s s' = Λ.W 0 false s' :=
      fun V s s' => by
        cases s
        · rfl
        · exact V.first s'
    have e1 : Λ.W 0 false false = A := by
      have := C.word
      change Λ.pre present Λ.t = A at this
      rw [h0] at this; simpa [pre] using this
    have e2 : Λ'.W 0 false false = A := by
      have := C'.word
      change Λ'.pre present Λ'.t = A at this
      rw [← ht, h0] at this; simpa [pre] using this
    rw [h0, hfirst V, hfirst V', e1, e2]
  -- the present block after the last cut
  have hpre := (hsite Λ.t h0 le_rfl (C.upTo_prefix hR h0 le_rfl)).2.2
  have hsplit : ∀ {Λ : Ladder}, 1 ≤ Λ.t → Λ.word present =
      Λ.pre present (Λ.t - 1) ++ Λ.W Λ.t false false := fun {Λ} h0 => by
    change Λ.pre present Λ.t = _
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h0
    rw [hk, Nat.add_sub_cancel, pre]
  have e0 : Λ.W Λ.t false false = Λ'.W Λ.t false false := by
    have e1 := hsplit h0
    have e2 := hsplit (Λ := Λ') (by omega)
    rw [C.word] at e1
    rw [C'.word, ← ht, hpre] at e2
    exact List.append_cancel_left (e1.symm.trans e2)
  cases s
  · exact e0
  · -- the turned block after the last cut
    have hbR := V.root Λ.t h0 le_rfl
    have hbi := hR.inv _ hbR
    obtain ⟨L₁, R₁, h₁, -, hR₁⟩ := V.factor Λ.t le_rfl true false
    obtain ⟨L₂, R₂, h₂, -, hR₂⟩ := V'.factor Λ'.t le_rfl true false
    rw [hR₁ rfl, List.append_nil] at h₁
    rw [hR₂ rfl, List.append_nil, ← ht] at h₂
    obtain ⟨Y₁, hY₁⟩ := V.start Λ.t h0 le_rfl true false
    obtain ⟨Y₂, hY₂⟩ := V'.start Λ'.t (by omega) le_rfl true false
    rw [← ht, ← hb Λ.t h0 le_rfl] at hY₂
    have he₁ := V.flip_start Λ.t h0 le_rfl false
    have he₂ := V'.flip_start Λ'.t (by omega) le_rfl false
    rw [← ht, ← hb Λ.t h0 le_rfl, ← hK Λ.t h0 le_rfl, ← e0] at he₂
    refine suffix_unique H.base H.ih h (hR.primitive _ hbi)
      (fun k _ hk hk' => Set.disjoint_left.mp (hR.disjoint k (by omega)) hk' hbi) h₁ h₂ hY₁ hY₂
      (equiv_trans he₁ (equiv_symm he₂))

/- Two ladders with the same blocks have the same sites, the same neighbours and the same words.
-/
private theorem winState_eq_of_eq {lam₁ lam₂ : ℚ} (tie : TieRule) (ht : Λ.t = Λ'.t)
    (hb : ∀ j, 1 ≤ j → j ≤ Λ.t → Λ.b j = Λ'.b j) (hK : ∀ j, 1 ≤ j → j ≤ Λ.t → Λ.K j = Λ'.K j)
    (hW : ∀ j, j ≤ Λ.t → ∀ s s', Λ.W j s s' = Λ'.W j s s') {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j ≤ Λ.t) : winState lam₁ lam₂ tie Λ j = winState lam₁ lam₂ tie Λ' j := by
  have hsite : ∀ i, 1 ≤ i → i ≤ Λ.t → Λ.site i = Λ'.site i := fun i h1 h2 =>
    site_congr (hb i h1 h2) (hW (i - 1) (by omega)) (hW i h2)
  have hl : Λ.lefts j = Λ'.lefts j := by
    unfold lefts
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range'] at hi
    rw [hsite i (by omega) (by omega)]
  have hr' : Λ.rights j = Λ'.rights j := by
    unfold rights
    rw [ht]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range'] at hi
    rw [hsite i (by omega) (by omega)]
  unfold winState
  rw [hb j hj1 hj, hK j hj1 hj, hsite j hj1 hj, hl, hr']

end Ladder

open Ladder

/- **The winner form of a word**: the word of its ladder with the local cut rule, with every site
in its winner state; the word itself if it has no such ladder. -/
noncomputable def winForm (D : Data) (n r K₀ : ℕ) (lam₁ lam₂ : ℚ) (tie : TieRule) (A : Word) :
    Word :=
  open Classical in
  if h : ∃ Λ : Ladder, Λ.IsCut D n r K₀ A then
    h.choose.word (winState lam₁ lam₂ tie h.choose)
  else A

/- **The winner form does not depend on the ladder.** -/
theorem winForm_eq (H : D.RootData n r) (hr : 2 ≤ r) (hn : 584 ≤ n) {lam₁ lam₂ : ℚ}
    (tie : TieRule) {A : Word} {Λ : Ladder} (C : Λ.IsCut D n r K₀ A) :
    D.winForm n r K₀ lam₁ lam₂ tie A = Λ.word (winState lam₁ lam₂ tie Λ) := by
  have hex : ∃ Λ : Ladder, Λ.IsCut D n r K₀ A := ⟨Λ, C⟩
  unfold winForm
  rw [dite_eq_left hex]
  set Λ' := hex.choose with hΛ'
  have C' : Λ'.IsCut D n r K₀ A := hex.choose_spec
  obtain ⟨ht, hb, hK, hW⟩ := C'.eq_of_isCut C H hr hn
  have V' := C'.good.toValid
  obtain ⟨ht', hb', hK', hW'⟩ := C'.eq_of_isCut C H hr hn
  have e1 : Λ'.word (winState lam₁ lam₂ tie Λ') = Λ'.word (winState lam₁ lam₂ tie Λ) :=
    V'.word_congr fun j h1 h2 => winState_eq_of_eq tie ht' hb' hK' hW' h1 h2
  rw [e1]
  change Λ'.pre _ Λ'.t = Λ.pre _ Λ.t
  rw [ht', pre_congr (Λ := Λ') (Λ' := Λ) (k := Λ.t) (fun j hj s s' => by
    rw [← ht'] at hj; exact hW' j hj s s') Λ.t le_rfl]

end MathlibExt.GroupTheory.FreeBurnside.Internal.Data
