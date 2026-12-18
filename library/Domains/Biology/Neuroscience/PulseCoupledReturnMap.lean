/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.PulseCoupledOscillators
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Function
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Return map injectivity and invariance for pulse-coupled oscillators

Proves that the `K`-step return map `returnMap f g s K = (fire f g s)^[K]` of the Mirollo–Strogatz
pulse-coupled oscillator model maps the non-absorbing region `noAbsorptionSet f g s part c₀` into
the firing section `firingSection part c₀` and is injective on it.
-/

@[expose] public section

namespace WantedExt.Biology.Neuroscience.PulseCoupledReturnMapWanted

open WantedExt.Biology.Neuroscience.PulseCoupledSynchronyWanted

def firingSection {N K : ℕ} (part : Fin N → Fin K) (c₀ : Fin K) : Set (Fin N → ℝ) :=
  {φ | (∀ i, part i = c₀ → φ i = 0) ∧
    (∀ i, part i ≠ c₀ → φ i ∈ Set.Ioo 0 1) ∧
    (∀ i j, φ i = φ j ↔ part i = part j)}

noncomputable def returnMap {N : ℕ} (f g : ℝ → ℝ) (s : ℕ → ℝ) (K : ℕ) :
    (Fin N → ℝ) → (Fin N → ℝ) :=
  (fire (N := N) f g s)^[K]

def noAbsorptionSet {N K : ℕ} (f g : ℝ → ℝ) (s : ℕ → ℝ)
    (part : Fin N → Fin K) (c₀ : Fin K) : Set (Fin N → ℝ) :=
  {φ ∈ firingSection part c₀ |
    ∀ t : ℕ, 1 ≤ t → t ≤ K →
      Set.ncard (Set.range ((fire (N := N) f g s)^[t] φ)) = K}

section Helpers

private lemma stateFunction_strictMonoOn {f g : ℝ → ℝ} (hfg : StateFunction f g) :
    StrictMonoOn f (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hfg.contDiffOn.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  have hmem : Set.Icc (0 : ℝ) 1 ∈ nhds x := Icc_mem_nhds hx.1 hx.2
  rw [← derivWithin_of_mem_nhds hmem]
  exact hfg.deriv_pos x (Set.Ioo_subset_Icc_self hx)

private lemma stateFunction_mapsTo_Ioo {f g : ℝ → ℝ} (hfg : StateFunction f g)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : f x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hstrict := stateFunction_strictMonoOn hfg
  refine ⟨?_, ?_⟩
  · rw [← hfg.map_zero]
    exact hstrict ⟨le_rfl, zero_le_one⟩ (Set.Ioo_subset_Icc_self hx) hx.1
  · rw [← hfg.map_one]
    exact hstrict (Set.Ioo_subset_Icc_self hx) ⟨zero_le_one, le_rfl⟩ hx.2

private lemma stateFunction_g_strictMonoOn {f g : ℝ → ℝ} (hfg : StateFunction f g) :
    StrictMonoOn g (Set.Icc 0 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hle
  push Not at hle
  have hf_le := (stateFunction_strictMonoOn hfg).monotoneOn (hfg.inv_mem y₂ hy₂)
    (hfg.inv_mem y₁ hy₁) hle
  rw [hfg.f_g y₂ hy₂, hfg.f_g y₁ hy₁] at hf_le
  linarith

private lemma stateFunction_g_mapsTo_Ioo {f g : ℝ → ℝ} (hfg : StateFunction f g)
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) : g y ∈ Set.Ioo (0 : ℝ) 1 := by
  have hg0 : g 0 = 0 := by nth_rw 1 [← hfg.map_zero]; exact hfg.g_f 0 ⟨le_rfl, zero_le_one⟩
  have hg1 : g 1 = 1 := by nth_rw 1 [← hfg.map_one]; exact hfg.g_f 1 ⟨zero_le_one, le_rfl⟩
  have hstrict := stateFunction_g_strictMonoOn hfg
  refine ⟨?_, ?_⟩
  · rw [← hg0]
    exact hstrict ⟨le_rfl, zero_le_one⟩ (Set.Ioo_subset_Icc_self hy) hy.1
  · rw [← hg1]
    exact hstrict (Set.Ioo_subset_Icc_self hy) ⟨zero_le_one, le_rfl⟩ hy.2

/-- A function constant on the fibers of a surjective map `part : Fin N → Fin K` takes `K` distinct
values if and only if its fibers coincide with those of `part`. -/
private lemma eq_iff_part_eq_of_ncard_range {N K : ℕ} {part : Fin N → Fin K}
    (hsurj : Function.Surjective part) {ψ : Fin N → ℝ}
    (hresp : ∀ i j, part i = part j → ψ i = ψ j)
    (hcard : Set.ncard (Set.range ψ) = K) :
    ∀ i j, ψ i = ψ j ↔ part i = part j := by
  classical
  -- Factor `ψ = v ∘ part` via a right inverse of `part`.
  choose sec hsec using hsurj
  let v : Fin K → ℝ := fun c => ψ (sec c)
  have hψ_eq : ∀ i, ψ i = v (part i) := fun i => hresp i (sec (part i)) (hsec (part i)).symm
  have hrange : Set.range ψ = Set.range v := by
    ext y
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨part i, (hψ_eq i).symm⟩
    · rintro ⟨c, rfl⟩; exact ⟨sec c, rfl⟩
  rw [hrange] at hcard
  have hinj : Function.Injective v := by
    have hfin : (Finset.univ.image v).card = (Finset.univ : Finset (Fin K)).card := by
      have h1 : ((Finset.univ.image v : Finset ℝ) : Set ℝ) = Set.range v := by
        ext y; simp
      rw [← h1, Set.ncard_coe_finset] at hcard
      simpa using hcard
    intro c₁ c₂ heq
    exact Finset.injOn_of_card_image_eq hfin (Finset.mem_univ c₁) (Finset.mem_univ c₂) heq
  intro i j
  rw [hψ_eq i, hψ_eq j]
  exact ⟨fun h => hinj h, fun h => congrArg v h⟩

/-- Rank (number of strictly smaller classes) of class `c` in a configuration `φ` that factors
injectively through `part`. -/
private noncomputable def classRank {N K : ℕ} (part : Fin N → Fin K)
    (hsurj : Function.Surjective part) (φ : Fin N → ℝ) (c : Fin K) : ℕ := by
  classical
  exact (Finset.univ.filter fun c' : Fin K =>
    φ (Classical.choose (hsurj c')) < φ (Classical.choose (hsurj c))).card

/-- One non-absorbing step of `fire` from `firingSection part c`:
returns to `firingSection part c_top` (where `c_top` is the unique maximum class), rotates every
class's rank by `+1 mod K`, and has the exact non-absorbing formula `g (f (ψ i) + s k)` off `c_top`.
-/
private lemma fire_step_props {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    {f g : ℝ → ℝ} (hfg : StateFunction f g)
    {s : ℕ → ℝ} (hs : ∀ k, 1 ≤ k → 0 < s k)
    {part : Fin N → Fin K} (hsurj : Function.Surjective part)
    {c : Fin K} {φ : Fin N → ℝ} (hφ : φ ∈ firingSection part c)
    (hcard : Set.ncard (Set.range (fire (N := N) f g s φ)) = K) :
    ∃ c_top : Fin K,
      fire (N := N) f g s φ ∈ firingSection part c_top ∧
      (∀ c' : Fin K, classRank part hsurj (fire (N := N) f g s φ) c' =
        (classRank part hsurj φ c' + 1) % K) ∧
      (let M := ⨆ j, φ j
       let ψ : Fin N → ℝ := fun i => φ i + (1 - M)
       let k := (Finset.univ.filter fun i => ψ i = 1).card
       (∀ i, part i = c_top ↔ ψ i = 1) ∧
       (∀ i, part i ≠ c_top →
         ψ i ∈ Set.Ioo (0 : ℝ) 1 ∧
         f (ψ i) + s k ∈ Set.Ioo (0 : ℝ) 1 ∧
         fire (N := N) f g s φ i = g (f (ψ i) + s k))) := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  set M : ℝ := ⨆ j, φ j
  set ψ : Fin N → ℝ := fun i => φ i + (1 - M)
  set k : ℕ := (Finset.univ.filter fun i => ψ i = 1).card
  set φ' : Fin N → ℝ := fire (N := N) f g s φ
  have hφ_le_M : ∀ i, φ i ≤ M := fun i => le_ciSup (Set.finite_range φ).bddAbove i
  obtain ⟨i_max, hi_max⟩ : ∃ i : Fin N, φ i = M := by
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ φ Finset.univ_nonempty
    refine ⟨i, le_antisymm (hφ_le_M i) (ciSup_le fun j => hi j (Finset.mem_univ j))⟩
  set c_top : Fin K := part i_max
  -- Since `K ≥ 2`, there is a class ≠ c, so `0 < M < 1`.
  have hM_Ioo : M ∈ Set.Ioo (0 : ℝ) 1 := by
    have hother : ∃ c₁ : Fin K, c₁ ≠ c := by
      by_cases h0 : (⟨0, by omega⟩ : Fin K) = c
      · exact ⟨⟨1, by omega⟩, fun h => by
          have := congrArg Fin.val (h.trans h0.symm); dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, h0⟩
    rcases hother with ⟨c₁, hc₁⟩
    obtain ⟨j₁, hj₁⟩ := hsurj c₁
    have hj₁_Ioo : φ j₁ ∈ Set.Ioo (0 : ℝ) 1 := hφ.2.1 j₁ (by rw [hj₁]; exact hc₁)
    have hM_pos : 0 < M := lt_of_lt_of_le hj₁_Ioo.1 (hφ_le_M j₁)
    have hM_lt : M < 1 := by
      rw [← hi_max]
      by_cases hc_top : part i_max = c
      · linarith [hφ.1 i_max hc_top]
      · exact (hφ.2.1 i_max hc_top).2
    exact ⟨hM_pos, hM_lt⟩
  have hψ_eq_one : ∀ i, part i = c_top ↔ ψ i = 1 := fun i => by
    dsimp only [ψ, c_top]
    constructor
    · intro h
      have hEq := (hφ.2.2 i i_max).mpr h
      linarith
    · intro h
      have hEq : φ i = φ i_max := by linarith
      exact (hφ.2.2 i i_max).mp hEq
  have hk_pos : 1 ≤ k := by
    have hmem : i_max ∈ Finset.univ.filter fun i => ψ i = 1 := by
      simp [(hψ_eq_one i_max).mp rfl]
    exact Finset.card_pos.mpr ⟨i_max, hmem⟩
  have hsk_pos : 0 < s k := hs k hk_pos
  have hφ'_resp : ∀ i j, part i = part j → φ' i = φ' j := fun i j hij => by
    have hφ_eq : φ i = φ j := (hφ.2.2 i j).mpr hij
    have hψ_eq : ψ i = ψ j := by dsimp only [ψ]; rw [hφ_eq]
    dsimp only [φ', fire]
    change (if ψ i = 1 ∨ 1 ≤ f (ψ i) + s k then 0 else g (f (ψ i) + s k)) =
      if ψ j = 1 ∨ 1 ≤ f (ψ j) + s k then 0 else g (f (ψ j) + s k)
    rw [hψ_eq]
  have hφ'_eq_iff : ∀ i j, φ' i = φ' j ↔ part i = part j :=
    eq_iff_part_eq_of_ncard_range hsurj hφ'_resp hcard
  have hφ'_zero : ∀ i, part i = c_top → φ' i = 0 := fun i hi => by
    have h1 : ψ i = 1 := (hψ_eq_one i).mp hi
    dsimp only [φ', fire]
    change (if ψ i = 1 ∨ 1 ≤ f (ψ i) + s k then 0 else g (f (ψ i) + s k)) = 0
    simp [h1]
  have hφ'_off : ∀ i, part i ≠ c_top →
      ψ i ∈ Set.Ioo (0 : ℝ) 1 ∧ f (ψ i) + s k ∈ Set.Ioo (0 : ℝ) 1 ∧
      φ' i = g (f (ψ i) + s k) := by
    intro i hi
    have hψ_ne : ψ i ≠ 1 := fun h => hi ((hψ_eq_one i).mpr h)
    have hφ_nonneg : 0 ≤ φ i := by
      by_cases hci : part i = c
      · linarith [hφ.1 i hci]
      · exact (hφ.2.1 i hci).1.le
    have hψ_Ioo : ψ i ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨by dsimp only [ψ]; linarith [hM_Ioo.2], ?_⟩
      have hle : ψ i ≤ 1 := by dsimp only [ψ]; linarith [hφ_le_M i]
      exact lt_of_le_of_ne hle hψ_ne
    have hφ'_ne_zero : φ' i ≠ 0 := by
      intro h0
      have hEq : φ' i = φ' i_max := by rw [h0, hφ'_zero i_max rfl]
      exact hi ((hφ'_eq_iff i i_max).mp hEq)
    have hlt1 : f (ψ i) + s k < 1 := by
      by_contra hge
      push Not at hge
      apply hφ'_ne_zero
      dsimp only [φ', fire]
      change (if ψ i = 1 ∨ 1 ≤ f (ψ i) + s k then 0 else g (f (ψ i) + s k)) = 0
      simp [hge]
    have hf_Ioo : f (ψ i) ∈ Set.Ioo (0 : ℝ) 1 := stateFunction_mapsTo_Ioo hfg hψ_Ioo
    have hsum_Ioo : f (ψ i) + s k ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hf_Ioo.1], hlt1⟩
    have hval : φ' i = g (f (ψ i) + s k) := by
      dsimp only [φ', fire]
      change (if ψ i = 1 ∨ 1 ≤ f (ψ i) + s k then 0 else g (f (ψ i) + s k)) = _
      have hnot : ¬ (ψ i = 1 ∨ 1 ≤ f (ψ i) + s k) := by
        push Not; exact ⟨hψ_ne, hlt1⟩
      simp [hnot]
    exact ⟨hψ_Ioo, hsum_Ioo, hval⟩
  have hφ'_mem : φ' ∈ firingSection part c_top := by
    refine ⟨hφ'_zero, fun i hi => ?_, hφ'_eq_iff⟩
    rcases hφ'_off i hi with ⟨_, hsum_Ioo, hval⟩
    rw [hval]
    exact stateFunction_g_mapsTo_Ioo hfg hsum_Ioo
  -- Rank rotation: `classRank φ' c' = (classRank φ c' + 1) % K`.
  have hrank : ∀ c' : Fin K, classRank part hsurj φ' c' = (classRank part hsurj φ c' + 1) % K := by
    intro c'
    let val : Fin K → ℝ := fun d => φ (Classical.choose (hsurj d))
    let val' : Fin K → ℝ := fun d => φ' (Classical.choose (hsurj d))
    have hval_lt_top : ∀ d : Fin K, d ≠ c_top → val d < val c_top := fun d hd => by
      have hle : val d ≤ val c_top := by
        have htop : val c_top = M := by
          dsimp only [val]
          rw [← hi_max]
          exact (hφ.2.2 _ i_max).mpr (Classical.choose_spec (hsurj c_top))
        rw [htop]
        exact hφ_le_M _
      have hne : val d ≠ val c_top := fun h => by
        have hp := (hφ.2.2 _ _).mp h
        rw [Classical.choose_spec (hsurj d), Classical.choose_spec (hsurj c_top)] at hp
        exact hd hp
      exact lt_of_le_of_ne hle hne
    have hval'_zero : val' c_top = 0 := hφ'_zero _ (Classical.choose_spec (hsurj c_top))
    have hval'_pos : ∀ d : Fin K, d ≠ c_top → 0 < val' d := fun d hd =>
      (hφ'_mem.2.1 _ (by rw [Classical.choose_spec (hsurj d)]; exact hd)).1
    have hval'_lt_iff : ∀ d₁ d₂ : Fin K, d₁ ≠ c_top → d₂ ≠ c_top →
        (val' d₁ < val' d₂ ↔ val d₁ < val d₂) := by
      intro d₁ d₂ hd₁ hd₂
      let i₁ := Classical.choose (hsurj d₁)
      let i₂ := Classical.choose (hsurj d₂)
      have hi₁ : part i₁ ≠ c_top := by rw [Classical.choose_spec (hsurj d₁)]; exact hd₁
      have hi₂ : part i₂ ≠ c_top := by rw [Classical.choose_spec (hsurj d₂)]; exact hd₂
      rcases hφ'_off i₁ hi₁ with ⟨hψ₁, hs₁, hv₁⟩
      rcases hφ'_off i₂ hi₂ with ⟨hψ₂, hs₂, hv₂⟩
      dsimp only [val, val']
      rw [hv₁, hv₂]
      rw [(stateFunction_g_strictMonoOn hfg).lt_iff_lt (Set.Ioo_subset_Icc_self hs₁)
        (Set.Ioo_subset_Icc_self hs₂), add_lt_add_iff_right,
        (stateFunction_strictMonoOn hfg).lt_iff_lt (Set.Ioo_subset_Icc_self hψ₁)
          (Set.Ioo_subset_Icc_self hψ₂)]
      dsimp only [ψ]
      exact add_lt_add_iff_right (1 - M)
    by_cases hct : c' = c_top
    · subst hct
      have hrank_top : classRank part hsurj φ c_top = K - 1 := by
        unfold classRank
        have hfilt : (Finset.univ.filter fun d : Fin K => val d < val c_top) =
            Finset.univ.erase c_top := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
          exact ⟨fun h heq => lt_irrefl _ (heq ▸ h), hval_lt_top d⟩
        change (Finset.univ.filter fun d : Fin K => val d < val c_top).card = K - 1
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hrank'_top : classRank part hsurj φ' c_top = 0 := by
        unfold classRank
        change (Finset.univ.filter fun d : Fin K => val' d < val' c_top).card = 0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro d _
        rw [hval'_zero, not_lt]
        by_cases hd : d = c_top
        · rw [hd, hval'_zero]
        · exact (hval'_pos d hd).le
      rw [hrank'_top, hrank_top, show K - 1 + 1 = K by omega, Nat.mod_self]
    · have hrank_lt : classRank part hsurj φ c' + 1 < K := by
        unfold classRank
        change (Finset.univ.filter fun d : Fin K => val d < val c').card + 1 < K
        have hsub : (Finset.univ.filter fun d : Fin K => val d < val c') ⊆
            (Finset.univ.erase c').erase c_top := by
          intro d hd
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          refine ⟨fun h => ?_, fun h => lt_irrefl _ (h ▸ hd)⟩
          subst h
          exact lt_asymm hd (hval_lt_top c' hct)
        have hcard_le := Finset.card_le_card hsub
        have hmem_erase : c_top ∈ (Finset.univ : Finset (Fin K)).erase c' :=
          Finset.mem_erase.mpr ⟨Ne.symm hct, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hmem_erase, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin] at hcard_le
        omega
      have hfilt_eq : (Finset.univ.filter fun d : Fin K => val' d < val' c') =
          insert c_top (Finset.univ.filter fun d : Fin K => val d < val c') := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hd : d = c_top
        · subst hd
          simp only [true_or, iff_true, hval'_zero]
          exact hval'_pos c' hct
        · simp only [hd, false_or]
          exact hval'_lt_iff d c' hd hct
      have hnotmem : c_top ∉ Finset.univ.filter fun d : Fin K => val d < val c' := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        exact (hval_lt_top c' hct).le
      unfold classRank
      change (Finset.univ.filter fun d : Fin K => val' d < val' c').card =
        ((Finset.univ.filter fun d : Fin K => val d < val c').card + 1) % K
      rw [hfilt_eq, Finset.card_insert_of_notMem hnotmem]
      exact (Nat.mod_eq_of_lt hrank_lt).symm
  exact ⟨c_top, hφ'_mem, hrank, hψ_eq_one, hφ'_off⟩

/-- One non-absorbing step of `fire` is injective across all firing sections
`⋃ c, firingSection part c`. -/
private lemma fire_step_inj {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    {f g : ℝ → ℝ} (hfg : StateFunction f g)
    {s : ℕ → ℝ} (hs : ∀ k, 1 ≤ k → 0 < s k)
    {part : Fin N → Fin K} (hsurj : Function.Surjective part)
    {c₁ c₂ : Fin K} {φ₁ φ₂ : Fin N → ℝ}
    (hφ₁ : φ₁ ∈ firingSection part c₁) (hφ₂ : φ₂ ∈ firingSection part c₂)
    (hcard₁ : Set.ncard (Set.range (fire (N := N) f g s φ₁)) = K)
    (hcard₂ : Set.ncard (Set.range (fire (N := N) f g s φ₂)) = K)
    (heq : fire (N := N) f g s φ₁ = fire (N := N) f g s φ₂) :
    φ₁ = φ₂ := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨ct₁, hmem₁, _, htop₁, hoff₁⟩ := fire_step_props hN hK hfg hs hsurj hφ₁ hcard₁
  obtain ⟨ct₂, hmem₂, _, htop₂, hoff₂⟩ := fire_step_props hN hK hfg hs hsurj hφ₂ hcard₂
  -- `ct₁ = ct₂` because both are the unique class where `fire φ₁ = fire φ₂` vanishes.
  have hct : ct₁ = ct₂ := by
    obtain ⟨i, hi⟩ := hsurj ct₁
    have h0 : fire (N := N) f g s φ₂ i = 0 := by rw [← heq]; exact hmem₁.1 i hi
    by_contra hne
    have hpos := (hmem₂.2.1 i (by rw [hi]; exact hne)).1
    linarith
  subst hct
  set M₁ : ℝ := ⨆ j, φ₁ j
  set M₂ : ℝ := ⨆ j, φ₂ j
  set ψ₁ : Fin N → ℝ := fun i => φ₁ i + (1 - M₁)
  set ψ₂ : Fin N → ℝ := fun i => φ₂ i + (1 - M₂)
  set k₁ : ℕ := (Finset.univ.filter fun i => ψ₁ i = 1).card
  set k₂ : ℕ := (Finset.univ.filter fun i => ψ₂ i = 1).card
  have hk_eq : k₁ = k₂ := by
    dsimp only [k₁, k₂]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (htop₁ i).symm.trans (htop₂ i)
  -- Recover `ψ₁ = ψ₂` pointwise.
  have hψ_eq : ψ₁ = ψ₂ := by
    funext i
    by_cases hi : part i = ct₁
    · rw [(htop₁ i).mp hi, (htop₂ i).mp hi]
    · rcases hoff₁ i hi with ⟨hψ₁_Ioo, hs₁_Ioo, hv₁⟩
      rcases hoff₂ i hi with ⟨hψ₂_Ioo, hs₂_Ioo, hv₂⟩
      have hg_eq : g (f (ψ₁ i) + s k₁) = g (f (ψ₂ i) + s k₂) := by
        rw [← hv₁, ← hv₂, heq]
      have hf_eq : f (ψ₁ i) + s k₁ = f (ψ₂ i) + s k₂ := by
        have := congrArg f hg_eq
        rwa [hfg.f_g _ (Set.Ioo_subset_Icc_self hs₁_Ioo),
          hfg.f_g _ (Set.Ioo_subset_Icc_self hs₂_Ioo)] at this
      rw [hk_eq] at hf_eq
      have hf_eq' : f (ψ₁ i) = f (ψ₂ i) := by linarith
      have := congrArg g hf_eq'
      rwa [hfg.g_f _ (Set.Ioo_subset_Icc_self hψ₁_Ioo),
        hfg.g_f _ (Set.Ioo_subset_Icc_self hψ₂_Ioo)] at this
  -- Recover `1 - M₁ = 1 - M₂` as the minimum of `ψ₁ = ψ₂`.
  have hmin_eq : ∀ {c : Fin K} {φ : Fin N → ℝ}, φ ∈ firingSection part c →
      (⨅ j, (φ j + (1 - ⨆ l, φ l))) = 1 - ⨆ l, φ l := by
    intro c φ hφ
    apply le_antisymm
    · obtain ⟨i₀, hi₀⟩ := hsurj c
      have h0 : φ i₀ = 0 := hφ.1 i₀ hi₀
      calc (⨅ j, (φ j + (1 - ⨆ l, φ l)))
          ≤ φ i₀ + (1 - ⨆ l, φ l) := ciInf_le (Set.finite_range _).bddBelow i₀
        _ = 1 - ⨆ l, φ l := by rw [h0, zero_add]
    · refine le_ciInf fun j => ?_
      have hnonneg : 0 ≤ φ j := by
        by_cases hj : part j = c
        · linarith [hφ.1 j hj]
        · exact (hφ.2.1 j hj).1.le
      linarith
  have hM_eq : 1 - M₁ = 1 - M₂ := by
    rw [← hmin_eq hφ₁, ← hmin_eq hφ₂]
    exact congrArg (fun u : Fin N → ℝ => ⨅ j, u j) hψ_eq
  funext i
  have hi := congrFun hψ_eq i
  dsimp only [ψ₁, ψ₂] at hi
  linarith

end Helpers

/-- **The return map is injective.** Let `N ≥ 2`, let `f` and `g` satisfy the state-function
hypotheses (`StateFunction`), and let the group pulse strengths satisfy `s k > 0` for every
group size `k ≥ 1`. Fix a partition of the `N` oscillators into `K ≥ 2` classes, given by a
surjective `part : Fin N → Fin K` (surjectivity says every class is nonempty), and one class
`c₀` of it. Let `Z = firingSection part c₀` be the set of configurations in which the
oscillators of `c₀` have phase `0`, the other oscillators have phases in `(0, 1)`, and two
oscillators have the same phase exactly when they are in the same class. Let
`D = noAbsorptionSet f g s part c₀` be the set of `φ ∈ Z` such that each of `fire^[1] φ`, …,
`fire^[K] φ` takes exactly `K` distinct phase values. Then the return map
`R = returnMap f g s K = fire^[K]` maps `D` into `Z`, and `R` is injective on `D`.

Source: R. E. Mirollo and S. H. Strogatz, "Synchronization of pulse-coupled biological
oscillators", SIAM J. Appl. Math. 50 (1990) 1645–1662. -/
theorem mapsTo_injOn_returnMap {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K)
    (f g : ℝ → ℝ) (hfg : StateFunction f g)
    (s : ℕ → ℝ) (hs : ∀ k, 1 ≤ k → 0 < s k)
    (part : Fin N → Fin K) (hsurj : Function.Surjective part) (c₀ : Fin K) :
    Set.MapsTo (returnMap (N := N) f g s K)
      (noAbsorptionSet f g s part c₀) (firingSection part c₀) ∧
    Set.InjOn (returnMap (N := N) f g s K)
      (noAbsorptionSet f g s part c₀) := by
  -- For any `φ ∈ noAbsorptionSet` and `t ≤ K`, `fire^[t] φ` lies in some `firingSection` and has
  -- class ranks rotated by `+t mod K`.
  have hiter : ∀ φ ∈ noAbsorptionSet f g s part c₀, ∀ t ≤ K,
      (∃ c : Fin K, (fire (N := N) f g s)^[t] φ ∈ firingSection part c) ∧
      (∀ c' : Fin K, classRank part hsurj ((fire (N := N) f g s)^[t] φ) c' =
        (classRank part hsurj φ c' + t) % K) := by
    intro φ hφ t
    induction t with
    | zero =>
      intro _
      refine ⟨⟨c₀, hφ.1⟩, fun c' => ?_⟩
      simp only [Function.iterate_zero, id_eq, add_zero]
      have hlt : classRank part hsurj φ c' < K := by
        classical
        unfold classRank
        have hsub : (Finset.univ.filter fun d : Fin K =>
            φ (Classical.choose (hsurj d)) < φ (Classical.choose (hsurj c'))) ⊆
            Finset.univ.erase c' := by
          intro d hd
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
          exact Finset.mem_erase.mpr ⟨fun h => lt_irrefl _ (h ▸ hd), Finset.mem_univ _⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
        omega
      exact (Nat.mod_eq_of_lt hlt).symm
    | succ t ih =>
      intro ht
      obtain ⟨⟨c, hc⟩, hrank⟩ := ih (Nat.le_of_succ_le ht)
      have hcard : Set.ncard
          (Set.range (fire (N := N) f g s ((fire (N := N) f g s)^[t] φ))) = K := by
        rw [← Function.iterate_succ_apply' (fire (N := N) f g s) t φ]
        exact hφ.2 (t + 1) (Nat.succ_pos t) ht
      obtain ⟨c_top, hmem, hstep_rank, _⟩ := fire_step_props hN hK hfg hs hsurj hc hcard
      rw [Function.iterate_succ_apply']
      refine ⟨⟨c_top, hmem⟩, fun c' => ?_⟩
      rw [hstep_rank c', hrank c', Nat.mod_add_mod, add_assoc]
  refine ⟨?_, ?_⟩
  · -- Part 1: `MapsTo`
    intro φ hφ
    obtain ⟨⟨c, hc⟩, hrank⟩ := hiter φ hφ K le_rfl
    have hc_eq : c = c₀ := by
      -- Both `c` and `c₀` have `classRank = 0` in `fire^[K] φ`!
      have hrank0_init : classRank part hsurj φ c₀ = 0 := by
        classical
        unfold classRank
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro d _
        rw [not_lt, hφ.1.1 _ (Classical.choose_spec (hsurj c₀))]
        by_cases hd : d = c₀
        · rw [hφ.1.1 _ (by rw [Classical.choose_spec (hsurj d)]; exact hd)]
        · exact (hφ.1.2.1 _ (by rw [Classical.choose_spec (hsurj d)]; exact hd)).1.le
      have hrank0_end : classRank part hsurj ((fire (N := N) f g s)^[K] φ) c₀ = 0 := by
        rw [hrank c₀, hrank0_init, zero_add, Nat.mod_self]
      by_contra hne
      classical
      have hmem_filt : c ∈ Finset.univ.filter fun d : Fin K =>
          ((fire (N := N) f g s)^[K] φ) (Classical.choose (hsurj d)) <
          ((fire (N := N) f g s)^[K] φ) (Classical.choose (hsurj c₀)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hc.1 _ (Classical.choose_spec (hsurj c))]
        exact (hc.2.1 _ (by rw [Classical.choose_spec (hsurj c₀)]; exact Ne.symm hne)).1
      have hpos : 0 < classRank part hsurj ((fire (N := N) f g s)^[K] φ) c₀ :=
        Finset.card_pos.mpr ⟨c, hmem_filt⟩
      omega
    subst hc_eq
    exact hc
  · -- Part 2: `InjOn`
    intro φ₁ hφ₁ φ₂ hφ₂ heq
    have hback : ∀ d ≤ K,
        (fire (N := N) f g s)^[K - d] φ₁ = (fire (N := N) f g s)^[K - d] φ₂ := by
      intro d
      induction d with
      | zero => intro _; simpa [returnMap] using heq
      | succ d ih =>
        intro hd
        have hstep := ih (Nat.le_of_succ_le hd)
        set t := K - (d + 1)
        have ht1 : t + 1 = K - d := by omega
        rw [← ht1, Function.iterate_succ_apply', Function.iterate_succ_apply'] at hstep
        obtain ⟨⟨c₁, hc₁⟩, _⟩ := hiter φ₁ hφ₁ t (by omega)
        obtain ⟨⟨c₂, hc₂⟩, _⟩ := hiter φ₂ hφ₂ t (by omega)
        have hcard₁ : Set.ncard (Set.range (fire (N := N) f g s ((fire (N := N) f g s)^[t] φ₁))) =
            K := by
          rw [← Function.iterate_succ_apply' (fire (N := N) f g s) t φ₁]
          exact hφ₁.2 (t + 1) (Nat.succ_pos t) (by omega)
        have hcard₂ : Set.ncard (Set.range (fire (N := N) f g s ((fire (N := N) f g s)^[t] φ₂))) =
            K := by
          rw [← Function.iterate_succ_apply' (fire (N := N) f g s) t φ₂]
          exact hφ₂.2 (t + 1) (Nat.succ_pos t) (by omega)
        exact fire_step_inj hN hK hfg hs hsurj hc₁ hc₂ hcard₁ hcard₂ hstep
    simpa using hback K le_rfl

end WantedExt.Biology.Neuroscience.PulseCoupledReturnMapWanted
