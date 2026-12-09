/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.PowerSeries.ExponentialGeneratingFunction
public import MathlibExt.Combinatorics.Digraph.TournamentScoreSequence
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting tournaments with a specified number of circular triads

Proof of Theorem 10 of Ian R. Harris and Ryan P. A. McShane,
"Counting Tournaments with a Specified Number of Circular Triads",
*Journal of Integer Sequences* 27 (2024), Article 24.8.7.

Every tournament on `Fin n` (`n ≥ 1`) has a unique minimum nonempty bottom cut `S`
(a nonempty subset losing all games to its complement). The induced tournament on `S`
is irreducible, every circular triad lies entirely inside `S` or entirely inside `Sᶜ`,
and every irreducible tournament on `k ≥ 2` players has at least one circular triad.
Splitting by `S.card = 1` vs `S.card ≥ 2` yields the exponential generating function
recurrence
`G_0(X) = (1 - X)⁻¹` and `G_d(X) = (1 - X)⁻¹ * ∑_{c=1}^d A_c(X) * G_{d-c}(X)` (`d ≥ 1`),
whose solution is the composition sum over `L : List ℕ` of positive integers summing to `d`.
Grouping compositions by their underlying multiset (`Nat.Partition d`) with the multinomial
list-count identity yields `tournament_egf`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.GraphTheory.TournamentScoreSequenceWanted

/-- The atomic generator `A_d(x) = ∑_n N(n, d) xⁿ / n!`.

Source: Ian R. Harris and Ryan P. A. McShane, "Counting
Tournaments with a Specified Number of Circular
Triads", Journal of Integer Sequences 27 (2024), Article 24.8.7, Section 3. -/
noncomputable def atomicGenerator (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (atomCount n d : ℚ) / n.factorial

/-! ### Part 1: Bottom cuts and unique irreducible decomposition of tournaments -/

private def IsBottomCut {n : ℕ} (T : Fin n → Fin n → Bool) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ ∀ i ∈ S, ∀ j, j ∉ S → T i j = false

private instance {n : ℕ} (T : Fin n → Fin n → Bool) (S : Finset (Fin n)) :
    Decidable (IsBottomCut T S) :=
  inferInstanceAs (Decidable (S.Nonempty ∧ ∀ i ∈ S, ∀ j, j ∉ S → T i j = false))

private lemma bottomCut_total {n : ℕ} {T : Fin n → Fin n → Bool} (hT : IsTournament T)
    {S₁ S₂ : Finset (Fin n)} (h₁ : IsBottomCut T S₁) (h₂ : IsBottomCut T S₂) :
    S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ := by
  by_contra h
  push Not at h
  obtain ⟨h12, h21⟩ := h
  obtain ⟨a, ha1, ha2⟩ := Finset.not_subset.mp h12
  obtain ⟨b, hb2, hb1⟩ := Finset.not_subset.mp h21
  have hab : a ≠ b := fun heq => ha2 (heq ▸ hb2)
  have h1 := h₁.2 a ha1 b hb1
  have h2 := h₂.2 b hb2 a ha2
  exact hT.2 a b hab (h1.trans h2.symm)

private lemma exists_minBottomCut {n : ℕ} (hn : 0 < n) {T : Fin n → Fin n → Bool}
    (hT : IsTournament T) :
    ∃ S : Finset (Fin n), IsBottomCut T S ∧ ∀ R, IsBottomCut T R → S ⊆ R := by
  have huniv : IsBottomCut T Finset.univ :=
    ⟨⟨⟨0, hn⟩, Finset.mem_univ _⟩, fun _ _ j hj => (hj (Finset.mem_univ j)).elim⟩
  have hne : (Finset.univ.filter (IsBottomCut T)).Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniv⟩⟩
  obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image _ Finset.card hne
  have hScut : IsBottomCut T S := (Finset.mem_filter.mp hSmem).2
  refine ⟨S, hScut, fun R hR => ?_⟩
  rcases bottomCut_total hT hScut hR with hsub | hsub
  · exact hsub
  · have hle : S.card ≤ R.card := hSmin R (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩)
    exact (Finset.eq_of_subset_of_card_le hsub hle).symm.subset

private noncomputable def minBottomCut {n : ℕ} (T : Fin n → Fin n → Bool) : Finset (Fin n) :=
  if h : ∃ S : Finset (Fin n), IsBottomCut T S ∧ ∀ R, IsBottomCut T R → S ⊆ R then
    Classical.choose h
  else ∅

private lemma minBottomCut_spec {n : ℕ} (hn : 0 < n) {T : Fin n → Fin n → Bool}
    (hT : IsTournament T) :
    IsBottomCut T (minBottomCut T) ∧
      ∀ S, IsBottomCut T S → minBottomCut T ⊆ S := by
  have hex := exists_minBottomCut hn hT
  have heq : minBottomCut T = Classical.choose hex := by
    simp only [minBottomCut, hex, ↓reduceDIte]
  rw [heq]
  exact Classical.choose_spec hex

private lemma minBottomCut_eq_of_minimal {n : ℕ} (hn : 0 < n) {T : Fin n → Fin n → Bool}
    (hT : IsTournament T) {S : Finset (Fin n)} (hS : IsBottomCut T S)
    (hmin : ∀ R, IsBottomCut T R → S ⊆ R) : minBottomCut T = S := by
  obtain ⟨h1, h2⟩ := minBottomCut_spec hn hT
  exact Finset.Subset.antisymm (h2 S hS) (hmin _ h1)

/-! ### Part 2: Restricting and gluing tournaments along a subset `S` -/

private def restrictTour {n : ℕ} (S : Finset (Fin n)) (T : Fin n → Fin n → Bool) :
    Fin S.card → Fin S.card → Bool :=
  let e := S.orderIsoOfFin rfl
  fun i j => T (e i).1 (e j).1

private lemma isTournament_restrictTour {n : ℕ} (S : Finset (Fin n))
    {T : Fin n → Fin n → Bool} (hT : IsTournament T) :
    IsTournament (restrictTour S T) := by
  refine ⟨fun i => hT.1 _, fun i j hij => hT.2 _ _ ?_⟩
  intro heq
  exact hij ((S.orderIsoOfFin rfl).injective (Subtype.ext heq))

private lemma not_isReducible_restrictTour_minBottomCut {n : ℕ} (hn : 0 < n)
    {T : Fin n → Fin n → Bool} (hT : IsTournament T) :
    ¬ IsReducible (restrictTour (minBottomCut T) T) := by
  obtain ⟨hcut, hmin⟩ := minBottomCut_spec hn hT
  set S := minBottomCut T
  rintro ⟨R, hRne, hRlt, hRcut⟩
  set e := S.orderIsoOfFin rfl
  let R' : Finset (Fin n) := R.image (fun i => (e i).1)
  have hR'_ne : R'.Nonempty := by
    obtain ⟨i, hi⟩ := hRne
    exact ⟨(e i).1, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
  have hR'_cut : IsBottomCut T R' := by
    refine ⟨hR'_ne, fun a ha b hb => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    by_cases hbS : b ∈ S
    · set j := e.symm ⟨b, hbS⟩
      have hj : j ∉ R := by
        intro hjR
        apply hb
        exact Finset.mem_image.mpr ⟨j, hjR, by simp [j]⟩
      have h := hRcut i hi j hj
      have hjeq : (e j).1 = b := by simp [j]
      change T (e i).1 (e j).1 = false at h
      rwa [hjeq] at h
    · exact hcut.2 _ (e i).2 b hbS
  have hS_sub_R' : S ⊆ R' := hmin R' hR'_cut
  apply hRlt
  ext i
  simp only [Finset.mem_univ, iff_true]
  have hmem : (e i).1 ∈ R' := hS_sub_R' (e i).2
  obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hmem
  have hij : j = i := e.injective (Subtype.ext heq)
  exact hij ▸ hj

private lemma card_filter_eq_of_bij {α β : Type*} {s : Finset α} {t : Finset β}
    (f : α → β) (hf_mem : ∀ a ∈ s, f a ∈ t)
    (hf_inj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, f a₁ = f a₂ → a₁ = a₂)
    (hf_surj : ∀ b ∈ t, ∃ a ∈ s, f a = b) : s.card = t.card :=
  Finset.card_bij (fun a _ => f a) hf_mem hf_inj fun b hb =>
    let ⟨a, ha, h⟩ := hf_surj b hb
    ⟨a, ha, h⟩

private lemma isCircularTriad_subset_left_or_right {n : ℕ} {T : Fin n → Fin n → Bool}
    (hT : IsTournament T) {S : Finset (Fin n)} (hS : IsBottomCut T S)
    {C : Finset (Fin n)} (hC : IsCircularTriad T C) :
    C ⊆ S ∨ C ⊆ Sᶜ := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨a, haC, haS⟩ := Finset.not_subset.mp h1
  obtain ⟨b, hbC, hbSc⟩ := Finset.not_subset.mp h2
  have hbS : b ∈ S := by simpa using hbSc
  have haS' : a ∉ S := haS
  have hCS_pos : 0 < (C ∩ S).card := Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr ⟨hbC, hbS⟩⟩
  have hCSc_pos : 0 < (C \ S).card := Finset.card_pos.mpr ⟨a, Finset.mem_sdiff.mpr ⟨haC, haS'⟩⟩
  have hsum : (C ∩ S).card + (C \ S).card = 3 := by
    rw [Finset.card_inter_add_card_sdiff, hC.1]
  have hcases : (C ∩ S).card = 1 ∨ (C \ S).card = 1 := by omega
  rcases hcases with h1 | h1
  · have hsub : C.filter (fun j => T b j) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj
      obtain ⟨hjC, hTbj⟩ := Finset.mem_filter.mp hj
      by_cases hjS : j ∈ S
      · have hjb : j = b := by
          have hmem_j : j ∈ C ∩ S := Finset.mem_inter.mpr ⟨hjC, hjS⟩
          have hmem_b : b ∈ C ∩ S := Finset.mem_inter.mpr ⟨hbC, hbS⟩
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
          rw [hu, Finset.mem_singleton] at hmem_j hmem_b
          rw [hmem_j, hmem_b]
        subst hjb
        rw [hT.1] at hTbj
        exact Bool.false_ne_true hTbj
      · rw [hS.2 b hbS j hjS] at hTbj
        exact Bool.false_ne_true hTbj
    have hdeg := hC.2 b hbC
    rw [hsub, Finset.card_empty] at hdeg
    omega
  · have hsub : C ∩ S ⊆ C.filter (fun j => T a j) := by
      intro j hj
      obtain ⟨hjC, hjS⟩ := Finset.mem_inter.mp hj
      refine Finset.mem_filter.mpr ⟨hjC, ?_⟩
      have hja : j ≠ a := fun heq => haS' (heq ▸ hjS)
      have hfalse := hS.2 j hjS a haS'
      have hne := hT.2 a j hja.symm
      rw [hfalse] at hne
      cases hTaj : T a j <;> simp_all
    have hle : (C ∩ S).card ≤ (C.filter (fun j => T a j)).card := Finset.card_le_card hsub
    have hdeg := hC.2 a haC
    omega

private lemma circularTriadCount_restrictTour_add {n : ℕ} {T : Fin n → Fin n → Bool}
    (hT : IsTournament T) {S : Finset (Fin n)} (hS : IsBottomCut T S) :
    circularTriadCount T =
      circularTriadCount (restrictTour S T) + circularTriadCount (restrictTour Sᶜ T) := by
  have hcount : ∀ U : Finset (Fin n),
      circularTriadCount (restrictTour U T) =
        ((Finset.univ.powersetCard 3).filter (fun C => IsCircularTriad T C ∧ C ⊆ U)).card := by
    intro U
    set e := U.orderIsoOfFin rfl
    unfold circularTriadCount
    refine card_filter_eq_of_bij
      (fun A => A.image (fun i => (e i).1)) ?_ ?_ ?_
    · intro A hA
      obtain ⟨hA3, hAtriad⟩ := Finset.mem_filter.mp hA
      rw [Finset.mem_powersetCard] at hA3
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ (fun i j hij => e.injective (Subtype.ext hij))]
        exact hA3.2
      · refine ⟨?_, fun x hx => ?_⟩
        · rw [Finset.card_image_of_injective _ (fun i j hij => e.injective (Subtype.ext hij))]
          exact hAtriad.1
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          have hdeg := hAtriad.2 i hi
          rw [← hdeg]
          symm
          refine card_filter_eq_of_bij (fun j => (e j).1) ?_ ?_ ?_
          · intro j hj
            obtain ⟨hjA, hTij⟩ := Finset.mem_filter.mp hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, hjA, rfl⟩, hTij⟩
          · intro j₁ _ j₂ _ heq; exact e.injective (Subtype.ext heq)
          · intro y hy
            obtain ⟨hyImg, hTiy⟩ := Finset.mem_filter.mp hy
            obtain ⟨j, hjA, rfl⟩ := Finset.mem_image.mp hyImg
            exact ⟨j, Finset.mem_filter.mpr ⟨hjA, hTiy⟩, rfl⟩
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact (e i).2
    · intro A₁ _ A₂ _ heq
      ext i
      constructor
      · intro hi
        have : (e i).1 ∈ A₂.image (fun j => (e j).1) := heq ▸ Finset.mem_image.mpr ⟨i, hi, rfl⟩
        obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp this
        exact (e.injective (Subtype.ext hji)) ▸ hj
      · intro hi
        have : (e i).1 ∈ A₁.image (fun j => (e j).1) := heq.symm ▸ Finset.mem_image.mpr ⟨i, hi, rfl⟩
        obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp this
        exact (e.injective (Subtype.ext hji)) ▸ hj
    · intro C hC
      obtain ⟨hC3, hCtriad, hCU⟩ := Finset.mem_filter.mp hC
      rw [Finset.mem_powersetCard] at hC3
      let A : Finset (Fin U.card) := Finset.univ.filter (fun i => (e i).1 ∈ C)
      have hImg : A.image (fun i => (e i).1) = C := by
        ext x
        simp only [Finset.mem_image, A, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx; exact ⟨e.symm ⟨x, hCU hx⟩, by simpa using hx, by simp⟩
      have hAcard : A.card = 3 := by
        have := Finset.card_image_of_injective A (fun i j hij => e.injective (Subtype.ext hij))
        rw [hImg, hC3.2] at this
        exact this.symm
      refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hAcard⟩, hAcard, fun i hi => ?_⟩, hImg⟩
      have hiC : (e i).1 ∈ C := (Finset.mem_filter.mp hi).2
      have hdeg := hCtriad.2 _ hiC
      rw [← hdeg]
      refine card_filter_eq_of_bij (fun j => (e j).1) ?_ ?_ ?_
      · intro j hj
        obtain ⟨hjA, hTij⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hjA).2, hTij⟩
      · intro j₁ _ j₂ _ heq; exact e.injective (Subtype.ext heq)
      · intro y hy
        obtain ⟨hyC, hTiy⟩ := Finset.mem_filter.mp hy
        set j := e.symm ⟨y, hCU hyC⟩
        have hjeq : (e j).1 = y := by simp [j]
        refine ⟨j, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjeq.symm ▸ hyC⟩, ?_⟩, hjeq⟩
        change T (e i).1 (e j).1 = true
        rwa [hjeq]
  rw [hcount S, hcount Sᶜ, ← Finset.card_union_of_disjoint]
  · unfold circularTriadCount
    congr 1
    ext C
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ⟨hC3, hCt⟩
      rcases isCircularTriad_subset_left_or_right hT hS hCt with h | h
      · exact Or.inl ⟨hC3, hCt, h⟩
      · exact Or.inr ⟨hC3, hCt, h⟩
    · rintro (⟨hC3, hCt, _⟩ | ⟨hC3, hCt, _⟩) <;> exact ⟨hC3, hCt⟩
  · rw [Finset.disjoint_left]
    intro C h1 h2
    obtain ⟨hC3, _, hCS⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, hCSc⟩ := Finset.mem_filter.mp h2
    rw [Finset.mem_powersetCard] at hC3
    have hne : C.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne
    exact (Finset.mem_compl.mp (hCSc hx)) (hCS hx)

private lemma atomCount_zero (n : ℕ) : atomCount n 0 = 0 := by
  unfold atomCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro T _ ⟨hT, hirr, hn1, htri0⟩
  have hn0 : 0 < n := by omega
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
  obtain ⟨v, _, hvmin⟩ := Finset.exists_min_image Finset.univ (score T) hne
  by_cases hsv : score T v = 0
  · apply hirr
    refine ⟨{v}, Finset.singleton_nonempty v, ?_, fun i hi j _ => ?_⟩
    · intro heq
      have hcard : ({v} : Finset (Fin n)).card = n := by
        simpa using congr_arg Finset.card heq
      simp only [Finset.card_singleton] at hcard
      omega
    · rw [Finset.mem_singleton] at hi
      rw [hi]
      cases hTvj : T v j
      · rfl
      · exfalso
        have hmem : j ∈ Finset.univ.filter (fun k => T v k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTvj⟩
        have hpos : 0 < score T v := Finset.card_pos.mpr ⟨j, hmem⟩
        omega
  · have hpos : 0 < score T v := Nat.pos_of_ne_zero hsv
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    have hTvu : T v u = true := (Finset.mem_filter.mp hu).2
    have hvu : v ≠ u := fun heq => by subst heq; rw [hT.1] at hTvu; exact Bool.false_ne_true hTvu
    have hTuv : T u v = false := by
      have hne := hT.2 v u hvu
      rw [hTvu] at hne
      cases h : T u v <;> simp_all
    have hle : score T v ≤ score T u := hvmin u (Finset.mem_univ _)
    have hex_w : ∃ w, T u w = true ∧ T v w = false := by
      by_contra hno
      push Not at hno
      have hsub : Finset.univ.filter (fun w => T u w) ⊆
          (Finset.univ.filter (fun w => T v w)).erase u := by
        intro w hw
        have hTuw : T u w = true := (Finset.mem_filter.mp hw).2
        have hwu : w ≠ u := fun heq => by
          subst heq; rw [hT.1] at hTuw; exact Bool.false_ne_true hTuw
        have hTvw : T v w = true := by
          cases h : T v w
          · exact (hno w hTuw h).elim
          · rfl
        exact Finset.mem_erase.mpr ⟨hwu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTvw⟩⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hu] at hcard
      unfold score at hle hpos
      omega
    obtain ⟨w, hTuw, hTvw⟩ := hex_w
    have hwu : w ≠ u := fun heq => by subst heq; rw [hT.1] at hTuw; exact Bool.false_ne_true hTuw
    have hwv : w ≠ v := fun heq => by subst heq; rw [hTuv] at hTuw; exact Bool.false_ne_true hTuw
    have hTwv : T w v = true := by
      have hne := hT.2 v w hwv.symm
      rw [hTvw] at hne
      cases h : T w v <;> simp_all
    have hTwu : T w u = false := by
      have hne := hT.2 u w hwu.symm
      rw [hTuw] at hne
      cases h : T w u <;> simp_all
    let C : Finset (Fin n) := {v, u, w}
    have hC3 : C.card = 3 := by
      have h1 : u ∉ ({w} : Finset (Fin n)) := by simp [hwu.symm]
      have h2 : v ∉ ({u, w} : Finset (Fin n)) := by simp [hvu, hwv.symm]
      dsimp only [C]
      rw [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, Finset.card_singleton]
    have hCtriad : IsCircularTriad T C := by
      refine ⟨hC3, fun i hi => ?_⟩
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with hiv | hiu | hiw
      · rw [hiv]
        have : C.filter (fun j => T v j) = {u} := by
          ext j; simp only [C, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hj⟩
            · rw [hT.1] at hj; exact (Bool.false_ne_true hj).elim
            · rfl
            · rw [hTvw] at hj; exact (Bool.false_ne_true hj).elim
          · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hTvu⟩
        rw [this, Finset.card_singleton]
      · rw [hiu]
        have : C.filter (fun j => T u j) = {w} := by
          ext j; simp only [C, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hj⟩
            · rw [hTuv] at hj; exact (Bool.false_ne_true hj).elim
            · rw [hT.1] at hj; exact (Bool.false_ne_true hj).elim
            · rfl
          · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hTuw⟩
        rw [this, Finset.card_singleton]
      · rw [hiw]
        have : C.filter (fun j => T w j) = {v} := by
          ext j; simp only [C, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hj⟩
            · rfl
            · rw [hTwu] at hj; exact (Bool.false_ne_true hj).elim
            · rw [hT.1] at hj; exact (Bool.false_ne_true hj).elim
          · rintro rfl; exact ⟨Or.inl rfl, hTwv⟩
        rw [this, Finset.card_singleton]
    have hmem : C ∈ (Finset.univ.powersetCard 3).filter (IsCircularTriad T) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hC3⟩, hCtriad⟩
    have hpos_tri : 0 < circularTriadCount T := Finset.card_pos.mpr ⟨C, hmem⟩
    omega

private def glueTour {n : ℕ} (S : Finset (Fin n))
    (T₁ : Fin S.card → Fin S.card → Bool) (T₂ : Fin Sᶜ.card → Fin Sᶜ.card → Bool) :
    Fin n → Fin n → Bool :=
  let e₁ := S.orderIsoOfFin rfl
  let e₂ := Sᶜ.orderIsoOfFin rfl
  fun i j =>
    if hi : i ∈ S then
      if hj : j ∈ S then T₁ (e₁.symm ⟨i, hi⟩) (e₁.symm ⟨j, hj⟩) else false
    else
      if hj : j ∈ S then true
      else T₂ (e₂.symm ⟨i, Finset.mem_compl.mpr hi⟩) (e₂.symm ⟨j, Finset.mem_compl.mpr hj⟩)

private lemma isTournament_glueTour {n : ℕ} (S : Finset (Fin n))
    {T₁ : Fin S.card → Fin S.card → Bool} {T₂ : Fin Sᶜ.card → Fin Sᶜ.card → Bool}
    (h₁ : IsTournament T₁) (h₂ : IsTournament T₂) :
    IsTournament (glueTour S T₁ T₂) := by
  constructor
  · intro i
    dsimp only [glueTour]
    split_ifs with hi
    · exact h₁.1 _
    · exact h₂.1 _
  · intro i j hij
    dsimp only [glueTour]
    split_ifs with hi hj hj
    · exact h₁.2 _ _ (fun heq =>
        hij (congr_arg Subtype.val ((S.orderIsoOfFin rfl).symm.injective heq)))
    · simp
    · simp
    · exact h₂.2 _ _ (fun heq =>
        hij (congr_arg Subtype.val ((Sᶜ.orderIsoOfFin rfl).symm.injective heq)))

private lemma restrictTour_glueTour_left {n : ℕ} (S : Finset (Fin n))
    (T₁ : Fin S.card → Fin S.card → Bool) (T₂ : Fin Sᶜ.card → Fin Sᶜ.card → Bool) :
    restrictTour S (glueTour S T₁ T₂) = T₁ := by
  ext i j
  dsimp only [restrictTour, glueTour]
  split_ifs with hi hj hj
  · have h1 : (S.orderIsoOfFin rfl).symm ⟨(S.orderIsoOfFin rfl i).1, hi⟩ = i :=
      (S.orderIsoOfFin rfl).symm_apply_apply i
    have h2 : (S.orderIsoOfFin rfl).symm ⟨(S.orderIsoOfFin rfl j).1, hj⟩ = j :=
      (S.orderIsoOfFin rfl).symm_apply_apply j
    exact congr_arg₂ T₁ h1 h2
  · exact absurd (S.orderIsoOfFin rfl j).2 hj
  · exact absurd (S.orderIsoOfFin rfl i).2 hi
  · exact absurd (S.orderIsoOfFin rfl i).2 hi

private lemma restrictTour_glueTour_right {n : ℕ} (S : Finset (Fin n))
    (T₁ : Fin S.card → Fin S.card → Bool) (T₂ : Fin Sᶜ.card → Fin Sᶜ.card → Bool) :
    restrictTour Sᶜ (glueTour S T₁ T₂) = T₂ := by
  ext i j
  have hi_not : (Sᶜ.orderIsoOfFin rfl i).1 ∉ S := Finset.mem_compl.mp (Sᶜ.orderIsoOfFin rfl i).2
  have hj_not : (Sᶜ.orderIsoOfFin rfl j).1 ∉ S := Finset.mem_compl.mp (Sᶜ.orderIsoOfFin rfl j).2
  dsimp only [restrictTour, glueTour]
  rw [dite_eq_right_of_eq_false (eq_false hi_not), dite_eq_right_of_eq_false (eq_false hj_not)]
  exact congr_arg₂ T₂
    ((Sᶜ.orderIsoOfFin rfl).symm_apply_apply i)
    ((Sᶜ.orderIsoOfFin rfl).symm_apply_apply j)

private lemma glueTour_restrictTour {n : ℕ} {T : Fin n → Fin n → Bool} (hT : IsTournament T)
    {S : Finset (Fin n)} (hS : IsBottomCut T S) :
    glueTour S (restrictTour S T) (restrictTour Sᶜ T) = T := by
  ext i j
  dsimp only [glueTour, restrictTour]
  split_ifs with hi hj hj
  · simp
  · exact (hS.2 i hi j hj).symm
  · have hji : j ≠ i := fun heq => hi (heq ▸ hj)
    have hfalse := hS.2 j hj i hi
    have hne := hT.2 i j hji.symm
    rw [hfalse] at hne
    cases hTij : T i j <;> simp_all
  · simp

private lemma minBottomCut_glueTour {n : ℕ} (hn : 0 < n) {S : Finset (Fin n)} (hSne : S.Nonempty)
    {T₁ : Fin S.card → Fin S.card → Bool} {T₂ : Fin Sᶜ.card → Fin Sᶜ.card → Bool}
    (h₁ : IsTournament T₁) (h₂ : IsTournament T₂) (hirr : ¬ IsReducible T₁) :
    minBottomCut (glueTour S T₁ T₂) = S := by
  have hT := isTournament_glueTour S h₁ h₂
  have hScut : IsBottomCut (glueTour S T₁ T₂) S :=
    ⟨hSne, fun i hi j hj => by
      dsimp only [glueTour]
      simp only [hi, hj, ↓reduceDIte]⟩
  apply minBottomCut_eq_of_minimal hn hT hScut
  intro R hR
  rcases bottomCut_total hT hScut hR with hsub | hsub
  · exact hsub
  · by_cases heq : R = S
    · exact heq.symm.subset
    · exfalso
      apply hirr
      set e := S.orderIsoOfFin rfl
      let R' : Finset (Fin S.card) := Finset.univ.filter (fun i => (e i).1 ∈ R)
      have hR'ne : R'.Nonempty := by
        obtain ⟨x, hxR⟩ := hR.1
        exact ⟨e.symm ⟨x, hsub hxR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hxR⟩⟩
      have hR'lt : R' ≠ Finset.univ := by
        intro huniv
        apply heq
        apply Finset.Subset.antisymm hsub
        intro x hxS
        have hmem : e.symm ⟨x, hxS⟩ ∈ R' := huniv ▸ Finset.mem_univ _
        simpa [R'] using (Finset.mem_filter.mp hmem).2
      refine ⟨R', hR'ne, hR'lt, fun i hi j hj => ?_⟩
      have hiR : (e i).1 ∈ R := (Finset.mem_filter.mp hi).2
      have hjR : (e j).1 ∉ R := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h := hR.2 _ hiR _ hjR
      have hleft : restrictTour S (glueTour S T₁ T₂) i j = T₁ i j := by
        rw [restrictTour_glueTour_left]
      exact hleft.symm.trans h

/-! ### Part 3: Counting recurrence and EGF recurrence -/

private def irredCount (k c : ℕ) : ℕ :=
  if k = 1 then (if c = 0 then 1 else 0) else atomCount k c

private lemma irredCount_eq_card (k c : ℕ) (hk : 0 < k) :
    irredCount k c =
      (Finset.univ.filter (fun T : Fin k → Fin k → Bool =>
        IsTournament T ∧ ¬ IsReducible T ∧ circularTriadCount T = c)).card := by
  by_cases hk1 : k = 1
  · subst hk1
    simp only [irredCount, ↓reduceIte]
    have hT0 : IsTournament (fun _ _ : Fin 1 => false) :=
      ⟨fun _ => rfl, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
    have hirr0 : ¬ IsReducible (fun _ _ : Fin 1 => false) := by
      rintro ⟨S, hne, hlt, _⟩
      apply hlt
      ext i
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨j, hj⟩ := hne
      exact Subsingleton.elim j i ▸ hj
    have htri0 : circularTriadCount (fun _ _ : Fin 1 => false) = 0 := by
      unfold circularTriadCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro C hC
      rw [Finset.mem_powersetCard] at hC
      have hle : C.card ≤ 1 := by simpa using Finset.card_le_univ C
      omega
    have huniq : ∀ T : Fin 1 → Fin 1 → Bool, IsTournament T → T = fun _ _ => false := by
      intro T hT; ext i j; rw [Subsingleton.elim j i]; exact hT.1 i
    split_ifs with hc0
    · subst hc0
      have hset : Finset.univ.filter (fun T : Fin 1 → Fin 1 → Bool =>
          IsTournament T ∧ ¬ IsReducible T ∧ circularTriadCount T = 0) =
          {fun _ _ => false} := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro ⟨hT, _, _⟩; exact huniq T hT
        · rintro rfl; exact ⟨hT0, hirr0, htri0⟩
      rw [hset, Finset.card_singleton]
    · symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro T _ ⟨hT, _, htri⟩
      rw [huniq T hT, htri0] at htri
      exact hc0 htri.symm
  · have h1lt : 1 < k := by omega
    simp only [irredCount, hk1, ↓reduceIte, atomCount]
    congr 1
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1lt]

private lemma tournamentCount_zero (d : ℕ) :
    tournamentCount 0 d = if d = 0 then 1 else 0 := by
  unfold tournamentCount
  have hT0 : IsTournament (fun _ _ : Fin 0 => false) :=
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have htri0 : circularTriadCount (fun _ _ : Fin 0 => false) = 0 := by
    unfold circularTriadCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro C hC
    rw [Finset.mem_powersetCard] at hC
    have hle : C.card ≤ 0 := by simpa using Finset.card_le_univ C
    omega
  split_ifs with hd0
  · subst hd0
    have hset : Finset.univ.filter (fun T : Fin 0 → Fin 0 → Bool =>
        IsTournament T ∧ circularTriadCount T = 0) = {fun _ _ => false} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · rintro rfl; exact ⟨hT0, htri0⟩
    rw [hset, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro T _ ⟨_, htri⟩
    have hTeq : T = fun _ _ => false := by ext i; exact Fin.elim0 i
    rw [hTeq, htri0] at htri
    exact hd0 htri.symm

private lemma tournamentCount_decomp (n d : ℕ) (hn : 0 < n) :
    tournamentCount n d =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
        ∑ c ∈ Finset.range (d + 1), irredCount S.card c * tournamentCount (n - S.card) (d - c) := by
  have hpart : tournamentCount n d =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter Finset.Nonempty,
        (Finset.univ.filter (fun T : Fin n → Fin n → Bool =>
          IsTournament T ∧ circularTriadCount T = d ∧ minBottomCut T = S)).card := by
    unfold tournamentCount
    symm
    rw [← Finset.card_biUnion]
    · congr 1
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨_, _, hT, htri, _⟩; exact ⟨hT, htri⟩
      · intro ⟨hT, htri⟩
        exact ⟨minBottomCut T, (minBottomCut_spec hn hT).1.1, hT, htri, rfl⟩
    · intro S₁ _ S₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro T h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2)
  rw [hpart]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSne : S.Nonempty := (Finset.mem_filter.mp hS).2
  have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
  have hSc_card : Sᶜ.card = n - S.card := by simp [Finset.card_compl]
  have hpart_c : (Finset.univ.filter (fun T : Fin n → Fin n → Bool =>
        IsTournament T ∧ circularTriadCount T = d ∧ minBottomCut T = S)).card =
      ∑ c ∈ Finset.range (d + 1),
        (Finset.univ.filter (fun T : Fin n → Fin n → Bool =>
          IsTournament T ∧ circularTriadCount T = d ∧ minBottomCut T = S ∧
            circularTriadCount (restrictTour S T) = c)).card := by
    symm
    rw [← Finset.card_biUnion]
    · congr 1
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range]
      constructor
      · rintro ⟨_, _, hT, htri, hmin, _⟩; exact ⟨hT, htri, hmin⟩
      · intro ⟨hT, htri, hmin⟩
        have hcut : IsBottomCut T S := hmin ▸ (minBottomCut_spec hn hT).1
        have hadd := circularTriadCount_restrictTour_add hT hcut
        exact ⟨circularTriadCount (restrictTour S T), by omega, hT, htri, hmin, rfl⟩
    · intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro T h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2.2)
  rw [hpart_c]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc_le : c ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hc)
  rw [irredCount_eq_card S.card c hSpos]
  have htour_card : tournamentCount (n - S.card) (d - c) =
      (Finset.univ.filter (fun T₂ : Fin Sᶜ.card → Fin Sᶜ.card → Bool =>
        IsTournament T₂ ∧ circularTriadCount T₂ = d - c)).card := by
    rw [← hSc_card]; rfl
  rw [htour_card, ← Finset.card_product]
  refine card_filter_eq_of_bij (fun T => (restrictTour S T, restrictTour Sᶜ T)) ?_ ?_ ?_
  · intro T hT_mem
    obtain ⟨hT, htri, hmin, hc_eq⟩ := (Finset.mem_filter.mp hT_mem).2
    have hcut : IsBottomCut T S := hmin ▸ (minBottomCut_spec hn hT).1
    have hirr : ¬ IsReducible (restrictTour S T) :=
      hmin ▸ not_isReducible_restrictTour_minBottomCut hn hT
    have hadd := circularTriadCount_restrictTour_add hT hcut
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isTournament_restrictTour S hT, hirr, hc_eq⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, isTournament_restrictTour Sᶜ hT, by
        dsimp only; omega⟩⟩
  · intro T₁ h₁ T₂ h₂ heq
    obtain ⟨hT₁, _, hmin₁, _⟩ := (Finset.mem_filter.mp h₁).2
    obtain ⟨hT₂, _, hmin₂, _⟩ := (Finset.mem_filter.mp h₂).2
    have hcut₁ : IsBottomCut T₁ S := hmin₁ ▸ (minBottomCut_spec hn hT₁).1
    have hcut₂ : IsBottomCut T₂ S := hmin₂ ▸ (minBottomCut_spec hn hT₂).1
    have heq₁ : restrictTour S T₁ = restrictTour S T₂ := congr_arg Prod.fst heq
    have heq₂ : restrictTour Sᶜ T₁ = restrictTour Sᶜ T₂ := congr_arg Prod.snd heq
    rw [← glueTour_restrictTour hT₁ hcut₁, ← glueTour_restrictTour hT₂ hcut₂, heq₁, heq₂]
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    obtain ⟨hT₁, hirr₁, hc₁⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨hT₂, hc₂⟩ := (Finset.mem_filter.mp h2).2
    let T := glueTour S p.1 p.2
    have hT := isTournament_glueTour S hT₁ hT₂
    have hmin := minBottomCut_glueTour hn hSne hT₁ hT₂ hirr₁
    have hcut : IsBottomCut T S := hmin ▸ (minBottomCut_spec hn hT).1
    have hr1 : restrictTour S T = p.1 := restrictTour_glueTour_left S p.1 p.2
    have hr2 : restrictTour Sᶜ T = p.2 := restrictTour_glueTour_right S p.1 p.2
    have hadd := circularTriadCount_restrictTour_add hT hcut
    refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT,
      by rw [hadd, hr1, hr2, hc₁, hc₂]; omega,
      hmin, by rw [hr1, hc₁]⟩, Prod.ext hr1 hr2⟩

private lemma sum_finset_fin_eq_powerset_range (n : ℕ) (f : ℕ → ℕ) :
    ∑ S : Finset (Fin n), f S.card = ∑ S ∈ (Finset.range n).powerset, f S.card := by
  refine Finset.sum_bij (fun S _ => S.image Fin.val) ?_ ?_ ?_ ?_
  · intro S _
    rw [Finset.mem_powerset]
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr i.2
  · intro S₁ _ S₂ _ heq
    ext i
    have hmem : i.1 ∈ S₁.image Fin.val ↔ i.1 ∈ S₂.image Fin.val := by rw [heq]
    simpa [Fin.val_injective.mem_finset_image] using hmem
  · intro T hT
    rw [Finset.mem_powerset] at hT
    refine ⟨Finset.univ.filter (fun i : Fin n => i.1 ∈ T), Finset.mem_univ _, ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx; exact ⟨⟨x, Finset.mem_range.mp (hT hx)⟩, hx, rfl⟩
  · intro S _
    rw [Finset.card_image_of_injective _ Fin.val_injective]

private lemma irredCount_zero_card (c : ℕ) : irredCount 0 c = 0 := by
  simp only [irredCount, zero_ne_one, ↓reduceIte, atomCount]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro T _ ⟨_, _, h1lt, _⟩
  omega

private lemma tournamentCount_conv (n d : ℕ) :
    tournamentCount n d =
      (if n = 0 ∧ d = 0 then 1 else 0) +
      ∑ c ∈ Finset.range (d + 1),
        ∑ S ∈ (Finset.range n).powerset,
          irredCount S.card c * tournamentCount (n - S.card) (d - c) := by
  by_cases hn : n = 0
  · subst hn
    rw [tournamentCount_zero]
    have hsum0 : ∑ c ∈ Finset.range (d + 1),
        ∑ S ∈ (Finset.range 0).powerset,
          irredCount S.card c * tournamentCount (0 - S.card) (d - c) = 0 := by
      apply Finset.sum_eq_zero
      intro c _
      simp [irredCount_zero_card]
    rw [hsum0, add_zero]
    simp
  · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
    have hif : (if n = 0 ∧ d = 0 then 1 else 0) = 0 := by simp [hn]
    rw [hif, zero_add, tournamentCount_decomp n d hn0]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← sum_finset_fin_eq_powerset_range n
      (fun k => irredCount k c * tournamentCount (n - k) (d - c))]
    refine Finset.sum_subset (Finset.filter_subset Finset.Nonempty Finset.univ) ?_
    intro S _ hSnot
    have hSempty : S = ∅ := by
      by_contra hne
      exact hSnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr hne⟩)
    rw [hSempty, Finset.card_empty, irredCount_zero_card, zero_mul]

private noncomputable def tourEGF (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (tournamentCount n d : ℚ) / n.factorial

private lemma irredEGF_zero :
    PowerSeries.mk (fun n => (irredCount n 0 : ℚ) / n.factorial) = PowerSeries.X := by
  ext n
  simp only [PowerSeries.coeff_mk, PowerSeries.coeff_X]
  by_cases hn : n = 1
  · subst hn; simp [irredCount]
  · simp [irredCount, hn, atomCount_zero]

private lemma irredEGF_pos {c : ℕ} (hc : 0 < c) :
    PowerSeries.mk (fun n => (irredCount n c : ℚ) / n.factorial) = atomicGenerator c := by
  ext n
  simp only [PowerSeries.coeff_mk, atomicGenerator]
  by_cases hn : n = 1
  · subst hn
    have hc0 : c ≠ 0 := by omega
    have hatom1 : atomCount 1 c = 0 := by
      unfold atomCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro _ _ ⟨_, _, h, _⟩; omega
    simp [irredCount, hc0, hatom1]
  · simp [irredCount, hn]

private lemma one_sub_X_mul_inv :
    (1 - PowerSeries.X : PowerSeries ℚ) * (1 - PowerSeries.X)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel (1 - PowerSeries.X) (by simp)

private lemma tourEGF_zero :
    tourEGF 0 = (1 - PowerSeries.X)⁻¹ := by
  have hconv : tourEGF 0 = 1 + PowerSeries.X * tourEGF 0 := by
    have h1 : PowerSeries.mk (fun n => ((if n = 0 then 1 else 0 : ℕ) : ℚ) / n.factorial) =
        (1 : PowerSeries ℚ) := by
      ext n; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
      split_ifs with h0
      · subst h0; simp
      · simp
    have h2 : PowerSeries.mk (fun n =>
        ((∑ S ∈ (Finset.range n).powerset,
          irredCount S.card 0 * tournamentCount (n - S.card) 0 : ℕ) : ℚ) / n.factorial) =
        PowerSeries.X * tourEGF 0 := by
      rw [← irredEGF_zero]
      exact egf_mul (fun k => irredCount k 0) (fun k => tournamentCount k 0) _ (fun _ => rfl)
    rw [← h1, ← h2]
    exact egf_add _ _ _ (fun n => by
      have := tournamentCount_conv n 0
      simpa using this)
  have hmul : (1 - PowerSeries.X) * tourEGF 0 = 1 := by
    linear_combination hconv
  calc tourEGF 0 = 1 * tourEGF 0 := (one_mul _).symm
    _ = ((1 - PowerSeries.X)⁻¹ * (1 - PowerSeries.X)) * tourEGF 0 := by
        rw [mul_comm (1 - PowerSeries.X)⁻¹, one_sub_X_mul_inv]
    _ = (1 - PowerSeries.X)⁻¹ * ((1 - PowerSeries.X) * tourEGF 0) := mul_assoc _ _ _
    _ = (1 - PowerSeries.X)⁻¹ := by rw [hmul, mul_one]

private lemma egf_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℕ) :
    PowerSeries.mk (fun n => ((∑ i ∈ s, f i n : ℕ) : ℚ) / n.factorial) =
      ∑ i ∈ s, PowerSeries.mk (fun n => (f i n : ℚ) / n.factorial) := by
  ext n
  simp only [map_sum, PowerSeries.coeff_mk, Nat.cast_sum, Finset.sum_div]

private lemma tourEGF_succ (d : ℕ) :
    tourEGF (d + 1) = (1 - PowerSeries.X)⁻¹ *
      ∑ c ∈ Finset.Icc 1 (d + 1), atomicGenerator c * tourEGF (d + 1 - c) := by
  have hsum : tourEGF (d + 1) =
      ∑ c ∈ Finset.range (d + 2),
        PowerSeries.mk (fun n => (irredCount n c : ℚ) / n.factorial) *
          tourEGF (d + 1 - c) := by
    have hc : ∀ n, tournamentCount n (d + 1) =
        ∑ c ∈ Finset.range (d + 2),
          ∑ S ∈ (Finset.range n).powerset,
            irredCount S.card c * tournamentCount (n - S.card) (d + 1 - c) := by
      intro n
      have h := tournamentCount_conv n (d + 1)
      simpa using h
    have hmk : tourEGF (d + 1) =
        PowerSeries.mk (fun n => ((∑ c ∈ Finset.range (d + 2),
          ∑ S ∈ (Finset.range n).powerset,
            irredCount S.card c * tournamentCount (n - S.card) (d + 1 - c) : ℕ) : ℚ) /
          n.factorial) := by
      unfold tourEGF; congr 1; ext n; rw [hc n]
    rw [hmk, egf_finset_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact egf_mul (fun k => irredCount k c) (fun k => tournamentCount k (d + 1 - c)) _
      (fun _ => rfl)
  have hsplit : ∑ c ∈ Finset.range (d + 2),
        PowerSeries.mk (fun n => (irredCount n c : ℚ) / n.factorial) *
          tourEGF (d + 1 - c) =
      PowerSeries.X * tourEGF (d + 1) +
      ∑ c ∈ Finset.Icc 1 (d + 1), atomicGenerator c * tourEGF (d + 1 - c) := by
    have hrange : Finset.range (d + 2) = insert 0 (Finset.Icc 1 (d + 1)) := by
      ext c; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp), irredEGF_zero, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [irredEGF_pos (Finset.mem_Icc.mp hc).1]
  have hmul : (1 - PowerSeries.X) * tourEGF (d + 1) =
      ∑ c ∈ Finset.Icc 1 (d + 1), atomicGenerator c * tourEGF (d + 1 - c) := by
    rw [hsplit] at hsum
    linear_combination hsum
  calc tourEGF (d + 1) = 1 * tourEGF (d + 1) := (one_mul _).symm
    _ = ((1 - PowerSeries.X)⁻¹ * (1 - PowerSeries.X)) * tourEGF (d + 1) := by
        rw [mul_comm (1 - PowerSeries.X)⁻¹, one_sub_X_mul_inv]
    _ = (1 - PowerSeries.X)⁻¹ * ((1 - PowerSeries.X) * tourEGF (d + 1)) := mul_assoc _ _ _
    _ = (1 - PowerSeries.X)⁻¹ *
          ∑ c ∈ Finset.Icc 1 (d + 1), atomicGenerator c * tourEGF (d + 1 - c) := by rw [hmul]

/-! ### Part 4: Compositions, multinomial list counts, and `tournament_egf` -/

private def comps : (d : ℕ) → Finset (List ℕ)
  | 0 => {[]}
  | d + 1 =>
    (Finset.Icc 1 (d + 1)).attach.biUnion fun c =>
      have : d + 1 - c.1 < d + 1 := by
        have := (Finset.mem_Icc.mp c.2).1
        omega
      (comps (d + 1 - c.1)).image (c.1 :: ·)
termination_by d => d

private lemma mem_comps_iff : ∀ d L, L ∈ comps d ↔ (∀ a ∈ L, 0 < a) ∧ L.sum = d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero =>
      intro L
      simp only [comps, Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨fun _ h => by simp at h, rfl⟩
      · rintro ⟨hpos, hsum⟩
        cases L with
        | nil => rfl
        | cons a tl =>
          have ha : 0 < a := hpos a (List.mem_cons_self ..)
          simp only [List.sum_cons] at hsum
          omega
    | succ d =>
      intro L
      conv_lhs => rw [comps]
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨c, _, hL⟩
        obtain ⟨L', hL', rfl⟩ := Finset.mem_image.mp hL
        have hc1 : 1 ≤ c.1 := (Finset.mem_Icc.mp c.2).1
        have hcd : c.1 ≤ d + 1 := (Finset.mem_Icc.mp c.2).2
        have hlt : d + 1 - c.1 < d + 1 := by omega
        obtain ⟨hpos', hsum'⟩ := (ih (d + 1 - c.1) hlt L').mp hL'
        refine ⟨fun a ha => ?_, by simp only [List.sum_cons]; omega⟩
        rcases List.mem_cons.mp ha with rfl | hmem
        · omega
        · exact hpos' a hmem
      · rintro ⟨hpos, hsum⟩
        cases L with
        | nil => simp at hsum
        | cons c L' =>
          have hc1 : 1 ≤ c := hpos c (List.mem_cons_self ..)
          simp only [List.sum_cons] at hsum
          have hcd : c ≤ d + 1 := by omega
          have hlt : d + 1 - c < d + 1 := by omega
          refine ⟨⟨c, Finset.mem_Icc.mpr ⟨hc1, hcd⟩⟩, Finset.mem_attach _ _,
            Finset.mem_image.mpr ⟨L', ?_, rfl⟩⟩
          exact (ih (d + 1 - c) hlt L').mpr
            ⟨fun a ha => hpos a (List.mem_cons_of_mem c ha), by omega⟩

private lemma tourEGF_eq_sum_comps (d : ℕ) :
    tourEGF d = ∑ L ∈ comps d,
      (1 - PowerSeries.X)⁻¹ ^ (1 + L.length) * (L.map atomicGenerator).prod := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero =>
      rw [tourEGF_zero]
      conv_rhs => rw [comps]
      simp
    | succ d =>
      rw [tourEGF_succ]
      conv_rhs => rw [comps]
      rw [Finset.sum_biUnion]
      · rw [Finset.mul_sum, ← Finset.sum_attach (Finset.Icc 1 (d + 1))]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hc1 : 1 ≤ c.1 := (Finset.mem_Icc.mp c.2).1
        have hlt : d + 1 - c.1 < d + 1 := by omega
        rw [ih (d + 1 - c.1) hlt, Finset.mul_sum, Finset.mul_sum,
          Finset.sum_image (fun L₁ _ L₂ _ h => (List.cons.inj h).2)]
        refine Finset.sum_congr rfl fun L _ => ?_
        simp only [List.length_cons, List.map_cons, List.prod_cons]
        have hexp : 1 + (L.length + 1) = (1 + L.length) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      · intro c₁ _ c₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro L h1 h2
        obtain ⟨L₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨L₂, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (Subtype.ext (List.cons.inj heq).1.symm)

private def listsOfMultiset : (M : Multiset ℕ) → Finset (List ℕ)
  | M =>
    if M = 0 then {[]}
    else M.toFinset.attach.biUnion fun a =>
      have : (M.erase a.1).card < M.card :=
        Multiset.card_erase_lt_of_mem (Multiset.mem_toFinset.mp a.2)
      (listsOfMultiset (M.erase a.1)).image (a.1 :: ·)
termination_by M => M.card

private lemma listsOfMultiset_spec :
    ∀ M : Multiset ℕ,
      (∀ L, L ∈ listsOfMultiset M ↔ (L : Multiset ℕ) = M) ∧
      (listsOfMultiset M).card * (∏ i ∈ M.toFinset, (M.count i).factorial) = M.card.factorial := by
  intro M
  induction hcard : M.card using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    by_cases h0 : M = 0
    · subst h0
      subst hcard
      constructor
      · intro L
        conv_lhs => rw [listsOfMultiset]
        simp only [↓reduceIte, Finset.mem_singleton]
        constructor
        · rintro rfl; rfl
        · intro hM
          exact List.eq_nil_of_length_eq_zero (by simpa using congr_arg Multiset.card hM)
      · conv_lhs => rw [listsOfMultiset]
        simp
    · have hih : ∀ a : {x // x ∈ M.toFinset},
          (∀ L, L ∈ listsOfMultiset (M.erase a.1) ↔ (L : Multiset ℕ) = M.erase a.1) ∧
          (listsOfMultiset (M.erase a.1)).card *
            (∏ i ∈ (M.erase a.1).toFinset, ((M.erase a.1).count i).factorial) =
            (M.erase a.1).card.factorial := by
        intro a
        have ha : a.1 ∈ M := Multiset.mem_toFinset.mp a.2
        have hlt : (M.erase a.1).card < n := by
          rw [← hcard]; exact Multiset.card_erase_lt_of_mem ha
        exact ih (M.erase a.1).card hlt (M.erase a.1) rfl
      constructor
      · intro L
        conv_lhs => rw [listsOfMultiset]
        simp only [h0, ↓reduceIte, Finset.mem_biUnion]
        constructor
        · rintro ⟨a, _, hL⟩
          obtain ⟨L', hL', rfl⟩ := Finset.mem_image.mp hL
          have hM' := ((hih a).1 L').mp hL'
          have ha : a.1 ∈ M := Multiset.mem_toFinset.mp a.2
          change a.1 ::ₘ (L' : Multiset ℕ) = M
          rw [hM', Multiset.cons_erase ha]
        · intro hLM
          cases L with
          | nil =>
            exact (h0 hLM.symm).elim
          | cons a L' =>
            have haM : a ∈ M := hLM ▸ Multiset.mem_coe.mpr (List.mem_cons_self ..)
            have haFin : a ∈ M.toFinset := Multiset.mem_toFinset.mpr haM
            refine ⟨⟨a, haFin⟩, Finset.mem_attach _ _, Finset.mem_image.mpr ⟨L', ?_, rfl⟩⟩
            apply ((hih ⟨a, haFin⟩).1 L').mpr
            have h1 : (L' : Multiset ℕ) = (a ::ₘ (L' : Multiset ℕ)).erase a :=
              (Multiset.erase_cons_head a _).symm
            change (a ::ₘ (L' : Multiset ℕ)) = M at hLM
            rwa [hLM] at h1
      · conv_lhs => rw [listsOfMultiset]
        simp only [h0, ↓reduceIte]
        rw [Finset.card_biUnion]
        · rw [Finset.sum_mul]
          have hterm : ∀ a ∈ M.toFinset.attach,
              ((listsOfMultiset (M.erase a.1)).image (a.1 :: ·)).card *
                (∏ i ∈ M.toFinset, (M.count i).factorial) =
                M.count a.1 * (M.card - 1).factorial := by
            intro a _
            have ha : a.1 ∈ M := Multiset.mem_toFinset.mp a.2
            have hcnt_pos : 0 < M.count a.1 := Multiset.count_pos.mpr ha
            rw [Finset.card_image_of_injective _ (fun L₁ L₂ h => (List.cons.inj h).2)]
            have hprod_eq : ∏ i ∈ M.toFinset, (M.count i).factorial =
                M.count a.1 *
                  ∏ i ∈ (M.erase a.1).toFinset, ((M.erase a.1).count i).factorial := by
              have h1 : ∏ i ∈ M.toFinset, (M.count i).factorial =
                  (M.count a.1).factorial *
                    ∏ i ∈ M.toFinset.erase a.1, (M.count i).factorial :=
                (Finset.mul_prod_erase M.toFinset (fun i => (M.count i).factorial) a.2).symm
              have hfac : (M.count a.1).factorial = M.count a.1 * (M.count a.1 - 1).factorial := by
                cases hc : M.count a.1 with
                | zero => omega
                | succ k => simp [Nat.factorial_succ]
              have h2 : ∏ i ∈ (M.erase a.1).toFinset, ((M.erase a.1).count i).factorial =
                  (M.count a.1 - 1).factorial *
                    ∏ i ∈ M.toFinset.erase a.1, (M.count i).factorial := by
                have hsub : (M.erase a.1).toFinset ⊆ M.toFinset := fun i hi =>
                  Multiset.mem_toFinset.mpr
                    (Multiset.mem_of_mem_erase (Multiset.mem_toFinset.mp hi))
                have hother : ∀ i ∈ M.toFinset.erase a.1,
                    (M.erase a.1).count i = M.count i := fun i hi =>
                  Multiset.count_erase_of_ne (Finset.ne_of_mem_erase hi) M
                by_cases hmem' : a.1 ∈ (M.erase a.1).toFinset
                · have heq_set : (M.erase a.1).toFinset = M.toFinset := by
                    apply Finset.Subset.antisymm hsub
                    intro i hi
                    by_cases hia : i = a.1
                    · exact hia ▸ hmem'
                    · rw [Multiset.mem_toFinset] at hi ⊢
                      exact (Multiset.mem_erase_of_ne hia).mpr hi
                  rw [heq_set, ← Finset.mul_prod_erase M.toFinset _ a.2,
                    Multiset.count_erase_self]
                  congr 1
                  exact Finset.prod_congr rfl fun i hi => by rw [hother i hi]
                · have hcnt1 : M.count a.1 = 1 := by
                    have h0' : (M.erase a.1).count a.1 = 0 :=
                      Multiset.count_eq_zero.mpr (fun h => hmem' (Multiset.mem_toFinset.mpr h))
                    rw [Multiset.count_erase_self] at h0'
                    omega
                  have heq_set : (M.erase a.1).toFinset = M.toFinset.erase a.1 := by
                    ext i
                    simp only [Multiset.mem_toFinset, Finset.mem_erase]
                    constructor
                    · intro hi
                      have hne : i ≠ a.1 := fun h => hmem' (Multiset.mem_toFinset.mpr (h ▸ hi))
                      exact ⟨hne, Multiset.mem_of_mem_erase hi⟩
                    · rintro ⟨hne, hi⟩
                      exact (Multiset.mem_erase_of_ne hne).mpr hi
                  rw [heq_set, hcnt1]
                  simp only [Nat.sub_self, Nat.factorial_zero, one_mul]
                  exact Finset.prod_congr rfl fun i hi => by rw [hother i hi]
              rw [h1, hfac, h2]
              ring
            rw [hprod_eq]
            have hih_eq := (hih a).2
            rw [Multiset.card_erase_of_mem ha] at hih_eq
            calc (listsOfMultiset (M.erase a.1)).card *
                  (M.count a.1 *
                    ∏ i ∈ (M.erase a.1).toFinset, ((M.erase a.1).count i).factorial)
                = M.count a.1 * ((listsOfMultiset (M.erase a.1)).card *
                    ∏ i ∈ (M.erase a.1).toFinset, ((M.erase a.1).count i).factorial) := by ring
              _ = M.count a.1 * (M.card - 1).factorial := by rw [hih_eq]; rfl
          have hsum_cnt : ∑ a ∈ M.toFinset.attach, M.count a.1 = M.card := by
            rw [Finset.sum_attach M.toFinset (fun i => M.count i), Multiset.toFinset_sum_count_eq]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum_cnt, ← hcard]
          have hpos : 0 < M.card := Multiset.card_pos.mpr h0
          cases hMcard : M.card with
          | zero => omega
          | succ k => simp [Nat.factorial_succ]
        · intro a₁ _ a₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro L h1 h2
          obtain ⟨L₁, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨L₂, _, heq⟩ := Finset.mem_image.mp h2
          exact hne (Subtype.ext (List.cons.inj heq).1.symm)

/-- **Theorem 10**: the exponential generating function
`G_d(x) = ∑_n g_d(n) xⁿ / n!` of tournaments with `d`
circular triads is
`∑_{r ∈ P_d} r!/(r₁! ⋯ r_d!) (1 - x)^{-(1+r)}
  ∏_{i=1}^d A_i(x)^{r_i}`, the sum over partitions of `d`
with multiplicities `r_i` and size `r`. Stated for every
`d` (at `d = 0` both sides are `1/(1 - x)`), with the
`n = 0` coefficient `g_d(0)` included.

Source: Ian R. Harris and Ryan P. A. McShane, "Counting
Tournaments with a Specified Number of Circular
Triads", Journal of Integer Sequences 27 (2024), Article 24.8.7, Theorem 10
(`jis-2024-24.8.7-thm-10`). -/
theorem tournament_egf (d : ℕ) :
    PowerSeries.mk (fun n => (tournamentCount n d : ℚ) / n.factorial) =
      ∑ p : Nat.Partition d,
        ((p.parts.card.factorial : ℚ) /
            ∏ i ∈ p.parts.toFinset, ((p.parts.count i).factorial : ℚ)) •
          ((1 - PowerSeries.X)⁻¹ ^ (1 + p.parts.card) *
            (p.parts.map atomicGenerator).prod) := by
  change tourEGF d = _
  rw [tourEGF_eq_sum_comps]
  have hpart : comps d =
      (Finset.univ : Finset (Nat.Partition d)).biUnion (fun p => listsOfMultiset p.parts) := by
    ext L
    simp only [mem_comps_iff, Finset.mem_biUnion, Finset.mem_univ, true_and,
      (listsOfMultiset_spec _).1]
    constructor
    · rintro ⟨hpos, hsum⟩
      exact ⟨⟨(L : Multiset ℕ), fun {a} ha => hpos a (Multiset.mem_coe.mp ha),
        by simpa using hsum⟩, rfl⟩
    · rintro ⟨p, hL⟩
      refine ⟨fun a ha => p.parts_pos (hL ▸ Multiset.mem_coe.mpr ha), ?_⟩
      have := p.parts_sum
      rw [← hL, Multiset.sum_coe] at this
      exact this
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun p _ => ?_
    have hconst : ∀ L ∈ listsOfMultiset p.parts,
        (1 - PowerSeries.X)⁻¹ ^ (1 + L.length) * (L.map atomicGenerator).prod =
        (1 - PowerSeries.X)⁻¹ ^ (1 + p.parts.card) * (p.parts.map atomicGenerator).prod := by
      intro L hL
      have hM : (L : Multiset ℕ) = p.parts := ((listsOfMultiset_spec p.parts).1 L).mp hL
      have hlen : L.length = p.parts.card := by rw [← hM, Multiset.coe_card]
      have hprod : (L.map atomicGenerator).prod = (p.parts.map atomicGenerator).prod := by
        rw [← hM, Multiset.map_coe, Multiset.prod_coe]
      rw [hlen, hprod]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ]
    congr 1
    have hcard := (listsOfMultiset_spec p.parts).2
    have hden_ne : (∏ i ∈ p.parts.toFinset, ((p.parts.count i).factorial : ℚ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [eq_div_iff hden_ne]
    have hcast : ((listsOfMultiset p.parts).card : ℚ) *
        (∏ i ∈ p.parts.toFinset, ((p.parts.count i).factorial : ℚ)) =
        (p.parts.card.factorial : ℚ) := by
      rw [← Nat.cast_prod, ← Nat.cast_mul, hcard]
    exact hcast
  · intro p₁ _ p₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro L h1 h2
    have hM1 : (L : Multiset ℕ) = p₁.parts := ((listsOfMultiset_spec p₁.parts).1 L).mp h1
    have hM2 : (L : Multiset ℕ) = p₂.parts := ((listsOfMultiset_spec p₂.parts).1 L).mp h2
    exact hne (Nat.Partition.ext (hM1.symm.trans hM2))

end MathlibExt.GraphTheory.TournamentScoreSequenceWanted
