/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitOpenShopReleaseLateJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.FinRange

/-!
# OPEN SHOP `O|p_ij=1;r_i|ΣU_i` belongs to NP

A certificate lists one row per job. A nonempty row gives the start times in machine order,
all between the release date (inclusive) and the due date (exclusive). An empty row defers a job;
there may be at most `K` such rows. This avoids needing a bound on the start times of late jobs.
We can put all deferred operations after the recorded ones and all releases by adding the job
and machine indices to a common offset.

The verifier pairs jobs with rows and compares each pair of nonempty rows machine by machine.
It never enumerates the interval between two binary dates or even the machines of an empty shop.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopReleaseLateJobs

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan (Prec)

private abbrev Job := List ℕ × ℕ × ℕ
private abbrev Rows (i : UnitOpenShopReleaseLateJobsInstance) := Fin i.2.1.length → List ℕ

/-- The processing times describe one unit operation per machine. Unless deferred, the job
runs at distinct times inside its window. -/
private abbrev Valid (m : ℕ) (p : Job) (s : List ℕ) : Prop :=
  (p.1.length = m ∧ ∀ a ∈ p.1, a = 1) ∧
    (s = [] ∨ (s.length = m ∧ s.Nodup ∧ ∀ t ∈ s, p.2.1 ≤ t ∧ t < p.2.2))

/-- Recorded jobs do not use the same machine simultaneously. -/
private abbrev Apart (s t : List ℕ) : Prop :=
  s = [] ∨ t = [] ∨ (s.length = t.length ∧ ∀ p ∈ s.zip t, p.1 ≠ p.2)

private def Good (i : UnitOpenShopReleaseLateJobsInstance) (R : Rows i) : Prop :=
  0 < i.1 ∧ (∀ j, Valid i.1 (i.2.1.get j) (R j)) ∧
    (List.ofFn R).Pairwise Apart ∧ (List.ofFn R).countP List.isEmpty ≤ i.2.2

private theorem asFunction {α : Type} {s : List α} {m : ℕ} (h : s.length = m) :
    ∃ f : Fin m → α, s = List.ofFn f := by
  subst m
  exact ⟨s.get, (List.ofFn_get s).symm⟩

private theorem zip_functions {α β : Type} {n : ℕ} (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn fun k => (f k, g k) := by
  apply List.ext_getElem <;> simp

/-- Fill empty rows starting at the common offset `B`. For the other rows, recover the
machine-indexed times, all strictly below `B`. -/
private theorem fill {i : UnitOpenShopReleaseLateJobsInstance} {R : Rows i} (h : Good i R)
    (B : ℕ) (hr : ∀ j, releaseDate i j ≤ B) (hd : ∀ j, dueDate i j ≤ B)
    (j : Fin i.2.1.length) :
    ∃ f : Fin i.1 → ℕ, Function.Injective f ∧ (∀ k, releaseDate i j ≤ f k) ∧
      (R j = [] → ∀ k, f k = B + j.val + k.val) ∧
      (R j ≠ [] → R j = List.ofFn f ∧ ∀ k, f k < dueDate i j ∧ f k < B) := by
  rcases (h.2.1 j).2 with he | ⟨hl, hn, ht⟩
  · refine ⟨fun k => B + j.val + k.val, fun a b hab => Fin.ext (Nat.add_left_cancel hab),
      fun k => (hr j).trans (by dsimp; omega), fun _ _ => rfl, fun hne => (hne he).elim⟩
  · obtain ⟨f, hf⟩ := asFunction hl
    rw [hf] at hn ht
    have hw (k) : releaseDate i j ≤ f k ∧ f k < dueDate i j :=
      ht _ (List.mem_ofFn.mpr ⟨k, rfl⟩)
    have hne := List.length_pos_iff.mp (hl.symm ▸ h.1 : 0 < (R j).length)
    exact ⟨f, List.nodup_ofFn.mp hn, fun k => (hw k).1, fun he => (hne he).elim,
      fun _ => ⟨hf, fun k => ⟨(hw k).2, (hw k).2.trans_le (hd j)⟩⟩⟩

private theorem sound {i : UnitOpenShopReleaseLateJobsInstance} {R : Rows i} (h : Good i R) :
    WellFormed i ∧ UnitOpenShopReleaseLateJobsFeasible i := by
  classical
  refine ⟨⟨h.1, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact (h.2.1 ⟨j, hj⟩).1
  let B := Finset.univ.sup fun j => max (releaseDate i j) (dueDate i j)
  have hb (j) : max (releaseDate i j) (dueDate i j) ≤ B :=
    Finset.le_sup (f := fun l => max (releaseDate i l) (dueDate i l)) (Finset.mem_univ j)
  choose f hinj hr he ht using fill h B (fun j => (max_le_iff.mp (hb j)).1)
    (fun j => (max_le_iff.mp (hb j)).2)
  have sep {j l} (hjl : j < l) (k : Fin i.1) : f j k ≠ f l k := by
    by_cases hj : R j = []
    · rw [he j hj k]
      by_cases hl : R l = []
      · rw [he l hl k]
        omega
      · have := ((ht l hl).2 k).2
        omega
    by_cases hl : R l = []
    · rw [he l hl k]
      have := ((ht j hj).2 k).2
      omega
    have ha := List.pairwise_ofFn.mp h.2.2.1 hjl
    obtain ⟨-, hp⟩ := (ha.resolve_left hj).resolve_left hl
    rw [(ht j hj).1, (ht l hl).1, zip_functions] at hp
    exact hp _ (List.mem_ofFn.mpr ⟨k, rfl⟩)
  refine ⟨fun k j => f j k, ⟨?_, hinj, by simp [Prec]⟩, fun k j => hr j k, ?_⟩
  · intro k j l hkl
    exact le_antisymm (le_of_not_gt fun hlt => sep hlt k hkl.symm)
      (le_of_not_gt fun hlt => sep hlt k hkl)
  · have hc := h.2.2.2
    rw [List.countP_ofFn] at hc
    refine (Finset.card_le_card ?_).trans hc
    intro j hj
    obtain ⟨hu, k, hk⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨hu, List.isEmpty_iff.mpr ?_⟩
    by_contra hn
    exact (Nat.not_lt_of_ge ((ht j hn).2 k).1) hk

private theorem complete {i : UnitOpenShopReleaseLateJobsInstance} (hw : WellFormed i)
    (hs : UnitOpenShopReleaseLateJobsFeasible i) : ∃ R : Rows i, Good i R := by
  classical
  obtain ⟨σ, ⟨hm, hj, -⟩, hr, hc⟩ := hs
  let late := fun j => ∃ k, dueDate i j < σ k j + 1
  let R : Rows i := fun j => if late j then [] else List.ofFn fun k => σ k j
  refine ⟨R, hw.1, fun j => ⟨hw.2 _ (List.mem_map_of_mem (List.get_mem _ j)), ?_⟩, ?_, ?_⟩
  · by_cases hl : late j
    · exact Or.inl (ite_eq_left hl)
    right
    simp only [R, ite_eq_right hl, List.length_ofFn, List.nodup_ofFn, true_and]
    refine ⟨hj j, fun t ht => ?_⟩
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp ht
    exact ⟨hr k j, Nat.lt_of_succ_le (le_of_not_gt fun h => hl ⟨k, h⟩)⟩
  · apply List.pairwise_ofFn.mpr
    intro j l hjl
    by_cases h₁ : late j
    · exact Or.inl (ite_eq_left h₁)
    by_cases h₂ : late l
    · exact Or.inr (Or.inl (ite_eq_left h₂))
    refine Or.inr (Or.inr ?_)
    simp only [R, ite_eq_right h₁, ite_eq_right h₂, List.length_ofFn, zip_functions, true_and]
    intro p hp
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
    exact fun he => hjl.ne (hm k he)
  · rw [List.countP_ofFn]
    refine (Finset.card_le_card ?_).trans hc
    intro j h
    obtain ⟨hu, he⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨hu, ?_⟩
    by_contra hn
    have hl := congrArg List.length (List.isEmpty_iff.mp he)
    simp only [R, ite_eq_right (show ¬late j from hn), List.length_ofFn, List.length_nil] at hl
    exact hw.1.ne' hl

/-! ### Checking the decoded rows -/

private def check (i : UnitOpenShopReleaseLateJobsInstance) (rows : List (List ℕ)) : Bool :=
  decide (0 < i.1 ∧ rows.length = i.2.1.length ∧
    (∀ p ∈ i.2.1.zip rows, Valid i.1 p.1 p.2) ∧
    rows.Pairwise Apart ∧ rows.countP List.isEmpty ≤ i.2.2)

private theorem check_iff {i : UnitOpenShopReleaseLateJobsInstance} {rows : List (List ℕ)} :
    check i rows = true ↔ ∃ R : Rows i, rows = List.ofFn R ∧ Good i R := by
  have hz (R : Rows i) : i.2.1.zip (List.ofFn R) = List.ofFn fun j => (i.2.1.get j, R j) := by
    simpa only [List.ofFn_get] using zip_functions i.2.1.get R
  rw [check, decide_eq_true_eq]
  constructor
  · rintro ⟨hpos, hlen, hrows, ha, hc⟩
    obtain ⟨R, rfl⟩ := asFunction hlen
    rw [hz, List.forall_mem_ofFn_iff] at hrows
    exact ⟨R, rfl, hpos, hrows, ha, hc⟩
  · rintro ⟨R, rfl, hpos, hrows, ha, hc⟩
    refine ⟨hpos, List.length_ofFn, ?_, ha, hc⟩
    rw [hz, List.forall_mem_ofFn_iff]
    exact hrows

attribute [local fun_prop] PolyRaw.le PolyRaw.zip PolyRaw.listPairwise in
private theorem polyCheck :
    PolyRaw (fun z : UnitOpenShopReleaseLateJobsInstance × List (List ℕ) => check z.1 z.2) := by
  have hp (rows : List (List ℕ)) : decide (rows.Pairwise Apart) =
      decide (rows.Pairwise fun s t => decide (Apart s t) = true) := by
    simp only [decide_eq_true_eq]
  simp only [check, hp, Valid, Apart, Bool.decide_and, Bool.decide_or, List.decide_forall_mem,
    ← List.dedup_eq_self, ne_eq, decide_not, List.countP_eq_length_filter]
  fun_prop

open PolyRaw in
private theorem short {i : UnitOpenShopReleaseLateJobsInstance} {R : Rows i} (h : Good i R) :
    let n := (bitEncode i).length
    (bitEncode (List.ofFn R)).length ≤ n * (2 * (n * (2 * n + 1)) + 1) := by
  intro n
  have hj : (bitEncode i.2.1).length ≤ n :=
    (length_encode_fst_le i.2).trans (length_encode_snd_le i)
  refine (length_encode_list_le _ (n * (2 * n + 1)) ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    obtain ⟨⟨hl, -⟩, he | ⟨hlen, -, htime⟩⟩ := h.2.1 j
    · rw [he]
      exact Nat.zero_le _
    have hp := (length_encode_mem_le (List.get_mem i.2.1 j)).trans hj
    simp only [length_encode_prod, BinaryNatEncoding.length_bitEncode] at hp
    have := length_le_encode_list (i.2.1.get j).1
    refine (length_encode_list_le _ n ?_).trans (Nat.mul_le_mul_right _ (by omega))
    intro t ht
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size (htime t ht).2.le).trans (by omega)
  · rw [List.length_ofFn]
    exact (length_le_encode_list _).trans hj

/-- **OPEN SHOP `O|p_ij=1;r_i|ΣU_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem unitOpenShopReleaseLateJobs_mem_NP :
    unitOpenShopReleaseLateJobsDec ∈ Cslib.Complexity.NP := by
  classical
  let p : Polynomial ℕ := Polynomial.X * (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1)
  have hn := polyCanonical_nat
  have hd := polyDecodable_nat
  have hc := polyCanonical_list hn
  have hl := polyDecodable_list hd
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ UnitOpenShopReleaseLateJobsFeasible i)
    (polyCanonical_prod hn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod hc (polyCanonical_prod hn hn))) hn))
    (polyDecodable_prod hd (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod hl (polyDecodable_prod hd hd))) hd))
    (polyCanonical_list hc) (polyDecodable_list hl) ?_ polyCheck ?_ p ?_
  · intro x
    cases hx : bitDecode (α := UnitOpenShopReleaseLateJobsInstance) x <;>
      simp [unitOpenShopReleaseLateJobsDec, hx]
  · intro i rows hv
    obtain ⟨R, -, h⟩ := check_iff.mp hv
    exact sound h
  · rintro i ⟨hw, hs⟩
    obtain ⟨R, h⟩ := complete hw hs
    exact ⟨List.ofFn R, check_iff.mpr ⟨R, rfl, h⟩, by simpa [p] using short h⟩

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopReleaseLateJobs
