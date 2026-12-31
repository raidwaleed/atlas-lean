/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Two parallel machines, unit chains and total tardiness: NP membership

The verifier reads completion times in job order and sums the tardiness over the job indices.
For a yes-instance, ranking the occupied time slots in increasing order gives a short witness:
it preserves ties and never increases a completion time.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsTotalTardiness

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open PrecedenceUnitTaskTardiness (PrecedenceUnitTaskTardinessInstance Prec)
open SequencingToMinimizeWeightedTardiness (Task taskLength weight deadline)

private abbrev Instance := PrecedenceUnitTaskTardinessInstance

-- With unit lengths, capacity fails exactly when three distinct jobs finish together.
private def Fits {n : ℕ} (f : Fin n → ℕ) : Prop :=
  ∀ a b c, f a = f b → f a = f c → a = b ∨ a = c ∨ b = c

private theorem fits_iff {n : ℕ} (σ : Fin n → ℕ) :
    Fits (fun t => σ t + 1) ↔
      ∀ u, (Finset.univ.filter fun t => σ t ≤ u ∧ u < σ t + 1).card ≤ 2 := by
  simp only [Fits, ← not_lt, Finset.two_lt_card_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro h u ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
    exact (h a b c (by omega) (by omega)).elim hab (fun e => e.elim hac hbc)
  · intro h a b c hab hac
    by_contra! hn
    exact h (σ a) ⟨a, b, c, by omega, by omega, by omega, hn⟩

private def Schedule (i : Instance) (f : Task i.1 → ℕ) : Prop :=
  (∀ t, 0 < f t) ∧ (∀ a b, Prec i a b → f a < f b) ∧ Fits f ∧
  ∑ t, (f t - deadline i.1 t) ≤ i.1.2

private theorem feasible_iff {i : Instance} (hw : WellFormed i) :
    TwoProcessorUnitChainsTotalTardinessFeasible i ↔ ∃ f, Schedule i f := by
  have hl (t : Task i.1) : taskLength i.1 t = 1 := (hw.1 _ (List.get_mem _ t)).1
  have hw' (t : Task i.1) : weight i.1 t = 1 := (hw.1 _ (List.get_mem _ t)).2
  have hs (σ : Task i.1 → ℕ) :
      ∑ t ∈ Finset.univ.filter (fun t => deadline i.1 t < σ t + 1), (σ t + 1 - deadline i.1 t) =
      ∑ t, (σ t + 1 - deadline i.1 t) :=
    Finset.sum_filter_of_ne fun t _ ht => by omega
  simp only [TwoProcessorUnitChainsTotalTardinessFeasible, hl, hw', mul_one, hs, ← fits_iff]
  constructor
  · rintro ⟨σ, hc, hp, hk⟩
    exact ⟨fun t => σ t + 1, fun _ => Nat.succ_pos _, fun a b h => Nat.lt_succ_of_le (hp a b h),
      hc, hk⟩
  · rintro ⟨f, hf, hp, hc, hk⟩
    refine ⟨fun t => f t - 1, ?_⟩
    have he (t) : f t - 1 + 1 = f t := Nat.sub_add_cancel (hf t)
    simp only [he]
    exact ⟨hc, fun a b h => by have := hp a b h; omega, hk⟩

/-! ### The certificate check -/

private def due (i : Instance) (j : ℕ) := (i.1.1.getD j (0, 0, 0)).2.2

private theorem due_eq (i : Instance) (t : Task i.1) : due i t.val = deadline i.1 t := by
  rw [due, List.getD_eq_getElem _ _ t.isLt]
  rfl

private def check (i : Instance) (w : List ℕ) : Bool :=
  let jobs := List.range i.1.1.length
  let cover (a b : ℕ) := decide ((a, b) ∈ i.2 ∧ ∀ c ∈ jobs, ¬ ((a, c) ∈ i.2 ∧ (c, b) ∈ i.2))
  let f (a : ℕ) := w.getD a 0
  decide ((∀ x ∈ i.1.1, x.1 = 1 ∧ x.2.1 = 1) ∧
    (∀ p ∈ i.2, p.1 < i.1.1.length ∧ p.2 < i.1.1.length) ∧
    (∀ a ∈ jobs, ¬ (a, a) ∈ i.2) ∧
    (∀ a ∈ jobs, ∀ b ∈ jobs, ∀ c ∈ jobs, (a, b) ∈ i.2 → (b, c) ∈ i.2 → (a, c) ∈ i.2)) &&
  decide ((∀ t ∈ jobs, ∀ a ∈ jobs, ∀ b ∈ jobs, cover a t → cover b t → a = b) ∧
    (∀ t ∈ jobs, ∀ a ∈ jobs, ∀ b ∈ jobs, cover t a → cover t b → a = b)) &&
  decide ((∀ a ∈ jobs, 0 < f a) ∧
    (∀ a ∈ jobs, ∀ b ∈ jobs, (a, b) ∈ i.2 → f a < f b) ∧
    (∀ a ∈ jobs, ∀ b ∈ jobs, ∀ c ∈ jobs, f a = f b → f a = f c → a = b ∨ a = c ∨ b = c) ∧
    (jobs.map fun a => f a - due i a).sum ≤ i.1.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem poly_check : PolyRaw (fun z : Instance × List ℕ => check z.1 z.2) := by
  simp only [check, ↓Bool.decide_and, ↓List.decide_forall_mem, Bool.decide_or, decide_not,
    decide_implies, dite_eq_ite, due]
  fun_prop

private theorem check_iff (i : Instance) (w : List ℕ) :
    check i w = true ↔ WellFormed i ∧ Schedule i (fun t => w.getD t.val 0) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.mem_range, Nat.forall_lt_iff_fin,
    Fin.val_inj, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range,
    due_eq]
  constructor
  · rintro ⟨⟨⟨ha, hb, hirr, htr⟩, hc⟩, hf⟩
    exact ⟨⟨ha, hb, { irrefl := hirr, trans := htr }, hc⟩, hf⟩
  · rintro ⟨⟨ha, hb, ho, hc⟩, hf⟩
    exact ⟨⟨⟨ha, hb, ho.irrefl, ho.trans⟩, hc⟩, hf⟩

/-! ### A short certificate -/

private theorem compress {i : Instance} {f : Task i.1 → ℕ} (h : Schedule i f) :
    ∃ g, Schedule i g ∧ ∀ t, g t ≤ i.1.1.length := by
  let s := Finset.univ.image f
  let slots := fun t => s.filter fun u => u ≤ f t
  let g := fun t => (slots t).card
  have mem (t) : f t ∈ slots t := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _
    (Finset.mem_univ t), le_rfl⟩
  have mono (a b) (hab : f a < f b) : g a < g b := by
    apply Finset.card_lt_card
    refine ⟨Finset.monotone_filter_right _ (fun _ _ hu => hu.trans hab.le), fun hsub => ?_⟩
    exact hab.not_ge (Finset.mem_filter.mp (hsub (mem b))).2
  have reflect (a b) (he : g a = g b) : f a = f b := by
    rcases lt_trichotomy (f a) (f b) with hl | heq | hg
    · exact ((mono _ _ hl).ne he).elim
    · exact heq
    · exact ((mono _ _ hg).ne he.symm).elim
  refine ⟨g, ⟨fun t => Finset.card_pos.mpr ⟨_, mem t⟩, fun a b hp => mono _ _ (h.2.1 a b hp),
    fun a b c hab hac => h.2.2.1 a b c (reflect _ _ hab) (reflect _ _ hac), ?_⟩, ?_⟩
  · refine le_trans (Finset.sum_le_sum fun t _ => Nat.sub_le_sub_right ?_ _) h.2.2.2
    have sub : slots t ⊆ Finset.Icc 1 (f t) := by
      intro u hu
      obtain ⟨hs, hle⟩ := Finset.mem_filter.mp hu
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_Icc.mpr ⟨h.1 v, hle⟩
    simpa [Nat.card_Icc] using Finset.card_le_card sub
  · intro t
    exact (Finset.card_filter_le s _).trans (Finset.card_image_le.trans (Finset.card_fin _).le)

/-- **TWO PARALLEL MACHINES, UNIT CHAINS, TOTAL TARDINESS `P2|chains;p_i=1|ΣT_i` belongs to NP.**
A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorUnitChainsTotalTardiness_mem_NP :
    twoProcessorUnitChainsTotalTardinessDec ∈ Cslib.Complexity.NP := by
  have cp := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have ct := polyCanonical_prod polyCanonical_nat cp
  have ci : PolyCanonical Instance := polyCanonical_prod
    (polyCanonical_prod (polyCanonical_list ct) polyCanonical_nat) (polyCanonical_list cp)
  have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have ht := polyDecodable_prod polyDecodable_nat hp
  have hi : PolyDecodable Instance := polyDecodable_prod
    (polyDecodable_prod (polyDecodable_list ht) polyDecodable_nat) (polyDecodable_list hp)
  let X := Polynomial.X (R := ℕ)
  refine mem_NP_of_polyRaw ci hi (polyCanonical_list polyCanonical_nat)
    (polyDecodable_list polyDecodable_nat) (P := fun i => WellFormed i ∧
      TwoProcessorUnitChainsTotalTardinessFeasible i) (fun x => ?_) poly_check
    (fun i w h => ?_) (X * (Polynomial.C 2 * X + 1)) (fun i h => ?_)
  · cases hx : bitDecode (α := Instance) x <;> simp [twoProcessorUnitChainsTotalTardinessDec, hx]
  · obtain ⟨hw, hs⟩ := (check_iff i w).mp h
    exact ⟨hw, (feasible_iff hw).mpr ⟨_, hs⟩⟩
  · obtain ⟨_, hs⟩ := (feasible_iff h.1).mp h.2
    obtain ⟨g, hg, hb⟩ := compress hs
    refine ⟨List.ofFn g, (check_iff _ _).mpr ⟨h.1, ?_⟩, ?_⟩
    · have he (t : Task i.1) : (List.ofFn g).getD t.val 0 = g t := by
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
      simpa only [he] using hg
    · have hn : i.1.1.length ≤ (bitEncode i).length := by
        rw [length_bitEncode_prod, length_bitEncode_prod]
        have := PolyRaw.length_le_encode_list i.1.1
        omega
      refine le_trans (length_bitEncode_list_le (m := (bitEncode i).length) ?_) ?_
      · intro a ha
        obtain ⟨t, rfl⟩ := List.mem_ofFn.mp ha
        rw [BinaryNatEncoding.length_bitEncode]
        exact (size_le_self _).trans ((hb t).trans hn)
      · simp only [List.length_ofFn, X, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
        exact Nat.mul_le_mul_right _ hn

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitChainsTotalTardiness
