/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLatenessDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith

/-!
# The two-machine multipurpose open shop with a lateness bound is in NP

The verifier reads a table of machine indices and start times. It computes finish times from
processing times, checks each operation against its job's lateness bound and compares pairs of
operations for conflicts. The loops range over the listed jobs and stages, not over time slots.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLateness

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopSchedule)
open Cslib.Complexity.PolynomialEncoding FrameLoop

section Helpers

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolyTimeKit

private abbrev Cert := List (List (ℕ × ℕ))
private abbrev Inst := MultipurposeOpenShopTwoMachinesMaximumLatenessInstance

private def cell (t : Cert) (j s : ℕ) : ℕ × ℕ :=
  (t.getD j []).getD s (0, 0)

private def finish (i : Inst) (t : Cert) (j s : ℕ) : ℕ :=
  (cell t j s).2 + (i.2.1.getD j []).getD s 0

private def shape (i : Inst) : Bool :=
  decide ((i.1 ≠ [] ∧ (∀ row ∈ i.1, ∀ k ∈ row, k < 2) ∧
    ∀ s ∈ List.range i.1.length, ∀ r ∈ List.range i.1.length,
      ¬((∀ k ∈ i.1.getD s [], k ∈ i.1.getD r []) ∧
        (∀ k ∈ i.1.getD r [], k ∈ i.1.getD s [])) ∨ s = r) ∧
    (∀ row ∈ i.1, row ≠ []) ∧ i.2.1 ≠ [] ∧
    (∀ row ∈ i.2.1, row.length = i.1.length) ∧ i.2.2.1.length = i.2.1.length)

private def check (i : Inst) (t : Cert) : Bool :=
  shape i && (List.range i.2.1.length).all fun j => (List.range i.1.length).all fun s =>
    decide ((cell t j s).1 ∈ i.1.getD s [] ∧
      finish i t j s + i.2.2.2.2 ≤ i.2.2.1.getD j 0 + i.2.2.2.1) &&
    (List.range i.2.1.length).all fun k => (List.range i.1.length).all fun r =>
      decide ((cell t j s).2 < finish i t j s ∧ (cell t k r).2 < finish i t k r ∧
        (cell t j s).2 < finish i t k r ∧ (cell t k r).2 < finish i t j s →
          (j = k → s = r) ∧ ((cell t j s).1 = (cell t k r).1 → j = k ∧ s = r))

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw (fun q : Inst × Cert => check q.1 q.2) := by
  simp only [check, shape, ↓List.decide_forall_mem, Bool.decide_and, ne_eq, decide_not,
    Bool.decide_or, decide_implies, dite_eq_ite]
  unfold finish cell
  fun_prop

private theorem shape_iff (i : Inst) : shape i = true ↔ WellFormed i := by
  have diff (l m : List ℕ) : l.toFinset = m.toFinset ↔
      (∀ k ∈ l, k ∈ m) ∧ (∀ k ∈ m, k ∈ l) := by
    simp only [Finset.ext_iff, List.mem_toFinset, iff_iff_implies_and_implies, forall_and]
  have nd (μ : List (List ℕ)) : (μ.map List.toFinset).Nodup ↔
      ∀ s r : Fin μ.length, (μ.get s).toFinset = (μ.get r).toFinset → s = r := by
    rw [List.nodup_iff_injective_get]
    simp [Function.Injective, Fin.forall_iff]
  simp only [shape, decide_eq_true_eq, ← imp_iff_not_or, List.mem_range, Nat.forall_lt_iff_fin,
    WellFormed, StagesWellFormed, nd, diff, Fin.ext_iff, List.getD_eq_get]

private theorem overlap {a b c d : ℕ} :
    ¬Disjoint (Finset.Ico a b) (Finset.Ico c d) ↔ a < b ∧ c < d ∧ a < d ∧ c < b := by
  rw [Finset.not_disjoint_iff]
  simp only [Finset.mem_Ico]
  constructor
  · rintro ⟨x, ⟨_, _⟩, _, _⟩
    omega
  · intro h
    exact ⟨max a c, by omega⟩

private theorem check_iff (i : Inst) (t : Cert) : check i t = true ↔ WellFormed i ∧
    ∀ (j : Job i) (s : Stage i), ((cell t j s).1 ∈ i.1.get s ∧
      (cell t j s).2 + processingTime i j s + i.2.2.2.2 ≤ i.2.2.1.getD j 0 + i.2.2.2.1) ∧
      ∀ (k : Job i) (r : Stage i),
        ¬Disjoint (Finset.Ico (cell t j s).2 ((cell t j s).2 + processingTime i j s))
          (Finset.Ico (cell t k r).2 ((cell t k r).2 + processingTime i k r)) →
          (j = k → s = r) ∧ ((cell t j s).1 = (cell t k r).1 → (j, s) = (k, r)) := by
  simp only [check, Bool.and_eq_true, shape_iff, List.all_eq_true, List.mem_range,
    decide_eq_true_eq]
  simp only [Nat.forall_lt_iff_fin, finish, processingTime, overlap, Prod.mk.injEq,
    Fin.ext_iff, List.getD_eq_get]

private theorem sound (i : Inst) (t : Cert) (h : check i t = true) :
    WellFormed i ∧ MultipurposeOpenShopTwoMachinesMaximumLatenessFeasible i := by
  obtain ⟨hw, hc⟩ := (check_iff i t).mp h
  let σ (j : Job i) (s : Stage i) := (cell t j s).2
  let a (j : Job i) (s : Stage i) : Fin 2 :=
    ⟨(cell t j s).1, hw.1.2.1 _ (List.get_mem _ _) _ (hc j s).1.1⟩
  refine ⟨hw, σ, a, ⟨fun j s => (hc j s).1.1, ?_, ?_⟩, ?_⟩
  · intro j s r hsr
    by_contra hov
    exact hsr (((hc j s).2 j r hov).1 rfl)
  · intro j s k r hne he
    by_contra hov
    exact hne (((hc j s).2 k r hov).2 (congrArg Fin.val he))
  · intro j
    have hne : (Finset.univ : Finset (Stage i)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, List.length_pos_iff.mpr hw.1.1⟩⟩
    obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup _ hne (fun s => σ j s + processingTime i j s)
    rw [completionTime, hs]
    exact (hc j s).1.2

private def scheduleTable (i : Inst) (σ : Job i → Stage i → ℕ)
    (a : Job i → Stage i → Fin 2) : Cert :=
  List.ofFn fun j => List.ofFn fun s => ((a j s).val, σ j s)

private theorem checksTable (i : Inst) (σ : Job i → Stage i → ℕ)
    (a : Job i → Stage i → Fin 2) (hw : WellFormed i)
    (h : IsMPMOpenShopSchedule 2 i.1 (processingTime i) σ a)
    (hk : ∀ j, completionTime (processingTime i) σ j + i.2.2.2.2 ≤
      i.2.2.1.getD j 0 + i.2.2.2.1) :
    check i (scheduleTable i σ a) = true := by
  have readTable (j : Job i) (s : Stage i) :
      cell (scheduleTable i σ a) j s = ((a j s).val, σ j s) := by
    simp [cell, scheduleTable, List.getD, j.isLt, s.isLt]
  rw [check_iff]
  simp only [readTable]
  refine ⟨hw, fun j s => ⟨⟨h.1 j s, ?_⟩, fun k r hov => ?_⟩⟩
  · exact (Nat.add_le_add_right (Finset.le_sup
      (f := fun r => σ j r + processingTime i j r) (Finset.mem_univ s)) _).trans (hk j)
  · constructor
    · rintro rfl
      by_contra hn
      exact hov (h.2.1 j s r hn)
    · intro he
      by_contra hn
      exact hov (h.2.2 j s k r hn (Fin.ext he))

private theorem length_ofFn_le {A : Type} [BitstringEncoding A] {n L : ℕ} (f : Fin n → A)
    (h : ∀ j, (bitEncode (f j)).length ≤ L) :
    (bitEncode (List.ofFn f)).length ≤ n * (2 * L + 1) := by
  have hb := length_bitEncode_list_le (l := List.ofFn f) (m := L) (fun v hv => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
    exact h j)
  simpa only [List.length_ofFn] using hb

private theorem getD_size_le (l : List ℕ) (j : ℕ) :
    (l.getD j 0).size ≤ (bitEncode l).length := by
  rcases lt_or_ge j l.length with hj | hj
  · rw [List.getD_eq_getElem _ _ hj, ← BinaryNatEncoding.length_bitEncode]
    have := length_bitEncode_le_of_mem (List.getElem_mem hj)
    omega
  · rw [List.getD_eq_default _ _ hj]
    simp

private theorem length_cert_le (i : Inst) (σ : Job i → Stage i → ℕ)
    (a : Job i → Stage i → Fin 2)
    (hk : ∀ j, completionTime (processingTime i) σ j + i.2.2.2.2 ≤
      i.2.2.1.getD j 0 + i.2.2.2.1) :
    let n := (bitEncode i).length
    (bitEncode (scheduleTable i σ a)).length ≤ n * (2 * (n * (2 * (n + 4) + 1)) + 1) := by
  intro n
  have hn : n = 2 * (bitEncode i.1).length + 1 + (2 * (bitEncode i.2.1).length + 1 +
      (2 * (bitEncode i.2.2.1).length + 1 + (2 * i.2.2.2.1.size + 1 + i.2.2.2.2.size))) := by
    simp only [n, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  have hjobs : i.2.1.length ≤ n := (length_le_length_bitEncode _).trans (by omega)
  have hstages : i.1.length ≤ n := (length_le_length_bitEncode _).trans (by omega)
  unfold scheduleTable
  refine (length_ofFn_le (L := n * (2 * (n + 4) + 1)) _ ?_).trans (Nat.mul_le_mul_right _ hjobs)
  intro j
  refine (length_ofFn_le (L := n + 4) _ ?_).trans (Nat.mul_le_mul_right _ hstages)
  intro s
  have hc := (Nat.add_le_add_right (Finset.le_sup
    (f := fun r => σ j r + processingTime i j r) (Finset.mem_univ s)) _).trans (hk j)
  have ht := Nat.size_le_size (show σ j s ≤ i.2.2.1.getD j 0 + i.2.2.2.1 by omega)
  have hm : (a j s).val.size ≤ 1 := Nat.size_le.mpr (a j s).isLt
  have hd := getD_size_le i.2.2.1 j
  have hs := size_add_le (i.2.2.1.getD j 0) i.2.2.2.1
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  omega

end Helpers

/-- **`OMPM2||L_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeOpenShopTwoMachinesMaximumLateness_mem_NP :
    multipurposeOpenShopTwoMachinesMaximumLatenessDec ∈ Cslib.Complexity.NP
    := by
  have hinst : PolyCanonical Inst := by
    unfold Inst MultipurposeOpenShopTwoMachinesMaximumLatenessInstance
    repeat first | exact polyCanonical_nat | apply polyCanonical_list | apply polyCanonical_prod
  have hdec : PolyDecodable Inst := by
    unfold Inst MultipurposeOpenShopTwoMachinesMaximumLatenessInstance
    repeat first | exact polyDecodable_nat | apply polyDecodable_list | apply polyDecodable_prod
  have hcert : PolyCanonical Cert :=
    polyCanonical_list (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have hcertDec : PolyDecodable Cert :=
    polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  let q : Polynomial ℕ := .X * (2 * (.X * (2 * (.X + 4) + 1)) + 1)
  refine mem_NP_of_polyRaw hinst hdec hcert hcertDec
    (P := fun i => WellFormed i ∧ MultipurposeOpenShopTwoMachinesMaximumLatenessFeasible i)
    (fun x => ?_) polyCheck sound q (fun i hg => ?_)
  · cases hx : BitstringEncoding.bitDecode (α := Inst) x <;>
      simp [multipurposeOpenShopTwoMachinesMaximumLatenessDec, hx]
  · obtain ⟨hw, σ, a, hs, hk⟩ := hg
    exact ⟨scheduleTable i σ a, checksTable i σ a hw hs hk, by
      simpa [q] using length_cert_le i σ a hk⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesMaximumLateness
