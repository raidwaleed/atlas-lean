/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# Three-machine robot flow shop with total tardiness belongs to NP

A certificate lists five starts and a cumulative budget per job. The verifier checks that each
budget increment covers the job's tardiness, using only addition and comparison. It generates
indices from the input, so even identical jobs with zero tardiness must use distinct machine
slots. Unit weights bound each completion time by the due date plus the instance bound, without
any need to compress idle periods.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesTotalTardiness

open RobotFlowShopThreeMachinesWeightedTardiness
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Input := RobotFlowShopThreeMachinesWeightedTardinessInstance
local notation "Data" => ℕ × ℕ × ℕ × ℕ
private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private structure Record where
  a : ℕ
  b : ℕ
  c : ℕ
  e : ℕ
  f : ℕ
  budget : ℕ

private def pack (r : Record) : Row := (r.a, r.b, r.c, r.e, r.f, r.budget)

/-- Read row `n` of `w` with one-based indexing, returning zeros for the initial budget at
index zero and for missing rows. -/
private def entry (w : List Row) (n : ℕ) : Record :=
  let s := (default :: w).getD n default
  ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2⟩

private def fits (d : Data) (K prior : ℕ) (r : Record) : Bool :=
  decide (d.2.2.2 = 1) && decide (r.a < r.b) && !decide (r.c < r.b + d.1) &&
    decide (r.c < r.e) && !decide (r.f < r.e + d.2.1) && !decide (K < r.budget) &&
    !decide (r.budget < prior) && decide (prior + r.f < r.budget + d.2.2.1)

private def apart (b t e u : ℕ) : Bool :=
  decide (t = 0) || decide (u = 0) || !decide (e < b + t) || !decide (b < e + u)

private def compatible (j k : ℕ) (d g : Data) (r s : Record) : Bool :=
  apart r.b d.1 s.e g.2.1 && (decide (j = k) ||
    (!decide (r.a = s.a) && !decide (r.c = s.c) && !decide (r.f = s.f) &&
      apart r.b d.1 s.b g.1 && apart r.e d.2.1 s.e g.2.1))

private def check (z : Input × List Row) : Bool :=
  let jobs := z.1.1
  let indices := List.range jobs.length
  indices.all fun j =>
    let d := jobs.getD j default
    let r := entry z.2 (j + 1)
    fits d z.1.2 (entry z.2 j).budget r && indices.all fun k =>
      compatible j k d (jobs.getD k default) r (entry z.2 (k + 1))

private theorem polyVerify : PolyRaw check := by
  unfold check
  simp only [fits, compatible, apart, entry]
  fun_prop

private def Valid (i : Input) (w : List Row) : Prop :=
  ∀ j : Job i, fits (i.1.get j) i.2 (entry w j).budget (entry w (j.val + 1)) = true ∧
    ∀ k : Job i, compatible j k (i.1.get j) (i.1.get k)
      (entry w (j.val + 1)) (entry w (k.val + 1)) = true

private theorem check_iff (i : Input) (w : List Row) : check (i, w) = true ↔ Valid i w := by
  simp +contextual [check, Valid, Fin.forall_iff]

private theorem apart_iff (b t e u : ℕ) : apart b t e u = true ↔
    Disjoint (Finset.Ico b (b + t)) (Finset.Ico e (e + u)) := by
  rw [← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico, Set.Ico_disjoint_Ico,
    min_le_iff, le_max_iff, le_max_iff]
  simp only [apart, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

private theorem fits_iff (d : Data) (K prior : ℕ) (r : Record) : fits d K prior r = true ↔
    d.2.2.2 = 1 ∧ (r.a + 1 ≤ r.b ∧ r.b + d.1 ≤ r.c ∧ r.c + 1 ≤ r.e ∧ r.e + d.2.1 ≤ r.f) ∧
      r.budget ≤ K ∧ prior + (r.f + 1 - d.2.2.1) ≤ r.budget := by
  simp only [fits, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

private theorem compatible_iff (j k : ℕ) (d g : Data) (r s : Record) :
    compatible j k d g r s = true ↔
      Disjoint (Finset.Ico r.b (r.b + d.1)) (Finset.Ico s.e (s.e + g.2.1)) ∧
      (j ≠ k → r.a ≠ s.a ∧ r.c ≠ s.c ∧ r.f ≠ s.f ∧
        Disjoint (Finset.Ico r.b (r.b + d.1)) (Finset.Ico s.b (s.b + g.1)) ∧
        Disjoint (Finset.Ico r.e (r.e + d.2.1)) (Finset.Ico s.e (s.e + g.2.1))) := by
  by_cases h : j = k <;> simp [compatible, apart_iff, h, and_assoc]

/-- The budgets telescope; even a nonzero initial budget cannot lower the charge. -/
private theorem charge_le {n K : ℕ} (p : ℕ → ℕ) (t : Fin n → ℕ)
    (h : ∀ j : Fin n, p (j.val + 1) ≤ K ∧ p j + t j ≤ p (j.val + 1)) :
    ∑ j, t j ≤ K := by
  by_cases hz : n = 0
  · subst n; simp
  have hn := (h ⟨n - 1, by omega⟩).1
  simp only [Nat.sub_add_cancel (show 1 ≤ n by omega)] at hn
  have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ => (h j).2
  rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range p,
    Fin.sum_univ_eq_sum_range (fun k => p (k + 1))] at hs
  have he := (Finset.sum_range_succ p n).symm.trans (Finset.sum_range_succ' p n)
  omega

private theorem sound {i : Input} {w : List Row} (h : Valid i w) :
    WellFormed i ∧ RobotFlowShopThreeMachinesWeightedTardinessFeasible i := by
  let r (j : Job i) := entry w (j.val + 1)
  have hf (j : Job i) := (fits_iff _ _ _ _).mp (h j).1
  have hp (j k : Job i) := (compatible_iff _ _ _ _ _ _).mp ((h j).2 k)
  have sep (j k : Job i) (hne : j ≠ k) := (hp j k).2 (Fin.val_ne_of_ne hne)
  refine ⟨?_, fun j => (r j).a, fun j => (r j).b, fun j => (r j).c, fun j => (r j).e,
    fun j => (r j).f, ⟨fun j => (hf j).2.1, ?_, ?_, ?_, ?_, ?_, fun j k => (hp j k).1⟩, ?_⟩
  · intro d hd
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hd
    exact (hf j).1
  · exact fun j k he => by_contra fun hne => (sep j k hne).1 he
  · exact fun j k he => by_contra fun hne => (sep j k hne).2.1 he
  · exact fun j k he => by_contra fun hne => (sep j k hne).2.2.1 he
  · exact fun j k hne => (sep j k hne).2.2.2.1
  · exact fun j k hne => (sep j k hne).2.2.2.2
  · apply charge_le (fun n => (entry w n).budget)
    intro j
    rw [(hf j).1, one_mul]
    exact (hf j).2.2

/-! ### Constructing a short certificate -/

private def certificate {n : ℕ} (r : Fin n → Record) : List Row :=
  List.ofFn fun j => pack (r j)

private theorem entry_certificate {n : ℕ} (r : Fin n → Record) (j : Fin n) :
    entry (certificate r) (j.val + 1) = r j := by
  simp [entry, certificate, List.getD, pack]

private theorem certificate_exists {i : Input} (hw : WellFormed i)
    (h : RobotFlowShopThreeMachinesWeightedTardinessFeasible i) :
    ∃ r : Job i → Record, Valid i (certificate r) := by
  obtain ⟨a, b, c, e, f, ⟨ho, ha, hc, hf, hb, he, hbe⟩, ht⟩ := h
  have unit (j : Job i) : (i.1.get j).2.2.2 = 1 := hw _ (List.get_mem _ _)
  let t (k : ℕ) := if hk : k < i.1.length then f ⟨k, hk⟩ + 1 - i.1[k].2.2.1 else 0
  let p (k : ℕ) := ∑ l ∈ Finset.range k, t l
  have step (j : Job i) : p (j.val + 1) = p j + (f j + 1 - (i.1.get j).2.2.1) := by
    simp [p, Finset.sum_range_succ, t]
  have limit : p i.1.length ≤ i.2 := by
    unfold p
    rw [← Fin.sum_univ_eq_sum_range t]
    simp only [unit, one_mul] at ht
    simpa [t] using ht
  let r (j : Job i) : Record := ⟨a j, b j, c j, e j, f j, p (j.val + 1)⟩
  have prev (j : Job i) : (entry (certificate r) j).budget = p j := by
    obtain ⟨_ | k, hk⟩ := j
    · simp only [p, Finset.range_zero, Finset.sum_empty]
      rfl
    · rw [entry_certificate r ⟨k, by omega⟩]
  refine ⟨r, fun j => ?_⟩
  rw [entry_certificate, prev, fits_iff]
  refine ⟨⟨unit j, ho j, (Finset.sum_le_sum_of_subset (Finset.range_mono j.isLt)).trans limit,
    (step j).ge⟩, ?_⟩
  intro k
  rw [entry_certificate, compatible_iff]
  refine ⟨hbe j k, fun hne => ?_⟩
  have ne : j ≠ k := fun h => hne (congrArg Fin.val h)
  exact ⟨ha.ne ne, hc.ne ne, hf.ne ne, hb j k ne, he j k ne⟩

private theorem length_certificate {i : Input} {r : Job i → Record}
    (hv : Valid i (certificate r)) :
    (bitEncode (certificate r)).length ≤
      (bitEncode i).length * (22 * (bitEncode i).length + 11) := by
  -- In a row, each of the five starts is delimited and the final budget is not.
  refine (PolyRaw.length_encode_list_le _ (11 * (bitEncode i).length + 5) ?_).trans ?_
  · intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    have h := (hv j).1
    rw [entry_certificate, fits_iff] at h
    obtain ⟨-, ⟨h₁, h₂, h₃, h₄⟩, hK, hs⟩ := h
    have bound : (bitEncode (i.2 + (i.1.get j).2.2.1)).length ≤ (bitEncode i).length := by
      have hm := PolyRaw.length_encode_mem_le (List.get_mem i.1 j)
      have ha := PolyRaw.length_encode_add_le i.2 (i.1.get j).2.2.1
      simp only [PolyRaw.length_encode_prod] at hm ⊢
      omega
    have sz (m : ℕ) (hm : m ≤ i.2 + (i.1.get j).2.2.1) :=
      (PolyRaw.length_encode_nat_mono hm).trans bound
    have := sz (r j).a (by omega)
    have := sz (r j).b (by omega)
    have := sz (r j).c (by omega)
    have := sz (r j).e (by omega)
    have := sz (r j).f (by omega)
    have := sz (r j).budget (by omega)
    conv_lhs => simp only [pack, PolyRaw.length_encode_prod]
    omega
  · simp only [certificate, List.length_ofFn]
    exact Nat.mul_le_mul ((PolyRaw.length_le_encode_list _).trans (PolyRaw.length_encode_fst_le i))
      (by omega)

/-- **ROBOT FLOW SHOP, TOTAL TARDINESS `F3;R1|p_ij=1;t_ik|ΣT_i` belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem robotFlowShopThreeMachinesTotalTardiness_mem_NP :
    robotFlowShopThreeMachinesTotalTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  have cj := polyCanonical_prod c (polyCanonical_prod c (polyCanonical_prod c c))
  have dj := polyDecodable_prod d (polyDecodable_prod d (polyDecodable_prod d d))
  refine mem_NP_of_polyRaw (polyCanonical_prod (polyCanonical_list cj) c)
    (polyDecodable_prod (polyDecodable_list dj) d)
    (polyCanonical_list (polyCanonical_prod c (polyCanonical_prod c cj)))
    (polyDecodable_list (polyDecodable_prod d (polyDecodable_prod d dj)))
    (P := fun i => WellFormed i ∧ RobotFlowShopThreeMachinesWeightedTardinessFeasible i)
    ?_ polyVerify (fun i w h => sound ((check_iff i w).mp h))
    (Polynomial.X * (Polynomial.C 22 * Polynomial.X + Polynomial.C 11)) ?_
  · intro x
    cases hx : bitDecode (α := Input) x <;> simp [robotFlowShopThreeMachinesTotalTardinessDec, hx]
  · rintro i ⟨hw, h⟩
    obtain ⟨r, hv⟩ := certificate_exists hw h
    exact ⟨certificate r, (check_iff _ _).mpr hv, by simpa using length_certificate hv⟩

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesTotalTardiness
