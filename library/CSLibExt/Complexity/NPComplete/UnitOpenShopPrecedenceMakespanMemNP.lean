/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitOpenShopPrecedenceMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.OfFn

/-!
# OPEN SHOP O|p_ij=1;prec|Cmax belongs to NP

The certificate lists one row per job and one start time per machine within each row.
The verifier checks the job and machine indices against the positions in the decoded lists.
It compares every pair of operations sharing a job or machine, and every pair of operations
across a precedence arc. The latter check excludes cycles since there is at least one machine.

For a well-formed instance, each listed job supplies one unit operation per machine.
If there are no jobs, the empty certificate suffices even for a large binary machine count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopPrecedenceMakespan

open MetaMathlibExt BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan
  (UnitFlowShopPrecedenceMakespanInstance UnitJobs WellFormed Prec)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_le_of_mem length_bitEncode_list_le
  length_bitEncode_prod size_le_self)

private abbrev Certificate := List (ℕ × List (ℕ × ℕ))

private def writeTable {α : Type} {n : ℕ} (f : Fin n → α) :=
  List.ofFn fun i => (i.val, f i)

private def certificate {m n : ℕ} (σ : Fin m → Fin n → ℕ) : Certificate :=
  writeTable fun j => writeTable fun k => σ k j

-- Form the range from the list length, not the potentially large binary machine count.
private def numbered {α : Type} (n : ℕ) (xs : List (ℕ × α)) : Bool :=
  decide (xs.length = n) && decide (xs.map Prod.fst = List.range xs.length)

private theorem numbered_iff {α : Type} {n : ℕ} {xs : List (ℕ × α)} :
    numbered n xs = true ↔ ∃ f : Fin n → α, xs = writeTable f := by
  simp only [numbered, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨rfl, h⟩
    refine ⟨fun i => (xs.get i).2, List.ext_getElem (by simp [writeTable]) ?_⟩
    intro i hi _
    simp only [writeTable, List.getElem_ofFn]
    refine Prod.ext ?_ rfl
    simpa using List.getElem_of_eq h (show i < (xs.map Prod.fst).length by simpa)
  · rintro ⟨f, rfl⟩
    refine ⟨List.length_ofFn, List.ext_getElem (by simp) ?_⟩
    intro i _ _
    simp [writeTable]

private def shape (m n : ℕ) (w : Certificate) : Bool :=
  numbered n w && w.all fun r => numbered m r.2

private theorem shape_iff {m n : ℕ} {w : Certificate} :
    shape m n w = true ↔ ∃ σ : Fin m → Fin n → ℕ, w = certificate σ := by
  rw [shape, Bool.and_eq_true, numbered_iff]
  constructor
  · rintro ⟨⟨rows, rfl⟩, h⟩
    simp only [writeTable, List.all_eq_true, List.forall_mem_ofFn_iff, numbered_iff] at h
    choose cells hc using h
    exact ⟨fun k j => cells j k, congrArg writeTable (funext hc)⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨⟨fun j => writeTable fun k => σ k j, rfl⟩, ?_⟩
    simp only [certificate, writeTable, List.all_eq_true, List.forall_mem_ofFn_iff, numbered_iff]
    exact fun j => ⟨fun k => σ k j, rfl⟩

private def constraints (A : List (ℕ × ℕ)) (D : ℕ) (w : Certificate) : Bool :=
  (w.all fun r => r.2.all fun a => decide (a.2 < D)) &&
  (w.all fun r => r.2.all fun a => r.2.all fun b => !decide (a.2 = b.2) || decide (a.1 = b.1)) &&
  (w.all fun r => w.all fun s => r.2.all fun a => s.2.all fun b =>
    !decide (a.1 = b.1) || (!decide (a.2 = b.2) || decide (r.1 = s.1))) &&
  (w.all fun r => w.all fun s => !decide ((r.1, s.1) ∈ A) ||
    (r.2.all fun a => s.2.all fun b => decide (a.2 < b.2)))

private theorem constraints_iff {m n D : ℕ} {A : List (ℕ × ℕ)} {σ : Fin m → Fin n → ℕ} :
    constraints A D (certificate σ) = true ↔
      UnitOpenShopOutTreeMaxLateness.IsUnitOpenShopSchedule m n A σ ∧ ∀ k j, σ k j + 1 ≤ D := by
  simp only [constraints, certificate, writeTable, List.all_eq_true, List.forall_mem_ofFn_iff,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, Fin.val_inj, or_iff_not_imp_left, not_not]
  constructor
  · rintro ⟨⟨⟨ht, hj⟩, hm⟩, ha⟩
    exact ⟨⟨fun k i j => hm i j k k rfl, fun j k l => hj j k l, ha⟩, fun k j => ht j k⟩
  · rintro ⟨⟨hm, hj, ha⟩, ht⟩
    refine ⟨⟨⟨fun j k => ht k j, fun j _ _ he => hj j he⟩, ?_⟩, ha⟩
    rintro i j k _ rfl he
    exact hm k he

private def verify (q : UnitFlowShopPrecedenceMakespanInstance × Certificate) : Bool :=
  let i := q.1
  decide (0 < i.1) &&
    (i.2.1.all fun row => decide (row.length = i.1) && row.all fun p => decide (p = 1)) &&
    (i.2.2.1.all fun e => decide (e.1 < i.2.1.length) && decide (e.2 < i.2.1.length)) &&
    shape i.1 i.2.1.length q.2 && constraints i.2.2.1 i.2.2.2 q.2

private theorem polyVerify : PolyRaw verify := by
  unfold verify shape numbered constraints
  fun_prop

private theorem verify_iff {m D : ℕ} {P : List (List ℕ)} {A : List (ℕ × ℕ)} {w : Certificate} :
    verify ((m, P, A, D), w) = true ↔
      0 < m ∧ UnitJobs m P ∧ (∀ e ∈ A, e.1 < P.length ∧ e.2 < P.length) ∧
      (∃ σ : Fin m → Fin P.length → ℕ, w = certificate σ) ∧ constraints A D w = true := by
  simp only [verify, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, shape_iff, UnitJobs,
    and_assoc]

private theorem check_sound {m D : ℕ} {P : List (List ℕ)} {A : List (ℕ × ℕ)} {w : Certificate}
    (h : verify ((m, P, A, D), w) = true) :
    WellFormed (m, P, A, D) ∧ UnitOpenShopPrecedenceMakespanFeasible (m, P, A, D) := by
  obtain ⟨hm, hj, hb, ⟨σ, rfl⟩, ht⟩ := verify_iff.mp h
  obtain ⟨hσ, hD⟩ := constraints_iff.mp ht
  refine ⟨⟨hm, hj, hb, ?_⟩, σ, hσ, hD⟩
  let k : Fin m := ⟨0, hm⟩
  have inc {i j : Fin P.length} (hij : Relation.TransGen (Prec A) i j) : σ k i < σ k j := by
    induction hij with
    | single he => exact hσ.2.2 _ _ he k k
    | tail _ he ih => exact lt_trans ih (hσ.2.2 _ _ he k k)
  exact fun j hcycle => lt_irrefl _ (inc hcycle)

/-! ### Certificate length -/

private theorem table_length {α : Type} [inst : BitstringEncoding α] {n L B : ℕ} {f : Fin n → α}
    (hn : n ≤ L) (hf : ∀ i, (bitEncode (f i)).length ≤ B) :
    (bitEncode (writeTable f)).length ≤ L * (4 * L + 2 * B + 3) := by
  refine (length_bitEncode_list_le (m := 2 * L + 1 + B) ?_).trans ?_
  · intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    exact Nat.add_le_add (Nat.succ_le_succ (Nat.mul_le_mul_left _
      ((size_le_self i.val).trans (i.isLt.le.trans hn)))) (hf i)
  · rw [writeTable, List.length_ofFn]
    exact Nat.mul_le_mul hn (by omega)

private theorem certificate_length {m D : ℕ} {P : List (List ℕ)} {A : List (ℕ × ℕ)}
    (hj : UnitJobs m P) {σ : Fin m → Fin P.length → ℕ} (ht : ∀ k j, σ k j + 1 ≤ D) :
    (bitEncode (certificate σ)).length ≤ 25 * ((bitEncode (m, P, A, D)).length + 1) ^ 3 := by
  let L := (bitEncode (m, P, A, D)).length + 1
  have hpL : (bitEncode P).length ≤ L := by simp only [L, length_bitEncode_prod]; omega
  have hdL : D.size ≤ L := by
    simp only [L, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have hn := (PolyRaw.length_le_encode_list P).trans hpL
  have hrow (j : Fin P.length) : (bitEncode (writeTable fun k => σ k j)).length ≤
      L * (4 * L + 2 * L + 3) := by
    have hj' := List.get_mem P j
    have hm : m ≤ L := by
      rw [← (hj _ hj').1]
      have := length_bitEncode_le_of_mem hj'
      exact (PolyRaw.length_le_encode_list _).trans (by omega)
    refine table_length hm fun k => ?_
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size (Nat.le_of_succ_le (ht k j))).trans hdL
  have hpos : 1 ≤ L := Nat.succ_pos _
  have h₁ : L ≤ L * L := Nat.le_mul_of_pos_left _ hpos
  have h₂ : L * L ≤ L * L * L := Nat.le_mul_of_pos_right _ hpos
  exact (table_length hn hrow).trans (show L * (4 * L + 2 * (L * (4 * L + 2 * L + 3)) + 3)
    ≤ 25 * L ^ 3 from by nlinarith)

/-- **OPEN SHOP O|p_ij=1;prec|Cmax belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem unitOpenShopPrecedenceMakespan_mem_NP :
    unitOpenShopPrecedenceMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ UnitOpenShopPrecedenceMakespanFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list polyCanonical_nat))
      (polyCanonical_prod hc polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_prod hd polyDecodable_nat)))
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat hc))
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat hd))
    (fun x => ?_) polyVerify (fun ⟨_, _, _, _⟩ _ h => check_sound h)
    (Polynomial.C 25 * (Polynomial.X + 1) ^ 3) ?_
  · cases hx : bitDecode (α := UnitFlowShopPrecedenceMakespanInstance) x <;>
      simp [unitOpenShopPrecedenceMakespanDec, hx]
  · rintro ⟨m, P, A, D⟩ ⟨hw, σ, hσ, ht⟩
    refine ⟨certificate σ, verify_iff.mpr ⟨hw.1, hw.2.1, hw.2.2.1, ⟨σ, rfl⟩,
      constraints_iff.mpr ⟨hσ, ht⟩⟩, ?_⟩
    simpa using certificate_length (A := A) hw.2.1 ht

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopPrecedenceMakespan
