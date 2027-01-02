/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UniformMachinesReleaseMakespanDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Rat.Floor

/-!
# Uniform parallel machine scheduling with release dates belongs to NP

`uniformMachinesReleaseMakespan_mem_NP` uses a machine index and an integer start per job.
On a machine of speed `a / b`, scaling time by `a` makes every duration integral, so rounding
scaled starts down preserves both separation and release constraints.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UniformMachinesReleaseMakespan

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

section Helpers

private abbrev Inst := UniformMachinesReleaseMakespanInstance
private abbrev Job (i : Inst) := Fin i.1.1.length
private abbrev Machine (i : Inst) := Fin i.1.2.1.length
private abbrev Cert := List (ℕ × ℕ)

private def num (i : Inst) (k : Machine i) := (i.1.2.1.get k).1
private def dur (i : Inst) (k : Machine i) (t : Job i) :=
  i.1.1.get t * (i.1.2.1.get k).2

private def Valid (i : Inst) (μ : Job i → Machine i) (s : Job i → ℕ) : Prop :=
  ∀ t, release i t * num i (μ t) ≤ s t ∧
    s t + dur i (μ t) t ≤ i.1.2.2 * num i (μ t) ∧
    ∀ u, t ≠ u → μ t = μ u →
      s t + dur i (μ t) t ≤ s u ∨ s u + dur i (μ u) u ≤ s t

private theorem scaled {i : Inst} {m : ℕ} (hw : WellFormed m i) (μ : Job i → Machine i)
    (S : Job i → ℚ) (t : Job i) :
    completion i.1 μ S t * num i (μ t) = S t * num i (μ t) + dur i (μ t) t := by
  obtain ⟨ha, hb⟩ := hw.2.2.1 _ (List.get_mem _ (μ t))
  change (S t + (i.1.1.get t : ℚ) /
    ((i.1.2.1.get (μ t)).1 / ((i.1.2.1.get (μ t)).2 : ℚ))) * _ = _
  unfold num dur
  push_cast
  rw [add_mul, div_div_eq_mul_div, div_mul_cancel₀ _ (by positivity)]

private theorem integral {i : Inst} {m : ℕ} (hw : WellFormed m i) :
    UniformMachinesReleaseMakespanFeasible i ↔ ∃ μ s, Valid i μ s := by
  have pos (k : Machine i) : (0 : ℚ) < num i k := by
    exact_mod_cast (hw.2.2.1 _ (List.get_mem _ k)).1
  constructor
  · rintro ⟨μ, S, hd, h⟩
    let s (t : Job i) := ⌊S t * num i (μ t)⌋₊
    have lower (t : Job i) : (s t : ℚ) ≤ S t * num i (μ t) :=
      Nat.floor_le (mul_nonneg (le_trans (Nat.cast_nonneg _) (h t).1) (pos _).le)
    have finish (t : Job i) :
        ((s t + dur i (μ t) t : ℕ) : ℚ) ≤ completion i.1 μ S t * num i (μ t) := by
      erw [scaled hw, Nat.cast_add]
      exact add_le_add_left (lower t) _
    have sep (t u : Job i) (e : μ t = μ u) (g : completion i.1 μ S t ≤ S u) :
        s t + dur i (μ t) t ≤ s u := by
      apply Nat.le_floor
      exact (finish t).trans (by rw [e]; exact mul_le_mul_of_nonneg_right g (pos _).le)
    refine ⟨μ, s, fun t => ⟨Nat.le_floor ?_, ?_, fun u ne e =>
      (hd t u ne e).imp (sep t u e) (sep u t e.symm)⟩⟩
    · rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (h t).1 (pos _).le
    · exact_mod_cast (finish t).trans (mul_le_mul_of_nonneg_right (h t).2 (pos (μ t)).le)
  · rintro ⟨μ, s, h⟩
    let S (t : Job i) : ℚ := s t / (num i (μ t) : ℚ)
    have start (t : Job i) : S t * num i (μ t) = s t := div_mul_cancel₀ _ (pos _).ne'
    have sep (t u : Job i) (e : μ t = μ u) (g : s t + dur i (μ t) t ≤ s u) :
        completion i.1 μ S t ≤ S u := by
      apply (mul_le_mul_iff_left₀ (pos (μ t))).mp
      rw [scaled hw, start, e, start, ← e]
      exact_mod_cast g
    refine ⟨μ, S, fun t u ne e => ((h t).2.2 u ne e).imp (sep t u e) (sep u t e.symm),
      fun t => ⟨?_, ?_⟩⟩
    · apply (mul_le_mul_iff_left₀ (pos (μ t))).mp
      erw [start]
      exact_mod_cast (h t).1
    · apply (mul_le_mul_iff_left₀ (pos (μ t))).mp
      erw [scaled hw, start]
      exact_mod_cast (h t).2.1

-- An out-of-range machine index is read as machine `0`, and missing entries default to zero.
private def machine (m : ℕ) (w : Cert) (t : ℕ) : ℕ :=
  let k := (w.getD t (0, 0)).1
  if k < m then k else 0
private def start (w : Cert) (t : ℕ) : ℕ := (w.getD t (0, 0)).2
private def rate (m : ℕ) (z : Inst × Cert) (t : ℕ) : ℕ × ℕ :=
  z.1.1.2.1.getD (machine m z.2 t) (0, 0)
private def finish (m : ℕ) (z : Inst × Cert) (t : ℕ) : ℕ :=
  start z.2 t + z.1.1.1.getD t 0 * (rate m z t).2

private def verify (m : ℕ) (z : Inst × Cert) : Bool :=
  @decide (WellFormed m z.1) (by unfold WellFormed; infer_instance) &&
    (List.range z.1.1.1.length).all fun t =>
      decide (z.1.2.getD t 0 * (rate m z t).1 ≤ start z.2 t ∧
        finish m z t ≤ z.1.1.2.2 * (rate m z t).1) &&
      (List.range z.1.1.1.length).all fun u =>
        decide (t = u) || !decide (machine m z.2 t = machine m z.2 u) ||
          decide (finish m z t ≤ start z.2 u) || decide (finish m z u ≤ start z.2 t)

attribute [local fun_prop] PolyRaw.le in
private theorem polyVerify (m : ℕ) : PolyRaw (verify m) := by
  unfold verify WellFormed
  simp only [Bool.decide_and, List.decide_forall_mem]
  unfold finish rate start machine
  fun_prop

private theorem verify_iff {i : Inst} {m : ℕ} {w : Cert} {μ : Job i → Machine i} {s : Job i → ℕ}
    (hμ : ∀ t, machine m w t.val = (μ t).val) (hs : ∀ t, start w t.val = s t) :
    verify m (i, w) = true ↔ WellFormed m i ∧ Valid i μ s := by
  have hr (t : Job i) : rate m (i, w) t.val = i.1.2.1.get (μ t) := by
    rw [rate, hμ]
    exact List.getD_eq_getElem _ _ (μ t).isLt
  have hf (t : Job i) : finish m (i, w) t.val = s t + dur i (μ t) t := by
    rw [finish, hs, hr, dur, List.getD_eq_getElem _ _ t.isLt]
    rfl
  have all (P : ℕ → Prop) : (∀ t < i.1.1.length, P t) ↔ ∀ t : Job i, P t.val :=
    (Fin.forall_iff (p := fun t => P t.val)).symm
  simp only [verify, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, List.mem_range, all, hμ, hs, hr, hf,
    Fin.val_inj, and_assoc, or_assoc]
  simp only [Valid, release, num, ne_eq, imp_iff_not_or, not_not]
  rfl

private def cert {i : Inst} (μ : Job i → Machine i) (s : Job i → ℕ) : Cert :=
  List.ofFn fun t => ((μ t).val, s t)

private theorem length_cert_le {i : Inst} {μ : Job i → Machine i} {s : Job i → ℕ}
    (h : Valid i μ s) :
    (bitEncode (cert μ s)).length ≤
      (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  have hn := PolyRaw.length_le_encode_list i.1.1
  have hk := PolyRaw.length_le_encode_list i.1.2.1
  have hi : (bitEncode i).length = 2 * (2 * (bitEncode i.1.1).length + 1 +
      (2 * (bitEncode i.1.2.1).length + 1 + i.1.2.2.size)) + 1 + (bitEncode i.2).length := by
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  refine (PolyRaw.length_encode_list_le _ _ fun e he => ?_).trans
    (Nat.mul_le_mul_right _ (by rw [cert, List.length_ofFn]; omega))
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp he
  have ha : (num i (μ t)).size ≤ (bitEncode i.1.2.1).length := by
    rw [← BinaryNatEncoding.length_bitEncode]
    exact (PolyRaw.length_encode_fst_le _).trans
      (PolyRaw.length_encode_mem_le (List.get_mem _ (μ t)))
  have hs : (s t).size ≤ i.1.2.2.size + (num i (μ t)).size := by
    rw [Nat.size_le, pow_add]
    exact ((Nat.le_add_right _ _).trans (h t).2.1).trans_lt
      (Nat.mul_lt_mul'' (Nat.lt_size_self _) (Nat.lt_size_self _))
  have hμ : (μ t).val.size ≤ (μ t).val := Nat.size_le.mpr Nat.lt_two_pow_self
  have := (μ t).isLt
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  omega

end Helpers

/-- **UNIFORM PARALLEL MACHINE SCHEDULING with release dates (`Qm|r_i|C_max`) belongs to NP for
every fixed number `m ≥ 2` of machines.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem uniformMachinesReleaseMakespan_mem_NP (m : ℕ) (hm : 2 ≤ m) :
    uniformMachinesReleaseMakespanDec m ∈ Cslib.Complexity.NP
    := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed m i ∧ UniformMachinesReleaseMakespanFeasible i)
    (polyCanonical_prod (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_prod cp cn))
      (polyCanonical_list cn))
    (polyDecodable_prod (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_prod dp dn))
      (polyDecodable_list dn))
    cp dp (fun x => ?_) (polyVerify m) (fun i w h => ?_)
    (Polynomial.X * (2 * Polynomial.X + 1)) ?_
  · unfold uniformMachinesReleaseMakespanDec
    cases bitDecode (α := Inst) x <;> simp
  · have hw : WellFormed m i := by
      simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    have ok (t : Job i) : machine m w t.val < i.1.2.1.length := by
      rw [hw.2.1]
      simp only [machine]
      split <;> omega
    exact ⟨hw, (integral hw).mpr ⟨fun t => ⟨_, ok t⟩, fun t => start w t.val,
      ((verify_iff (fun _ => rfl) fun _ => rfl).mp h).2⟩⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨μ, s, h⟩ := (integral hw).mp hf
    refine ⟨cert μ s, (verify_iff (fun t => ?_) fun t => ?_).mpr ⟨hw, h⟩,
      by simpa using length_cert_le h⟩
    · simp [machine, cert, t.isLt, (μ t).isLt.trans_eq hw.2.1]
    · simp [start, cert, t.isLt]

end MetaMathlibExt.Complexity.NPComplete.UniformMachinesReleaseMakespan
