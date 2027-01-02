/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RobotFlowShopConstantTransportDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# F2;R1|t_j=T|C_max belongs to NP

This module proves `robotFlowShopConstantTransport_mem_NP`: the decision problem `F2;R1|tⱼ=T|C_max`,
a two-machine flow shop whose jobs one robot carries from the first machine to the second in the
same time `T`, belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopConstantTransport

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open FlowShopScheduling (len)

private abbrev Inst := RobotFlowShopConstantTransportInstance

-- A certificate: the start times `(σ(M₁, j), σ(robot, j), σ(M₂, j))` of every job `j`, in the order
-- of the instance.
private abbrev Cert := List (ℕ × ℕ × ℕ)

/-! ### The check -/

-- `S` lists one triple per job. Every job rides the robot after its work on `M₁`, starts on `M₂`
-- after its ride and ends by the bound. On each of `M₁`, the robot and `M₂`, one of any two jobs
-- ends no later than the other starts.
private abbrev Valid (i : Inst) (S : Cert) : Prop :=
  S.length = i.1.length ∧
    (∀ x ∈ i.1.zip S, x.2.1 + x.1.1 ≤ x.2.2.1 ∧ x.2.2.1 + i.2.1 ≤ x.2.2.2 ∧
      x.2.2.2 + x.1.2 ≤ i.2.2) ∧
    (i.1.zip S).Pairwise fun x y =>
      (x.2.1 + x.1.1 ≤ y.2.1 ∨ y.2.1 + y.1.1 ≤ x.2.1) ∧
      (x.2.2.1 + i.2.1 ≤ y.2.2.1 ∨ y.2.2.1 + i.2.1 ≤ x.2.2.1) ∧
      (x.2.2.2 + x.1.2 ≤ y.2.2.2 ∨ y.2.2.2 + y.1.2 ≤ x.2.2.2)

attribute [local fun_prop] PolyRaw.le

private theorem polyValid : PolyRaw fun z : Inst × Cert => decide (Valid z.1 z.2) := by
  have hz : PolyRaw fun z : Inst × Cert => z.1.1.zip z.2 :=
    (PolyRaw.pair (by fun_prop) (by fun_prop)).comp PolyRaw.zip
  have hp := PolyRaw.listPairwise (R := fun (z : Inst × Cert) x y =>
    (decide (x.2.1 + x.1.1 ≤ y.2.1) || decide (y.2.1 + y.1.1 ≤ x.2.1)) &&
      ((decide (x.2.2.1 + z.1.2.1 ≤ y.2.2.1) || decide (y.2.2.1 + z.1.2.1 ≤ x.2.2.1)) &&
      (decide (x.2.2.2 + x.1.2 ≤ y.2.2.2) || decide (y.2.2.2 + y.1.2 ≤ x.2.2.2))))
    hz (by fun_prop)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
  simp only [Valid, Bool.decide_and, List.decide_forall_mem]
  fun_prop

-- The start times `σ` pass the check exactly when `σ` meets the three conditions that
-- `RobotFlowShopConstantTransportFeasible i` asks of a schedule of `M₁`, the robot and `M₂`.
private theorem valid_ofFn {i : Inst} {σ : Fin 3 → Fin (toFlowShop i).2.1.length → ℕ} :
    Valid i (List.ofFn fun j => (σ 0 j, σ 1 j, σ 2 j)) ↔
      (∀ (p : Fin 3) j, σ p j + len (toFlowShop i) p j ≤ i.2.2) ∧
      (∀ (p : Fin 3) j k, j ≠ k → σ p j + len (toFlowShop i) p j ≤ σ p k ∨
        σ p k + len (toFlowShop i) p k ≤ σ p j) ∧
      ∀ (p : Fin 3) (hp : p.1 + 1 < 3) j, σ p j + len (toFlowShop i) p j ≤ σ ⟨p.1 + 1, hp⟩ j := by
  have hj (j : Fin (toFlowShop i).2.1.length) : j.1 < i.1.length := by
    simpa [toFlowShop] using j.2
  have hz : i.1.zip (List.ofFn fun j => (σ 0 j, σ 1 j, σ 2 j)) =
      List.ofFn fun j => (i.1[j.1]'(hj j), σ 0 j, σ 1 j, σ 2 j) :=
    List.ext_getElem (by simp [toFlowShop]) (by simp)
  have h₀ (j) : len (toFlowShop i) (0 : Fin 3) j = (i.1[j.1]'(hj j)).1 := by
    simp [len, toFlowShop, hj j]
  have h₁ (j) : len (toFlowShop i) (1 : Fin 3) j = i.2.1 := by simp [len, toFlowShop, hj j]
  have h₂ (j) : len (toFlowShop i) (2 : Fin 3) j = (i.1[j.1]'(hj j)).2 := by
    simp [len, toFlowShop, hj j]
  have hF (P : Fin 3 → Prop) : (∀ p, P p) ↔ P 0 ∧ P 1 ∧ P 2 := by simp [Fin.forall_fin_succ]
  simp only [Valid, hz, List.forall_mem_ofFn_iff, List.pairwise_ofFn, hF, h₀, h₁, h₂]
  constructor
  · rintro ⟨-, h, hp⟩
    refine ⟨⟨fun j => ?_, fun j => ?_, fun j => (h j).2.2⟩, ⟨fun j k hjk => ?_, fun j k hjk => ?_,
      fun j k hjk => ?_⟩, fun _ j => (h j).1, fun _ j => (h j).2.1, fun hp => by simp at hp⟩
    · have := h j; omega
    · have := h j; omega
    all_goals rcases hjk.lt_or_gt with l | l <;> have := hp l <;> omega
  · rintro ⟨⟨-, -, h⟩, ⟨s₀, s₁, s₂⟩, p₀, p₁, -⟩
    exact ⟨by simp [toFlowShop], fun j => ⟨p₀ (by simp) j, p₁ (by simp) j, h j⟩,
      fun j k hjk => ⟨s₀ j k hjk.ne, s₁ j k hjk.ne, s₂ j k hjk.ne⟩⟩

/-! ### Membership in NP -/

/-- **F2;R1|t_j=T|C_max belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem robotFlowShopConstantTransport_mem_NP :
    robotFlowShopConstantTransportDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ RobotFlowShopConstantTransportFeasible i)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) (polyCanonical_prod cn cn))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) (polyDecodable_prod dn dn))
    (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn)))
    (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn)))
    (fun x => ?_) polyValid (fun i S h => ?_)
    (Polynomial.X * (Polynomial.C 10 * Polynomial.X + 5)) ?_
  · cases hx : bitDecode (α := Inst) x <;> simp [robotFlowShopConstantTransportDec, hx]
  · have h := of_decide_eq_true h
    have hl : (toFlowShop i).2.1.length = S.length := by simp [toFlowShop, h.1]
    refine ⟨trivial, fun p j => ![(S.get (j.cast hl)).1, (S.get (j.cast hl)).2.1,
      (S.get (j.cast hl)).2.2] p, valid_ofFn.mp ?_⟩
    convert h
    exact List.ext_getElem (by simp [hl]) (by simp)
  · rintro i ⟨-, σ, h⟩
    refine ⟨List.ofFn fun j => (σ (0 : Fin 3) j, σ (1 : Fin 3) j, σ (2 : Fin 3) j),
      decide_eq_true (valid_ofFn.mpr h), ?_⟩
    -- Every start time is at most the bound, and there are as many triples as jobs.
    have hK := (PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i)
    have hn := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
    have ht (p : Fin 3) (j) : (bitEncode (σ p j)).length ≤ (bitEncode i).length :=
      (PolyRaw.length_encode_nat_mono ((Nat.le_add_right _ _).trans (h.1 p j))).trans hK
    refine (PolyRaw.length_encode_list_le _ (5 * (bitEncode i).length + 2) ?_).trans ?_
    · refine List.forall_mem_ofFn_iff.mpr fun j => ?_
      rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod]
      dsimp only
      have := ht 0 j
      have := ht 1 j
      have := ht 2 j
      omega
    · simp only [List.length_ofFn, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_ofNat]
      exact Nat.mul_le_mul (by simpa [toFlowShop] using hn) (by omega)

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopConstantTransport
