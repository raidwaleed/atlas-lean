/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeCubeCode

noncomputable section
open Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

variable {p l : ℕ}

-- The centered representative of a coordinate of a codeword.
@[expose] public def digit (e : code p l) (i : Idx p) : ℤ := (e.val i).valMinAbs

public lemma digit_cast (e : code p l) (i : Idx p) : (digit e i : ZMod l) = e.val i :=
  ZMod.coe_valMinAbs _

public lemma digit_half [NeZero l] (e : code p l) (i : Idx p) : (digit e i).natAbs ≤ l / 2 :=
  ZMod.natAbs_valMinAbs_le _

public lemma digit_size [NeZero l] (e : code p l) (i : Idx p) : (digit e i).natAbs ≤ l :=
  (digit_half e i).trans (Nat.div_le_self _ _)

variable [Fact p.Prime]

public lemma idx_pos (i : Idx p) : 0 < (i : ZMod p).val :=
  Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr i.ne_zero)

public lemma idx_neg (i : Idx p) : ((-i : Idx p) : ZMod p).val = p - (i : ZMod p).val := by
  rw [Units.val_neg, ZMod.neg_val, ite_eq_right i.ne_zero]

public lemma idx_sum_ne {a b : Idx p} (h : (a : ZMod p) + b ≠ 0) :
    (a : ZMod p).val + (b : ZMod p).val ≠ p := by
  intro he
  apply h
  apply ZMod.val_injective p
  rw [ZMod.val_add, he, Nat.mod_self, ZMod.val_zero]

public lemma word_flip {a b : Idx p} (h : (a : ZMod p) + b ≠ 0) (i : Idx p) :
    signWord (-a) (-b) i = -signWord a b i := by
  have hd : ((a / i : Idx p) : ZMod p) + ((b / i : Idx p) : ZMod p) ≠ 0 := by
    rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, ← add_div]
    exact div_ne_zero h i.ne_zero
  have hn := idx_sum_ne hd
  have ha := ZMod.val_lt ((a / i : Idx p) : ZMod p)
  have hb := ZMod.val_lt ((b / i : Idx p) : ZMod p)
  unfold signWord
  rw [neg_div, neg_div, idx_neg, idx_neg]
  split <;> split <;> omega

public lemma word_odd {a b : Idx p} (h : (a : ZMod p) + b ≠ 0) (i : Idx p) :
    signWord a b (-i) = -signWord a b i := by
  rw [← word_flip h]
  simp only [signWord, div_neg, neg_div]

private lemma code_odd (e : code p l) (i : Idx p) : e.val (-i) = -e.val i := by
  obtain ⟨e, he⟩ := e
  change e (-i) = -e i
  unfold code at he
  induction he using Submodule.span_induction with
  | mem x h =>
    obtain ⟨a, b, hab, rfl⟩ := h
    simp only [word_odd hab, Int.cast_neg]
  | zero => simp
  | add x y _ _ ihx ihy => simp only [Pi.add_apply, ihx, ihy, neg_add]
  | smul k x _ ih => simp only [Pi.smul_apply, ih, smul_neg]

public lemma digit_odd [NeZero l] (hl : Odd l) (e : code p l) (i : Idx p) :
    digit e (-i) = -digit e i := by
  apply (ZMod.valMinAbs_spec _ _).mpr
  refine ⟨by rw [Int.cast_neg, digit_cast, code_odd], ?_⟩
  rw [Set.mem_Ioc]
  have := digit_half e i
  obtain ⟨k, hk⟩ := hl
  omega

public lemma digit_sum [NeZero l] (hl : Odd l) (e : code p l) : ∑ i, digit e i = 0 := by
  have h := Fintype.sum_equiv (Equiv.neg (Idx p)) (digit e) (fun i => -digit e i)
    (fun i => by simp [digit_odd hl])
  rw [sum_neg_distrib] at h
  omega

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
