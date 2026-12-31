/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.QSATKComplete.Blocks
import CSLibExt.Complexity.KeyTheorems.QSATKComplete.Circuit
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Hardness of QSAT at every positive level

An extra bit makes each block nonempty even when the witness bound vanishes. A mask
specifies the length of the data word. This coding works for universal as well as
existential blocks. The compiled matrix uses no additional quantified variables.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.QSATKComplete

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.Classes

private abbrev Bits := List Bool
private abbrev width (h : ℕ) := 2 * h + 1

private def unpack (h : ℕ) (w : Bits) : Bits :=
  (w.take h).take (((w.drop h).take h).count true)

private theorem unpack_le (h : ℕ) (w : Bits) : (unpack h w).length ≤ h := by
  simp only [unpack, List.length_take]
  omega

private theorem unpack_onto (h : ℕ) (v : Bits) (hv : v.length ≤ h) :
    ∃ w : Bits, w.length = width h ∧ unpack h w = v := by
  let data := v ++ List.replicate (h - v.length) false
  let mask := List.replicate v.length true ++ List.replicate (h - v.length) false
  have hd : data.length = h := by simp [data, Nat.add_sub_of_le hv]
  have hm : mask.length = h := by simp [mask, Nat.add_sub_of_le hv]
  have hc : mask.count true = v.length := by simp [mask, List.count_append, List.count_replicate]
  refine ⟨data ++ (mask ++ [false]), ?_, ?_⟩
  · simp only [List.length_append, hd, hm, List.length_cons, List.length_nil, width]
    omega
  · unfold unpack
    rw [← hd, List.take_left, List.drop_left, hd, ← hm, List.take_left, hc]
    exact List.take_left

private def unpackAll (h : ℕ) : ℕ → Bits → List Bits
  | 0, _ => []
  | k + 1, w => unpack h (w.take (width h)) :: unpackAll h k (w.drop (width h))

section Complexity

variable {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]
  {h : α → ℕ} {w : α → Bits}

private theorem poly_take (hw : IsPolyTime w) (hh : UPoly h) :
    IsPolyTime fun a => (w a).take (h a) :=
  isPolyTime_congr (isPolyTime_take hw hh) fun _ => by rw [List.length_replicate]

private theorem poly_drop (hw : IsPolyTime w) (hh : UPoly h) :
    IsPolyTime fun a => (w a).drop (h a) :=
  isPolyTime_congr (isPolyTime_drop hw hh) fun _ => by rw [List.length_replicate]

private theorem poly_weight (hw : IsPolyTime w) : UPoly fun a => (w a).count true := by
  let f := fun (_ : α) (b : Bool) (n : ℕ) => if b then n + 1 else n
  have e (a : α) (l : Bits) : l.foldr (f a) 0 = l.count true := by
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simp [f, ih]
  have hn : UPoly fun q : α × List Unit × Bool => q.2.1.length :=
    upoly_length (isPolyTime_prod_snd.comp isPolyTime_prod_fst)
  refine UPoly.congr (upoly_foldr_drop (f := f) hw (UPoly.ite
    (isPolyTime_prod_snd.comp isPolyTime_prod_snd) (hn.add (upoly_const 1)) hn)
    (upoly_const 0) (upoly_length hw) ?_) (fun a => e a _)
  intro a j
  rw [e a]
  exact List.count_le_length.trans (by rw [List.length_drop]; omega)

private theorem poly_unpackAll (hh : UPoly h) (hw : IsPolyTime w) (k : ℕ) :
    IsPolyTime fun a => unpackAll (h a) k (w a) := by
  have hd : UPoly fun a => width (h a) := ((upoly_const 2).mul hh).add (upoly_const 1)
  induction k generalizing w with
  | zero => exact isPolyTime_fun_const []
  | succ k ih =>
    have hb := poly_take hw hd
    have hu := poly_take (poly_take hb hh) (poly_weight (poly_take (poly_drop hb hh) hh))
    exact (isPolyTime_fun_pair hu (ih (poly_drop hw hd))).comp isPolyTime_list_cons

end Complexity

private def runs (d : ℕ) : ℕ → Bool → ℕ → List (Bool × ℕ)
  | 0, _, _ => []
  | k + 1, e, s => (List.range' s d).map (Prod.mk e) ++ runs d k (!e) (s + d)

private theorem runs_labels (d k : ℕ) (e : Bool) (s : ℕ) :
    (runs d k e s).map Prod.snd = List.range' s (k * d) := by
  induction k generalizing s e with
  | zero => simp [runs]
  | succ k ih =>
    rw [runs, List.map_append, ih, List.map_map]
    change (List.range' s d).map id ++ _ = _
    rw [List.map_id, List.range'_append_1, Nat.succ_mul, Nat.add_comm d (k * d)]

private theorem runs_length (d k : ℕ) (e : Bool) (s : ℕ) : (runs d k e s).length = k * d := by
  simpa only [List.length_map, List.length_range'] using congrArg List.length (runs_labels d k e s)

private theorem runs_head (d k : ℕ) (e : Bool) (s : ℕ) (hd : 0 < d) :
    (runs d (k + 1) e s).head?.map Prod.fst = some e := by
  cases d with
  | zero => contradiction
  | succ d => rw [runs, List.range'_succ]; rfl

private theorem runs_count (d k : ℕ) (e : Bool) (s : ℕ) (hd : 0 < d) :
    blockCount (runs d k e s) = k := by
  induction k generalizing s e with
  | zero => rfl
  | succ k ih =>
    rw [runs, count_run, ih, Nat.add_comm]
    · intro h
      have := congrArg List.length h
      simp only [List.length_range', List.length_nil] at this
      omega
    · cases k with
      | zero => simp [runs]
      | succ k => rw [runs_head _ _ _ _ hd]; simp

private theorem poly_runs {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]
    {s d : α → ℕ} (hd : UPoly d) (hs : UPoly s) (k : ℕ) (e : Bool) :
    IsPolyTime fun a => runs (d a) k e (s a) := by
  induction k generalizing e s with
  | zero => exact isPolyTime_fun_const []
  | succ k ih =>
    have hb : IsPolyTime fun a => (List.range' (s a) (d a)).map (Prod.mk e) := by
      simp only [List.range'_eq_map_range, List.map_map, Function.comp_def]
      refine isPolyTime_map_unary_range hd (isPolyTime_fun_pair (isPolyTime_fun_const e) ?_)
      exact UPoly.binaryOutput
        ((UPoly.comp isPolyTime_prod_fst hs).add (upoly_length isPolyTime_prod_snd))
    exact (isPolyTime_fun_pair hb (ih (hs.add hd) (!e))).comp isPolyTime_list_append

private theorem write_run (s : ℕ) (w : Bits) (a : ℕ → Bool) :
    (List.range (s + w.length)).map (putBits (List.range' s w.length) w a) =
      (List.range s).map a ++ w := by
  induction w generalizing s a with
  | nil => simp [putBits]
  | cons b w ih =>
    rw [List.length_cons, List.range'_succ, show s + (w.length + 1) = s + 1 + w.length by omega]
    change (List.range _).map (putBits _ w (Function.update a s b)) = _
    rw [ih, List.range_succ, List.map_append, List.map_singleton, Function.update_self]
    have hu : (List.range s).map (Function.update a s b) = (List.range s).map a := by
      refine List.map_congr_left fun i hi => Function.update_of_ne ?_ _ _
      exact (List.mem_range.mp hi).ne
    rw [hu, List.append_assoc]
    rfl

private theorem runs_iff (b : ℕ → ℕ) (x : Bits) (A : List QBFMatrixGate) (k : ℕ)
    (e : Bool) (s : ℕ) (a : ℕ → Bool) (R : Bits × List Bits → Bool)
    (hA : ∀ (z : Bits) (a' : ℕ → Bool), z.length = k * width (b x.length) →
      (List.range (s + k * width (b x.length))).map a' = (List.range s).map a ++ z →
      ((qbfCircuitEval A a').getLast? = some true ↔ R (x, unpackAll (b x.length) k z) = true)) :
    EvalQBFK (runs (width (b x.length)) k e s) A a ↔ AltQuant b k e R x := by
  induction k generalizing e s a R with
  | zero =>
    rw [runs, EvalQBFK, AltQuant]
    exact hA [] a (by simp) (by simp)
  | succ k ih =>
    let h := b x.length
    let d := width h
    rw [runs, eval_run, alt_succ, List.length_range']
    refine chooseWord_onto (unpack h) (fun w _ => unpack_le h w) (unpack_onto h) ?_
    intro w hw
    refine ih _ _ _ _ ?_
    intro z a' hz he
    have ha := write_run s w a
    rw [hw] at ha
    rw [ha, List.append_assoc] at he
    have he' : (List.range (s + (k + 1) * d)).map a' = (List.range s).map a ++ (w ++ z) := by
      rw [Nat.succ_mul, Nat.add_comm (k * d), ← Nat.add_assoc]
      exact he
    have hl : (w ++ z).length = (k + 1) * d := by
      rw [List.length_append, hz, hw, Nat.succ_mul, Nat.add_comm]
    specialize hA (w ++ z) a' hl he'
    rw [unpackAll, ← hw, List.take_left, List.drop_left] at hA
    exact hA

/-- At each positive level, every language in that existential level reduces in polynomial
time to true circuit QBFs having exactly that number of blocks. -/
public theorem qsat_hard (k : ℕ) (L : DecisionProblem) (hL : L ∈ SigmaK (k + 1)) :
    Cslib.CookLevin.PolyManyOneRed L (qsatKDec (k + 1)) := by
  obtain ⟨p, R, hR, hL⟩ := hL
  let b := fun n => p.eval n
  let d := fun x : Bits => width (b x.length)
  let m := fun x => (k + 1) * d x
  let V := fun q : Bits × Bits => R (q.1, unpackAll (b q.1.length) (k + 1) q.2)
  have hb : UPoly fun x : Bits => b x.length := (upoly_length isPolyTime_bits_id).evalPolynomial p
  have hd : UPoly d := ((upoly_const 2).mul hb).add (upoly_const 1)
  have hm : UPoly m := (upoly_const (k + 1)).mul hd
  have hV : IsPolyTime V := (isPolyTime_fun_pair isPolyTime_prod_fst
    (poly_unpackAll (UPoly.comp isPolyTime_prod_fst hb) isPolyTime_prod_snd (k + 1))).comp hR
  obtain ⟨A, hA, hs⟩ := exists_matrix hV hm
  refine ⟨fun x => bitEncode (runs (d x) (k + 1) true 0, A x),
    (isPolyTime_fun_pair (poly_runs hd (upoly_const 0) (k + 1) true) hA).comp PHCollapse.polyEncode,
    fun x => ?_⟩
  obtain ⟨hv, hw, he⟩ := hs x
  have hpos : 0 < d x := Nat.succ_pos _
  have ht : EvalQBFK (runs (d x) (k + 1) true 0) (A x) (fun _ => false) ↔ L x := by
    rw [hL]
    refine runs_iff b x (A x) _ _ _ _ R ?_
    intro z a _ ha
    simp only [Nat.zero_add, List.range_zero, List.map_nil, List.nil_append] at ha
    have hbits : (List.ofFn fun i : Fin (m x) => a i.val) = z := by
      rw [← ha]
      apply List.ext_getElem
      · simp only [List.length_ofFn, List.length_map, List.length_range, m, d]
      · intro j hj hk
        rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    rw [he, hbits, Option.some.injEq]
  apply Bool.eq_iff_iff.mpr
  simp only [qsatKDec, bitDecode_bitEncode, decide_eq_true_eq, runs_head _ _ _ _ hpos,
    runs_length, runs_labels, runs_count _ _ _ _ hpos, ← List.range_eq_range', ht]
  exact ⟨fun h => ⟨trivial, List.Perm.refl _, hv, hw, trivial, h⟩, fun h => h.2.2.2.2.2⟩

end MetaMathlibExt.Complexity.KeyTheorems.QSATKComplete
