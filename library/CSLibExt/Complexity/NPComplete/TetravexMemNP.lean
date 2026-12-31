/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TetravexDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD

/-!
# Tetravex belongs to NP

The certificate lists positions in tile order.
Two nested passes over the paired lists compare the touching labels of neighbours.
The passes never iterate up to the binary side length on malformed inputs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Tetravex

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Tile := ℕ × ℕ × ℕ × ℕ
private abbrev Point := ℕ × ℕ

-- Compare the two labels only for a step along the first coordinate.
private def edge (x y x' y' a b : ℕ) : Bool :=
  !(decide (x + 1 = x') && decide (y = y')) || decide (a = b)

private def agree (t : Tile) (p : Point) (u : Tile) (q : Point) : Bool :=
  edge p.1 p.2 q.1 q.2 t.2.1 u.2.2.2 && edge p.2 p.1 q.2 q.1 t.2.2.1 u.1

private def check (n : ℕ) (ts : List Tile) (ps : List Point) : Bool :=
  decide (ts.length = n * n) && decide ps.Nodup &&
    ps.all (fun p => decide (p.1 < n) && decide (p.2 < n)) &&
    (decide (ts.length = ps.length) && (ts.zip ps).all fun a =>
      (ts.zip ps).all fun b => agree a.1 a.2 b.1 b.2)

/-! ### Inverting the placement -/

private theorem edge_iff (x y x' y' a b : ℕ) :
    edge x y x' y' a b = true ↔ (x + 1 = x' → y = y' → a = b) := by
  simp [edge]
  tauto

private theorem check_ofFn (n : ℕ) (ts : List Tile) (g : Fin ts.length → Point) :
    check n ts (List.ofFn g) = true ↔
      ts.length = n * n ∧ Function.Injective g ∧ (∀ j, (g j).1 < n ∧ (g j).2 < n) ∧
      ∀ j k, ((g j).1 + 1 = (g k).1 → (g j).2 = (g k).2 → ts[j.val].2.1 = ts[k.val].2.2.2) ∧
        ((g j).2 + 1 = (g k).2 → (g j).1 = (g k).1 → ts[j.val].2.2.1 = ts[k.val].1) := by
  have hz : ts.zip (List.ofFn g) = List.ofFn (fun j => (ts[j.val], g j)) := by
    apply List.ext_getElem <;> simp
  simp [check, hz, List.nodup_ofFn, List.mem_ofFn, List.all_eq_true, agree, edge_iff, and_assoc]

private theorem sound {n : ℕ} {ts : List Tile} {ps : List Point} (hc : check n ts ps = true) :
    WellFormed (n, ts) ∧ TetravexFeasible (n, ts) := by
  have hl : ts.length = ps.length := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.2.1
  let g : Fin ts.length → Point := fun j => ps[j.val]'(hl ▸ j.isLt)
  have hps : ps = List.ofFn g := by
    apply List.ext_getElem (by simp [hl])
    intros
    simp [g]
  rw [hps, check_ofFn] at hc
  obtain ⟨hw, hinj, hb, hadj⟩ := hc
  let loc : Fin ts.length → Fin n × Fin n := fun j =>
    (⟨(g j).1, (hb j).1⟩, ⟨(g j).2, (hb j).2⟩)
  have bij : Function.Bijective loc := by
    refine (Fintype.bijective_iff_injective_and_card loc).2 ⟨fun j k h => hinj ?_, by simp [hw]⟩
    exact congrArg (fun p : Fin n × Fin n => (p.1.val, p.2.val)) h
  let e := Equiv.ofBijective loc bij
  have atPos (p : Fin n × Fin n) : g (e.symm p) = (p.1.val, p.2.val) :=
    congrArg (fun q : Fin n × Fin n => (q.1.val, q.2.val)) (e.apply_symm_apply p)
  let f (x y : ℕ) := if h : x < n ∧ y < n then (e.symm (⟨x, h.1⟩, ⟨y, h.2⟩)).val else 0
  have tile (x y : ℕ) (hx : x < n) (hy : y < n) :
      ts.getD (f x y) (0, 0, 0, 0) = ts[(e.symm (⟨x, hx⟩, ⟨y, hy⟩)).val] := by
    simp only [f, dite_eq_left (And.intro hx hy), List.getD_eq_getElem _ _ (Fin.isLt _)]
  refine ⟨hw, f, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    simp only [f, dite_eq_left (And.intro hx hy), Fin.isLt]
  · intro x hx y hy x' hx' y' hy' he
    simp only [f, dite_eq_left (And.intro hx hy), dite_eq_left (And.intro hx' hy')] at he
    simpa using e.symm.injective (Fin.ext he)
  · intro x y hx hy
    have hx₀ : x < n := Nat.lt_of_succ_lt hx
    rw [tile x y hx₀ hy, tile _ _ hx hy]
    have h := (hadj (e.symm (⟨x, hx₀⟩, ⟨y, hy⟩)) (e.symm (⟨x + 1, hx⟩, ⟨y, hy⟩))).1
    rw [atPos, atPos] at h
    exact h rfl rfl
  · intro x y hx hy
    have hy₀ : y < n := Nat.lt_of_succ_lt hy
    rw [tile x y hx hy₀, tile _ _ hx hy]
    have h := (hadj (e.symm (⟨x, hx⟩, ⟨y, hy₀⟩)) (e.symm (⟨x, hx⟩, ⟨y + 1, hy⟩))).2
    rw [atPos, atPos] at h
    exact h rfl rfl

private theorem complete {n : ℕ} {ts : List Tile} (hw : WellFormed (n, ts))
    (hf : TetravexFeasible (n, ts)) : ∃ ps, check n ts ps = true := by
  change ts.length = n * n at hw
  obtain ⟨f, hb, hi, hh, hv⟩ := hf
  let idx : Fin n × Fin n → Fin ts.length := fun p =>
    ⟨f p.1 p.2, hb _ p.1.isLt _ p.2.isLt⟩
  have bij : Function.Bijective idx := by
    refine (Fintype.bijective_iff_injective_and_card idx).2 ⟨fun p q h => ?_, by simp [hw]⟩
    obtain ⟨hx, hy⟩ := hi _ p.1.isLt _ p.2.isLt _ q.1.isLt _ q.2.isLt (congrArg Fin.val h)
    exact Prod.ext (Fin.ext hx) (Fin.ext hy)
  let e := Equiv.ofBijective idx bij
  let g (j : Fin ts.length) : Point := ((e.symm j).1, (e.symm j).2)
  have tile (j : Fin ts.length) : ts.getD (f (g j).1 (g j).2) (0, 0, 0, 0) = ts[j.val] := by
    have he : f (g j).1 (g j).2 = j.val := congrArg Fin.val (e.apply_symm_apply j)
    rw [he, List.getD_eq_getElem _ _ j.isLt]
  refine ⟨List.ofFn g, (check_ofFn n ts g).2 ⟨hw, ?_, fun j =>
    ⟨(e.symm j).1.isLt, (e.symm j).2.isLt⟩, fun j k => ?_⟩⟩
  · intro j k h
    exact e.symm.injective
      (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
  · rw [← tile j, ← tile k]
    constructor
    · intro hx hy
      rw [← hx, ← hy]
      exact hh _ _ (hx.symm ▸ (e.symm k).1.isLt) (e.symm j).2.isLt
    · intro hy hx
      rw [← hy, ← hx]
      exact hv _ _ (e.symm j).1.isLt (hy.symm ▸ (e.symm k).2.isLt)

/-! ### Certificate length and membership -/

private theorem short {n : ℕ} {ts : List Tile} {ps : List Point} (hc : check n ts ps = true) :
    (bitEncode ps).length ≤ 3 * (bitEncode (n, ts)).length ^ 2 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨-, hb⟩, hl, -⟩ := hc
  have hp := Cslib.Complexity.PolyTimeKit.length_bitEncode_list_le (l := ps) (m := 3 * n.size + 1)
    fun p hp => by
      have h₁ := Nat.size_le_size (hb p hp).1.le
      have h₂ := Nat.size_le_size (hb p hp).2.le
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      omega
  have ht := PolyRaw.length_le_encode_list ts
  rw [PolyRaw.encode_pair, List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

attribute [local fun_prop] PolyRaw.zip in
private theorem polyCheck :
    PolyRaw fun q : TetravexInstance × List Point => check q.1.1 q.1.2 q.2 := by
  simp only [check, agree, edge, ← List.dedup_eq_self]
  fun_prop

/-- **TETRAVEX belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem tetravex_mem_NP :
    tetravexDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_prod cn cn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw (α := TetravexInstance) (β := List Point)
    (polyCanonical_prod cn (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cp))))
    (polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dp))))
    (polyCanonical_list cp) (polyDecodable_list dp)
    (P := fun i => WellFormed i ∧ TetravexFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound h) (3 * Polynomial.X ^ 2) fun i h => ?_
  · cases h : bitDecode (α := TetravexInstance) x <;> simp [tetravexDec, h]
  · obtain ⟨ps, hc⟩ := complete h.1 h.2
    exact ⟨ps, hc, by simpa using short hc⟩

end MetaMathlibExt.Complexity.NPComplete.Tetravex
