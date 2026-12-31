/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolyTimeCircuits.Tableau
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryAddresses
import CSLibExt.Computability.Complexity.PolynomialEncoding.FixedLoops

/-!
# Uniform generation of the gates of a machine tableau

For a fixed machine and coding, compute the tag and references of a single gate at a unary
address, then enumerate the circuit. Only the stack height, time, input and addresses vary.
The machine tables are used only at a bounded number of indices, independent of the input.
-/

namespace Cslib.Complexity.PolyTimeCircuits.Tableau

open _root_.Turing MetaMathlibExt MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.CookLevin.Situation Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.Classes

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

-- A branch needs a total algorithm, but agreement only on the inputs reaching it.
private def On (P : α → Prop) (f : α → β) :=
  ∃ g, IsPolyTime g ∧ ∀ a, P a → g a = f a

variable {P : α → Prop} {f g : α → β}

private theorem On.of (hg : IsPolyTime g) (h : ∀ a, P a → g a = f a) : On P f :=
  ⟨g, hg, h⟩

private theorem On.total (h : On (fun _ => True) f) : IsPolyTime f := by
  obtain ⟨_, hg, he⟩ := h
  exact isPolyTime_congr hg fun a => he a trivial

private theorem On.map {γ : Type} [BitstringEncoding γ] {u : α → γ} (hu : On P u)
    {v : γ → β} (hv : IsPolyTime v) (he : ∀ a, P a → v (u a) = f a) : On P f := by
  obtain ⟨_, hg, h⟩ := hu
  exact On.of (hg.comp hv) fun a ha => by rw [Function.comp_apply, h a ha, he a ha]

variable [Inhabited α] [PolyDecode α]

private theorem On.branch {c : α → Prop} [DecidablePred c]
    (hc : IsPolyTime fun a => decide (c a))
    (hy : On (fun a => P a ∧ c a) f) (hn : On (fun a => P a ∧ ¬ c a) f) : On P f := by
  obtain ⟨_, hg, h⟩ := hy
  obtain ⟨_, hg', h'⟩ := hn
  refine On.of (isPolyTime_fun_ite hc hg hg') fun a ha => ?_
  by_cases e : c a
  · simpa only [e, decide_true, ↓reduceIte] using h a ⟨ha, e⟩
  · simpa only [e, decide_false, Bool.false_eq_true, ↓reduceIte] using h' a ⟨ha, e⟩

private theorem On.fixed [Inhabited β] {n : α → ℕ} (hn : UPoly n) (b : ℕ)
    (hb : ∀ a, P a → n a < b) (h : ∀ i, On (fun a => P a ∧ n a = i) f) : On P f := by
  induction b generalizing P with
  | zero =>
    exact On.of (isPolyTime_fun_const default) fun a ha => (Nat.not_lt_zero _ (hb a ha)).elim
  | succ b ih =>
    refine On.branch (isPolyTime_ueq hn (upoly_const b)) (h b) (ih ?_ ?_)
    · rintro a ⟨ha, hne⟩
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (hb a ha)) hne
    · intro i
      obtain ⟨_, hg, he⟩ := h i
      exact On.of hg fun a ha => he a ⟨ha.1.1, ha.2⟩

private theorem poly_cons {x : α → ℕ} {l : α → List ℕ} (hx : UPoly x) (hl : IsPolyTime l) :
    IsPolyTime fun a => x a :: l a :=
  (isPolyTime_fun_pair hx.binaryOutput hl).comp isPolyTime_list_cons

private theorem poly_fixedMap (l : List ℕ) {u : α → ℕ → ℕ} (hu : ∀ i, UPoly (u · i)) :
    IsPolyTime fun a => l.map (u a) :=
  (PolyRaw.map_fixed l (f := u) fun i _ => PolyRaw.of_decoder PolyDecode.isPolyTime_decodeD
    decodeD_bitEncode (hu i).binaryOutput).isPolyTime

variable {M : FinTM2} (E : Enc M) {H p s r : α → ℕ}

private theorem poly_sit (hh : UPoly H) (hr : UPoly r) (t : ℕ) :
    IsPolyTime fun a => (sit E (H a) t).map (r a + ·) := by
  unfold sit
  simp only [List.map_cons]
  refine poly_cons (hr.add (upoly_const _)) ?_
  induction List.range E.KK with
  | nil => exact isPolyTime_fun_const []
  | cons k l ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_map, Function.comp_def]
    refine (isPolyTime_fun_pair (poly_fixedMap _ (fun j => ?_)) ih).comp isPolyTime_list_append
    exact hr.add (((upoly_const E.A0).add
      ((((upoly_const k).mul hh).add (upoly_const j)).mul (upoly_const E.g))).add (upoly_const _))

private theorem poly_switch {x y : α → ℕ} (hx : UPoly x) (hy : UPoly y) (hs : UPoly s) :
    IsPolyTime fun a => (if x a = y a then Term.on else Term.off).refs (s a) (r a) := by
  refine isPolyTime_congr (isPolyTime_fun_ite (isPolyTime_ueq hx hy)
    (hs.binaryOutput.comp isPolyTime_list_singleton) (isPolyTime_fun_const [0])) (fun a => ?_)
  by_cases e : x a = y a <;> simp [e, Term.refs]

private theorem poly_term (hh : UPoly H) (hp : UPoly p) (hs : UPoly s) (hr : UPoly r)
    (t : ℕ) (hw : ∀ a, P a → p a < width E (H a)) :
    On P fun a => (term E (H a) (p a) t).refs (s a) (r a) := by
  refine On.branch (isPolyTime_ult hp (upoly_const E.A0)) ?_ ?_
  · exact On.of (poly_switch (r := r) (upoly_const (E.na t)) hp hs) fun a ha => by
      rw [term, ite_eq_left ha.2]
  have hc := (hp.sub (upoly_const E.A0)).div (upoly_const E.g)
  have hk : UPoly fun a => kOf E (H a) (p a) := hc.div hh
  have hj : UPoly fun a => jOf E (H a) (p a) := hc.mod hh
  have hx : UPoly fun a => xOf E (p a) := (hp.sub (upoly_const E.A0)).mod (upoly_const E.g)
  refine On.fixed hk E.KK (fun a ha => (decode_lt E (hw a ha.1) ha.2).1) fun k => ?_
  refine On.branch (isPolyTime_ult hj (upoly_const (E.pl t k))) ?_ ?_
  · refine On.fixed hj (E.pl t k) (fun a ha => ha.2) fun j => ?_
    refine On.of (poly_switch (r := r) (upoly_const (E.pu t k j)) hx hs) ?_
    rintro a ⟨⟨⟨⟨_, ha⟩, hk⟩, hl⟩, hj⟩
    rw [term, ite_eq_right ha, hk, ite_eq_left hl, hj]
  refine On.branch (isPolyTime_ult hj ((hh.sub (upoly_const (max (E.pl t k) (E.cn t k)))).add
    (upoly_const (E.pl t k)))) ?_ ?_
  · have hz := (hj.sub (upoly_const (E.pl t k))).add (upoly_const (E.cn t k))
    have hq := ((upoly_const E.A0).add ((((upoly_const k).mul hh).add hz).mul
      (upoly_const E.g))).add hx
    refine On.of (poly_cons hs ((hr.add hq).binaryOutput.comp isPolyTime_list_singleton)) ?_
    rintro a ⟨⟨⟨⟨_, ha⟩, hk⟩, hl⟩, hc⟩
    rw [term, ite_eq_right ha, hk, ite_eq_right hl, ite_eq_left hc]
    rfl
  · refine On.of (poly_switch (r := r) hx (upoly_const 0) hs) ?_
    rintro a ⟨⟨⟨⟨_, ha⟩, hk⟩, hl⟩, hc⟩
    rw [term, ite_eq_right ha, hk, ite_eq_right hl, ite_eq_right hc]

variable {m j T out : α → ℕ} {w : α → List Bool} (ι : Bool → M.Γ M.k₀)

private theorem const_ref (b : Bool) (n : ℕ) :
    (Lit.const (m := n) b).ref = if b then 1 else 0 := by
  cases b <;> rfl

private theorem poly_input (hm : UPoly m) (hw : IsPolyTime w) (hj : UPoly j) (x : ℕ) :
    IsPolyTime fun a => (match inSym (w a) (m a) (j a) with
      | .none => Lit.const (decide (0 = x))
      | .const b => Lit.const (decide (E.enc M.k₀ (ι b) = x))
      | .var i => litOf (fun b => decide (E.enc M.k₀ (ι b) = x)) i).ref := by
  let f := fun b => decide (E.enc M.k₀ (ι b) = x)
  have hc : IsPolyTime fun b => if f b then 1 else (0 : ℕ) :=
    isPolyTime_fun_ite (isPolyTime_fun_combine (fun b _ => f b) isPolyTime_fun_id
      isPolyTime_fun_id) (isPolyTime_fun_const 1) (isPolyTime_fun_const 0)
  have hl := upoly_length hw
  have hd := hj.sub hl
  have hr := hd.mod (upoly_const 3)
  refine On.total (On.branch (isPolyTime_ult hj hl) ?_ ?_)
  · refine On.of ((isPolyTime_getD hw hj (isPolyTime_fun_const false)).comp hc) ?_
    intro a ha
    simp only [Function.comp_apply, List.length_replicate, inSym, ite_eq_left ha.2, const_ref, f]
  refine On.branch (isPolyTime_ult hd ((upoly_const 3).mul hm)) ?_ ?_
  · refine On.branch (isPolyTime_ueq hr (upoly_const 1)) ?_ ?_
    · have hi := hd.div (upoly_const 3)
      have h : UPoly fun a => if f true then
          (if f false then 1 else 2 + (j a - (w a).length) / 3)
        else if f false then 2 + m a + (j a - (w a).length) / 3 else 0 :=
        UPoly.ite (isPolyTime_fun_const _) (UPoly.ite (isPolyTime_fun_const _)
          (upoly_const 1) ((upoly_const 2).add hi)) (UPoly.ite (isPolyTime_fun_const _)
          (((upoly_const 2).add hm).add hi) (upoly_const 0))
      refine On.of h.binaryOutput ?_
      rintro a ⟨⟨⟨_, h₁⟩, h₂⟩, h₃⟩
      rw [inSym, ite_eq_right h₁, dite_eq_left h₂, ite_eq_left h₃]
      unfold f
      cases h₄ : decide (E.enc M.k₀ (ι true) = x) <;>
        cases h₅ : decide (E.enc M.k₀ (ι false) = x) <;>
          simp only [litOf, h₄, h₅, Bool.false_eq_true, ↓reduceIte, Lit.ref]
    · refine On.of ((isPolyTime_ueq hr (upoly_const 0)).comp hc) ?_
      rintro a ⟨⟨⟨_, h₁⟩, h₂⟩, h₃⟩
      rw [inSym, ite_eq_right h₁, dite_eq_left h₂, ite_eq_right h₃]
      simp only [Function.comp_apply, const_ref, f]
  · refine On.of (isPolyTime_fun_const (if 0 = x then 1 else 0)) ?_
    rintro a ⟨⟨_, h₁⟩, h₂⟩
    simp only [inSym, ite_eq_right h₁, dite_eq_right h₂, const_ref, decide_eq_true_eq]

private theorem poly_init (hh : UPoly H) (hm : UPoly m) (hw : IsPolyTime w) (hp : UPoly p)
    (hbound : ∀ a, P a → p a < width E (H a)) :
    On P fun a => (initLit E (H a) (w a) (m a) ι (p a)).ref := by
  refine On.branch (isPolyTime_ult hp (upoly_const E.A0)) ?_ ?_
  · refine On.of (isPolyTime_fun_ite (isPolyTime_ueq (upoly_const
      (E.lc (some M.main, M.initialState))) hp) (isPolyTime_fun_const 1)
        (isPolyTime_fun_const 0)) ?_
    intro a ha
    rw [initLit, ite_eq_left ha.2, const_ref]
  have hc := (hp.sub (upoly_const E.A0)).div (upoly_const E.g)
  have hk : UPoly fun a => kOf E (H a) (p a) := hc.div hh
  have hj : UPoly fun a => jOf E (H a) (p a) := hc.mod hh
  have hx : UPoly fun a => xOf E (p a) := (hp.sub (upoly_const E.A0)).mod (upoly_const E.g)
  refine On.fixed hk E.KK (fun a ha => (decode_lt E (hbound a ha.1) ha.2).1) fun k => ?_
  refine On.fixed hx E.g (fun _ _ => Nat.mod_lt _ E.g_pos) fun x => ?_
  by_cases h : E.kd k = M.k₀
  · refine On.of (poly_input E ι hm hw hj x) ?_
    rintro a ⟨⟨⟨_, ha⟩, hk⟩, hx⟩
    rw [initLit, ite_eq_right ha, hk, ite_eq_left h, hx]
    cases inSym (w a) (m a) (jOf E (H a) (p a)) <;> rfl
  · refine On.of (isPolyTime_fun_const (if 0 = x then 1 else 0)) ?_
    rintro a ⟨⟨⟨_, ha⟩, hk⟩, hx⟩
    simp only [initLit, ite_eq_right ha, hk, ite_eq_right h, hx, const_ref, decide_eq_true_eq]

private theorem poly_tag (t : ℕ) : IsPolyTime fun l : List ℕ => (t, l) :=
  isPolyTime_fun_pair (isPolyTime_fun_const t) isPolyTime_fun_id

private theorem poly_single (t : ℕ) : IsPolyTime fun i : ℕ => (t, [i]) :=
  isPolyTime_fun_pair (isPolyTime_fun_const t) isPolyTime_list_singleton

private theorem poly_width (hh : UPoly H) : UPoly fun a => (layer E (H a)).W :=
  (upoly_const E.A0).add (((upoly_const E.KK).mul hh).mul (upoly_const E.g))

private theorem poly_D (hh : UPoly H) : UPoly fun a => (layer E (H a)).D :=
  ((upoly_const E.N).add ((poly_width E hh).mul (upoly_const E.N))).add (poly_width E hh)

-- The row at r precedes the layer. Its selectors start at r + W, and the terms
-- for position p start at r + W + N + p * N.
private def transition (L : Layer) (r o : ℕ) : ℕ × List ℕ :=
  if o < L.N then (3, (L.sit o).map (r + ·))
  else if o < L.N + L.W * L.N then
    (3, (L.term ((o - L.N) / L.N) ((o - L.N) % L.N)).refs
      (r + L.W + (o - L.N) % L.N) r)
  else (4, (List.range L.N).map fun i => r + L.W + L.N + (o - L.N - L.W * L.N) * L.N + i)

private theorem poly_transition {o : α → ℕ} (hh : UPoly H) (hr : UPoly r) (ho : UPoly o) :
    IsPolyTime fun a => transition (layer E (H a)) (r a) (o a) := by
  have hn : UPoly fun a => (layer E (H a)).N := upoly_const E.N
  have hw := poly_width E hh
  refine On.total (On.branch (isPolyTime_ult ho hn) ?_ ?_)
  · refine On.fixed ho E.N (fun _ h => h.2) fun t => ?_
    refine On.of ((poly_sit E hh hr t).comp (poly_tag 3)) ?_
    rintro a ⟨⟨_, hl⟩, ht⟩
    rw [transition, ite_eq_left hl, ht]
    rfl
  refine On.branch (isPolyTime_ult ho (hn.add (hw.mul hn))) ?_ ?_
  · have hp := (ho.sub hn).div hn
    have hi := (ho.sub hn).mod hn
    have hN : 0 < E.N := Nat.mul_pos E.A0_pos (Nat.pow_pos E.g_pos)
    refine On.fixed hi E.N (fun _ _ => Nat.mod_lt _ hN) fun t => ?_
    refine On.map (poly_term E hh hp ((hr.add hw).add hi) hr t ?_) (poly_tag 3) ?_
    · rintro a ⟨⟨⟨_, hl⟩, hu⟩, -⟩
      apply Nat.div_lt_of_lt_mul
      rw [Nat.mul_comm]
      change o a - (layer E (H a)).N < (layer E (H a)).W * (layer E (H a)).N
      omega
    · rintro a ⟨⟨⟨_, hl⟩, hu⟩, ht⟩
      rw [transition, ite_eq_right hl, ite_eq_left hu, ht]
      rfl
  · have hb := ((hr.add hw).add hn).add (((ho.sub hn).sub (hw.mul hn)).mul hn)
    refine On.of ((poly_fixedMap (List.range E.N) (fun i => hb.add (upoly_const i))).comp
      (poly_tag 4)) ?_
    rintro a ⟨⟨_, hl⟩, hu⟩
    rw [transition, ite_eq_right hl, ite_eq_right hu]
    rfl

/-- Suppose the input type `α` has a bitstring encoding, a default element and polynomial-time
recognition and decoding with that default. For a fixed machine coding and input alphabet map,
the gate tag and references are polynomial-time in the input if the prefix is polynomial-time
and the height, input width, clock, output and gate address are polynomial-time in unary.
This includes addresses beyond the last gate. -/
public theorem isPolyTime_gate (hh : UPoly H) (hm : UPoly m) (hw : IsPolyTime w)
    (hT : UPoly T) (hout : UPoly out) (hj : UPoly j) :
    IsPolyTime fun a => acGateToPair ((layer E (H a)).gate (m a)
      (initLit E (H a) (w a) (m a) ι) (T a) (out a) (j a)) := by
  have hB := (upoly_const 2).add ((upoly_const 2).mul hm)
  have hS := hB.add (poly_width E hh)
  have hD := poly_D E hh
  refine On.total (On.branch (isPolyTime_ueq hj (upoly_const 0)) ?_ ?_)
  · refine On.of (isPolyTime_fun_const (1, [0])) fun a ha => ?_
    rw [Layer.gate, dite_eq_left ha.2]
    rfl
  refine On.branch (isPolyTime_ueq hj (upoly_const 1)) ?_ ?_
  · refine On.of (isPolyTime_fun_const (1, [1])) fun a ha => ?_
    rw [Layer.gate, dite_eq_right ha.1.2, dite_eq_left ha.2]
    rfl
  refine On.branch (isPolyTime_ult hj ((upoly_const 2).add hm)) ?_ ?_
  · refine On.of ((hj.sub (upoly_const 2)).binaryOutput.comp (poly_single 0)) ?_
    rintro a ⟨⟨⟨_, h₀⟩, h₁⟩, h₂⟩
    rw [Layer.gate, dite_eq_right h₀, dite_eq_right h₁, dite_eq_left h₂]
    rfl
  refine On.branch (isPolyTime_ult hj hB) ?_ ?_
  · refine On.of ((hj.sub hm).binaryOutput.comp (poly_single 2)) ?_
    rintro a ⟨⟨⟨⟨_, h₀⟩, h₁⟩, h₂⟩, h₃⟩
    rw [Layer.gate, dite_eq_right h₀, dite_eq_right h₁, dite_eq_right h₂, ite_eq_left h₃]
    rfl
  refine On.branch (isPolyTime_ult hj hS) ?_ ?_
  · refine On.map (poly_init E ι hh hm hw (hj.sub hB) ?_) (poly_single 4) ?_
    · intro a ha
      change j a - (2 + 2 * m a) < (layer E (H a)).W
      have := ha.2
      omega
    · rintro a ⟨⟨⟨⟨⟨_, h₀⟩, h₁⟩, h₂⟩, h₃⟩, h₄⟩
      rw [Layer.gate, dite_eq_right h₀, dite_eq_right h₁, dite_eq_right h₂, ite_eq_right h₃,
        ite_eq_left h₄]
      rfl
  refine On.branch (isPolyTime_ult hj (hS.add (hT.mul hD))) ?_ ?_
  · have hz := hj.sub hS
    refine On.of (poly_transition E hh (hB.add ((hz.div hD).mul hD)) (hz.mod hD)) ?_
    rintro a ⟨⟨⟨⟨⟨⟨_, h₀⟩, h₁⟩, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    rw [Layer.gate, dite_eq_right h₀, dite_eq_right h₁, dite_eq_right h₂, ite_eq_right h₃,
      ite_eq_right h₄, ite_eq_left h₅, transition]
    split
    · rfl
    · split <;> rfl
  · refine On.of (((hB.add (hT.mul hD)).add hout).binaryOutput.comp (poly_single 4)) ?_
    rintro a ⟨⟨⟨⟨⟨⟨_, h₀⟩, h₁⟩, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    rw [Layer.gate, dite_eq_right h₀, dite_eq_right h₁, dite_eq_right h₂, ite_eq_right h₃,
      ite_eq_right h₄, ite_eq_right h₅]
    rfl

/-- Suppose the input type `α` has a bitstring encoding, a default element and polynomial-time
recognition and decoding with that default. For a fixed machine coding and input alphabet map,
the list of gate pairs of the whole circuit is polynomial-time given a polynomial-time prefix
and unary polynomial-time height, input width, clock and output address. -/
public theorem isPolyTime_circuit (hh : UPoly H) (hm : UPoly m) (hw : IsPolyTime w)
    (hT : UPoly T) (hout : UPoly out) :
    IsPolyTime fun a => ((layer E (H a)).circuit (m a)
      (initLit E (H a) (w a) (m a) ι) (T a) (out a)).map acGateToPair := by
  simp only [Layer.circuit, List.map_map, Function.comp_def]
  have hB := (upoly_const 2).add ((upoly_const 2).mul hm)
  refine isPolyTime_map_unary_range (((hB.add (poly_width E hh)).add (hT.mul (poly_D E hh))).add
    (upoly_const 1)) ?_
  exact isPolyTime_gate E ι (UPoly.comp isPolyTime_prod_fst hh) (UPoly.comp isPolyTime_prod_fst hm)
    (isPolyTime_prod_fst.comp hw) (UPoly.comp isPolyTime_prod_fst hT)
    (UPoly.comp isPolyTime_prod_fst hout) (upoly_length isPolyTime_prod_snd)

end Cslib.Complexity.PolyTimeCircuits.Tableau
