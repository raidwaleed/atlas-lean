/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.DinurGapAmplification.Normalize
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
public import CSLibExt.TheoryOfComputation.DinurGraphPowering
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Powering an explicitly presented regular constraint graph

A row represents a directed port, including its multiplicity. The order within each source
vertex determines the port numbering. Each output label records opinions about the vertices
reached by all walks of the prescribed radius, with one letter per walk. The finite tables
check that repeated opinions agree and that all original rows between named vertices pass.

Source: I. Dinur, *The PCP Theorem by Gap Amplification*, ECCC TR05-046,
original version of 16 April 2005, §3.2.
-/

noncomputable section

namespace MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification.Internal.Regular

open Cslib.Complexity.PolynomialEncoding DinurGraphPowering
open MathlibExt.Combinatorics

variable {n q d t : ℕ}

@[expose] public def allOf (X : Type) [Fintype X] := (Finset.univ : Finset X).toList

private theorem mem_allOf {X : Type} [Fintype X] (x : X) : x ∈ allOf X := by
  simp [allOf]

@[expose] public def enum (n : ℕ) (X : Type) [Fintype X] :=
  (List.finRange n).product (allOf X)

private theorem mem_enum {X : Type} [Fintype X] (p : Fin n × X) : p ∈ enum n X := by
  obtain ⟨u, i⟩ := p
  exact List.mem_product.mpr ⟨List.mem_finRange u, mem_allOf i⟩

private theorem enum_nodup (n : ℕ) (X : Type) [Fintype X] : (enum n X).Nodup :=
  (List.nodup_finRange n).product (Finset.nodup_toList _)

private theorem enum_length (n : ℕ) (X : Type) [Fintype X] :
    (enum n X).length = n * Fintype.card X := by
  have h : (enum n X).length = (List.finRange n).length * (allOf X).length :=
    List.length_product _ _
  simp [h, allOf]

@[expose] public def port (rows : List Edge) (v i : ℕ) : Edge :=
  (rows.filter fun r => decide (r.1 = v)).getD i (0, 0, [])

@[expose] public def portRow (rows : List Edge) (p : Fin n × Fin d) := port rows p.1 p.2

@[expose] public def Lists (rows : List Edge) (G : ConstraintGraph (Fin n) d (Fin q)) : Prop :=
  rows.Perm ((enum n (Fin d)).map (portRow rows)) ∧
    ∀ p : Fin n × Fin d, (portRow rows p).1 = p.1.val ∧
      (portRow rows p).2.1 = (G.graph.rot p).1.val ∧
      ∀ a b : Fin q, (a.val, b.val) ∈ (portRow rows p).2.2 ↔ G.constraint p a b

private abbrev Word (d t : ℕ) := Fin t → Fin d
private abbrev View (d q t : ℕ) := PoweredAlphabet d t (Fin q)

private def follow (rows : List Edge) : (t : ℕ) → ℕ → Word d t → ℕ
  | 0, u, _ => u
  | k + 1, u, w => follow rows k (port rows u (w 0)).2.1 (fun i => w i.succ)

private def claims (rows : List Edge) (u : ℕ) (a : View d q t) :=
  (allOf (Word d ((t + 1) / 2))).map fun w => (follow rows _ u w, (a w).val)

private def check (rows : List Edge) (l : List (ℕ × ℕ)) : Bool :=
  l.all fun x => l.all fun y =>
    (!decide (x.1 = y.1) || decide (x.2 = y.2)) && rows.all fun r =>
      !decide (r.1 = x.1 ∧ r.2.1 = y.1) || decide ((x.2, y.2) ∈ r.2.2)

-- The declared alphabet can be exponentially large. Enumerate only words over the
-- letters that actually occur. Their indices are ordinary base-q numbers.
private abbrev RadiusWords (d t : ℕ) := Word d ((t + 1) / 2)

private def width (d t : ℕ) := Fintype.card (RadiusWords d t)

private theorem card_view (d q t : ℕ) : Fintype.card (View d q t) = q ^ width d t := by
  simp only [View, PoweredAlphabet, width, RadiusWords, Word, Fintype.card_fun, Fintype.card_fin]

private def encode (d q t : ℕ) : View d q t ≃ Fin (Fintype.card (View d q t)) :=
  ((Fintype.equivFin (RadiusWords d t)).arrowCongr (Equiv.refl (Fin q))).trans
    (finFunctionFinEquiv.trans (finCongr (card_view d q t).symm))

private def codes (q : ℕ) (letters : List ℕ) : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => (codes q letters k).flatMap fun i => letters.map fun z => z + q * i

private def digits (d q t : ℕ) (rows : List Edge) (u i : ℕ) :=
  (allOf (RadiusWords d t)).map fun w =>
    (follow rows _ u w, i / q ^ (Fintype.equivFin (RadiusWords d t) w).val % q)

private def alphabet (q : ℕ) (rows : List Edge) := labels (0, q, rows)

private def table (d q t : ℕ) (rows : List Edge) (u v : ℕ) :=
  let C := codes q (alphabet q rows) (width d t)
  C.flatMap fun i => (C.filter fun j =>
    check rows (digits d q t rows u i ++ digits d q t rows v j)).map (fun j => (i, j))

private def output (q : ℕ) (rows : List Edge) (u : ℕ) (w : Word d t) : Edge :=
  (u, follow rows t u w, table d q t rows u (follow rows t u w))

private def power (d q t : ℕ) (I : CSPInstance) : CSPInstance :=
  (I.1, Fintype.card (View d q t), ((List.range I.2.2.length).take I.1).flatMap fun u =>
    (allOf (Word d t)).map fun w => output q I.2.2 u w)

private def edgeOf (q : ℕ) (rows : List Edge) (p : Fin n × Word d t) := output q rows p.1 p.2

section Poly

variable {X : Type} [MetaMathlibExt.BitstringEncoding X]

private theorem poly_follow (k : ℕ) (w : Word d k) {rows : X → List Edge} {u : X → ℕ}
    (hr : PolyRaw rows) (hu : PolyRaw u) : PolyRaw (fun x => follow (rows x) k (u x) w) := by
  induction k generalizing u with
  | zero => simpa only [follow] using hu
  | succ k ih =>
    simp only [follow]
    apply ih
    have hget : PolyRaw (fun x => (rows x).filter fun r => decide (r.1 = u x)) := by fun_prop
    exact PolyRaw.fst_comp (PolyRaw.snd_comp
      (PolyRaw.getD_comp hget (PolyRaw.const (w 0).val) (0, 0, [])))

private theorem poly_pow (k : ℕ) {q : X → ℕ} (hq : PolyRaw q) :
    PolyRaw (fun x => q x ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact PolyRaw.const _
  | succ k ih => simp only [pow_succ]; fun_prop

@[local fun_prop] private theorem poly_codes (k : ℕ) {q : X → ℕ} {l : X → List ℕ}
    (hq : PolyRaw q) (hl : PolyRaw l) : PolyRaw (fun x => codes (q x) (l x) k) := by
  induction k with
  | zero => simp only [codes]; exact PolyRaw.const _
  | succ k ih =>
    simp only [codes]
    apply PolyRaw.listFlatMap (f := fun x i => (l x).map fun z => z + q x * i) ih
    fun_prop

@[local fun_prop] private theorem poly_digits (d t : ℕ) {q : X → ℕ} {rows : X → List Edge}
    {u i : X → ℕ} (hq : PolyRaw q) (hr : PolyRaw rows) (hu : PolyRaw u) (hi : PolyRaw i) :
    PolyRaw (fun x => digits d (q x) t (rows x) (u x) (i x)) := by
  unfold digits
  apply PolyRaw.map_const _ (f := fun (w : RadiusWords d t) x =>
    (follow (rows x) _ (u x) w, i x / q x ^ (Fintype.equivFin (RadiusWords d t) w).val % q x))
  intro w _
  apply PolyRaw.pair (poly_follow _ w hr hu)
  have hp := poly_pow (Fintype.equivFin (RadiusWords d t) w).val hq
  simp only [Nat.mod_eq_sub_mul_div]
  fun_prop

@[local fun_prop] private theorem poly_check {rows : X → List Edge} {l : X → List (ℕ × ℕ)}
    (hr : PolyRaw rows) (hl : PolyRaw l) : PolyRaw (fun x => check (rows x) (l x)) := by
  unfold check
  fun_prop

private theorem poly_table (d t : ℕ) {q : X → ℕ} {rows : X → List Edge} {u v : X → ℕ}
    (hq : PolyRaw q) (hr : PolyRaw rows) (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun x => table d (q x) t (rows x) (u x) (v x)) := by
  have hal : PolyRaw fun x => alphabet (q x) (rows x) := by
    unfold alphabet labels allowed
    fun_prop
  have hc := poly_codes (width d t) hq hal
  unfold table
  fun_prop

private theorem poly_power (d t : ℕ) : PolyRaw (fun I : CSPInstance => power d I.2.1 t I) := by
  unfold power
  simp only [card_view]
  refine PolyRaw.fst.pair ((poly_pow _ (by fun_prop)).pair ?_)
  apply PolyRaw.listFlatMap (f := fun (I : CSPInstance) u =>
    (allOf (Word d t)).map fun w => output I.2.1 I.2.2 u w)
  · fun_prop
  apply PolyRaw.map_const _ (f := fun w (x : CSPInstance × ℕ) => output x.1.2.1 x.1.2.2 x.2 w)
  intro w _
  have hr : PolyRaw (fun x : CSPInstance × ℕ => x.1.2.2) := by fun_prop
  have hv := poly_follow _ w hr PolyRaw.snd
  exact PolyRaw.snd.pair (hv.pair (poly_table d t (by fun_prop) hr PolyRaw.snd hv))

end Poly

private theorem power_rows (rows : List Edge) (hn : n ≤ rows.length) :
    (power d q t (n, q, rows)).2.2 = (enum n (Word d t)).map (edgeOf q rows) := by
  have hr : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  simp only [power, List.take_range, min_eq_left hn, hr, List.flatMap_map]
  unfold enum List.product
  simp only [List.map_flatMap, List.map_map, Function.comp_def, edgeOf]

private theorem follow_eq {rows : List Edge} {G : ConstraintGraph (Fin n) d (Fin q)}
    (hl : Lists rows G) (k : ℕ) (u : Fin n) (w : Word d k) :
    follow rows k u w = (walkEnd G k u w).val := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    rw [follow, walkEnd]
    have he : (port rows u (w 0)).2.1 = (G.graph.rot (u, w 0)).1.val :=
      (hl.2 (u, w 0)).2.1
    rw [he, ih]

private theorem digits_encode (a : View d q t) (rows : List Edge) (u : ℕ) :
    digits d q t rows u (encode d q t a).val = claims rows u a := by
  apply List.map_congr_left
  intro w _
  let E := Fintype.equivFin (RadiusWords d t)
  let f := E.arrowCongr (Equiv.refl (Fin q)) a
  change (_, (finFunctionFinEquiv f).val / q ^ (E w).val % q) = (_, (a w).val)
  rw [← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply]
  simp [f]

private theorem mem_table_nat {i j : ℕ} {rows : List Edge} {u v : ℕ} :
    (i, j) ∈ table d q t rows u v ↔
    i ∈ codes q (alphabet q rows) (width d t) ∧ j ∈ codes q (alphabet q rows) (width d t) ∧
      check rows (digits d q t rows u i ++ digits d q t rows v j) = true := by
  simp only [table, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hi, _, ⟨hj, he⟩, rfl, rfl⟩
    exact ⟨hi, hj, he⟩
  · rintro ⟨hi, hj, he⟩
    exact ⟨_, hi, _, ⟨hj, he⟩, rfl, rfl⟩

private theorem mem_table {a b : View d q t} {rows : List Edge} {u v : ℕ} :
    ((encode d q t a).val, (encode d q t b).val) ∈ table d q t rows u v ↔
    (encode d q t a).val ∈ codes q (alphabet q rows) (width d t) ∧
    (encode d q t b).val ∈ codes q (alphabet q rows) (width d t) ∧
      check rows (claims rows u a ++ claims rows v b) = true := by
  rw [mem_table_nat, digits_encode, digits_encode]

private theorem encode_in (l : List ℕ) (a : View d q t) (ha : ∀ w, (a w).val ∈ l) :
    (encode d q t a).val ∈ codes q l (width d t) := by
  have h (k : ℕ) (f : Fin k → Fin q) (hf : ∀ i, (f i).val ∈ l) :
      (finFunctionFinEquiv f).val ∈ codes q l k := by
    induction k with
    | zero => simp [codes]
    | succ k ih =>
      rw [codes]
      refine List.mem_flatMap.mpr ⟨_, ih (fun i => f i.succ) (fun i => hf i.succ),
        List.mem_map.mpr ⟨_, hf 0, ?_⟩⟩
      simp only [finFunctionFinEquiv_apply, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
        Fin.val_succ, pow_succ, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
  exact h _ (fun i => a ((Fintype.equivFin _).symm i)) (fun _ => ha _)

private theorem codes_lt (l : List ℕ) (h : ∀ z ∈ l, z < q) (k : ℕ) {i : ℕ}
    (hi : i ∈ codes q l k) : i < q ^ k := by
  induction k generalizing i with
  | zero => simp [codes] at hi; simp [hi]
  | succ k ih =>
    obtain ⟨j, hj, hmem⟩ := List.mem_flatMap.mp hi
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hmem
    rw [pow_succ']
    calc
      _ < q * (j + 1) := by rw [Nat.mul_add, Nat.mul_one]; have := h z hz; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (ih hj)

private theorem check_iff {rows : List Edge} {l : List (ℕ × ℕ)} :
    check rows l = true ↔ ∀ x ∈ l, ∀ y ∈ l, (x.1 = y.1 → x.2 = y.2) ∧
      ∀ r ∈ rows, r.1 = x.1 → r.2.1 = y.1 → (x.2, y.2) ∈ r.2.2 := by
  simp only [check, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, ← imp_iff_not_or, and_imp]

private theorem checks_sound {rows : List Edge} {G : ConstraintGraph (Fin n) d (Fin q)}
    (hq : 0 < q) (hl : Lists rows G) (u v : Fin n) (a b : View d q t)
    (h : check rows (claims rows u a ++ claims rows v b) = true) :
    poweredConstraint G t u v a b := by
  classical
  let l := claims rows u a ++ claims rows v b
  have hc := check_iff.mp h
  let named (x : Fin n) := ∃ z : Fin q, (x.val, z.val) ∈ l
  let f (x : Fin n) : Fin q := if he : named x then he.choose else ⟨0, hq⟩
  have hval (x : Fin n) (z : Fin q) (hz : (x.val, z.val) ∈ l) : f x = z := by
    have hh : named x := ⟨z, hz⟩
    unfold f
    rw [dite_eq_left hh]
    exact Fin.ext ((hc _ hh.choose_spec _ hz).1 rfl)
  have first (w : Word d ((t + 1) / 2)) :
      ((walkEnd G _ u w).val, (a w).val) ∈ l := by
    rw [← follow_eq hl]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨w, mem_allOf _, rfl⟩)
  have second (w : Word d ((t + 1) / 2)) :
      ((walkEnd G _ v w).val, (b w).val) ∈ l := by
    rw [← follow_eq hl]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨w, mem_allOf _, rfl⟩)
  refine ⟨f, fun w => hval _ _ (first w), fun w => hval _ _ (second w), ?_⟩
  intro p hp hp'
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hp'
  have hf := first i
  have hg := second j
  rw [hi] at hf
  rw [hj] at hg
  rw [hval _ _ hf, hval _ _ hg]
  obtain ⟨hu, hv, hm⟩ := hl.2 p
  have hr : portRow rows p ∈ rows := hl.1.mem_iff.mpr (List.mem_map_of_mem (mem_enum p))
  exact (hm _ _).mp ((hc _ hf _ hg).2 _ hr hu hv)

private theorem output_complete {rows : List Edge} {G : ConstraintGraph (Fin n) d (Fin q)}
    (hl : Lists rows G) (hn : n ≤ rows.length) (hd : 0 < d)
    (h : ∃ a, cspVal (n, q, rows) a = 1) :
    ∃ a, cspVal (power d q t (n, q, rows)) a = 1 := by
  classical
  obtain ⟨a, ha⟩ := h
  let views (x : Fin n) : View d q t := fun w => a (walkEnd G _ x w)
  let out (x : Fin n) := encode d q t (views x)
  let g (i : ℕ) := if hi : i < n then (a ⟨i, hi⟩).val else 0
  have claim (x : Fin n) (z : ℕ × ℕ) (hz : z ∈ claims rows x (views x)) : z.2 = g z.1 := by
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
    simp only [views, follow_eq hl, g, dite_eq_left (Fin.isLt _), Fin.eta]
  have hpass (r : Edge) (hr : r ∈ rows) : (g r.1, g r.2.1) ∈ r.2.2 := by
    have hne : (n, q, rows).2.2 ≠ [] := List.ne_nil_of_mem hr
    have hpos : ((n, q, rows).2.2.length : ℚ) ≠ 0 := by simpa using hne
    rw [cspVal, ite_eq_right hne, div_eq_iff hpos, one_mul, Nat.cast_inj,
      List.length_filter_eq_length_iff] at ha
    obtain ⟨hu, hv, hh⟩ := of_decide_eq_true (ha r hr)
    change r.1 < n at hu
    change r.2.1 < n at hv
    simpa only [g, dite_eq_left hu, dite_eq_left hv] using hh
  have hall (x y : Fin n) : check rows (claims rows x (views x) ++ claims rows y (views y)) := by
    have hp (z : ℕ × ℕ) (hz : z ∈ claims rows x (views x) ++ claims rows y (views y)) :
        z.2 = g z.1 := (List.mem_append.mp hz).elim (claim x z) (claim y z)
    apply check_iff.mpr
    intro z hz w hw
    rw [hp z hz, hp w hw]
    exact ⟨fun he => congrArg g he, fun r hr hu hv => by rw [← hu, ← hv]; exact hpass r hr⟩
  have hin (x : Fin n) : (a x).val ∈ alphabet q rows := by
    let p := (x, (⟨0, hd⟩ : Fin d))
    have hr : portRow rows p ∈ rows := hl.1.mem_iff.mpr (List.mem_map_of_mem (mem_enum p))
    have hm := hpass _ hr
    rw [(hl.2 p).1, (hl.2 p).2.1] at hm
    have hv : ∀ z : Fin n, g z = (a z).val := fun z => by simp [g]
    rw [hv, hv] at hm
    refine List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨((a p.1).val, (a (G.graph.rot p).1).val),
      List.mem_flatMap.mpr ⟨_, hr, List.mem_filter.mpr ⟨hm, ?_⟩⟩, List.mem_cons_self⟩)
    exact decide_eq_true ⟨(a p.1).isLt, (a (G.graph.rot p).1).isLt⟩
  have hcodes (x : Fin n) := encode_in _ (views x) (fun w => hin (walkEnd G _ x w))
  let J := power d q t (n, q, rows)
  have hs (r : Edge) (hr : r ∈ J.2.2) : cspConstraintSat J out r := by
    rw [show J.2.2 = _ from power_rows rows hn] at hr
    obtain ⟨⟨x, w⟩, -, rfl⟩ := List.mem_map.mp hr
    change cspConstraintSat J out (x.val, follow rows t x w,
      table d q t rows x (follow rows t x w))
    rw [follow_eq hl]
    exact ⟨x.isLt, (walkEnd G t x w).isLt, mem_table.mpr ⟨hcodes _, hcodes _, hall _ _⟩⟩
  refine ⟨out, ?_⟩
  change cspVal J out = 1
  unfold cspVal
  split_ifs with he
  · rfl
  rw [List.filter_eq_self.mpr fun r hr => decide_eq_true (hs r hr), div_self]
  simpa using he

public theorem count_enum {X : Type} [Fintype X] {rows : List Edge}
    {row : Fin n × X → Edge} (h : rows.Perm ((enum n X).map row)) (p : Edge → Bool) :
    (rows.filter p).length = (Finset.univ.filter fun e => p (row e) = true).card := by
  classical
  rw [(h.filter p).length_eq, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((enum_nodup n X).filter (p ∘ row))]
  congr 1
  ext e
  simp [mem_enum]

open Classical in
private theorem port_gap {X : Type} [Fintype X] (I : CSPInstance) (a : Fin I.1 → Fin I.2.1)
    {row : Fin n × X → Edge} (h : I.2.2.Perm ((enum n X).map row))
    (hp : 0 < n * Fintype.card X) :
    1 - (cspVal I a : ℝ) =
      ((Finset.univ.filter fun e => ¬cspConstraintSat I a (row e)).card : ℝ) /
        Fintype.card (Fin n × X) := by
  have hl : I.2.2.length = Fintype.card (Fin n × X) := by
    rw [h.length_eq, List.length_map, enum_length, Fintype.card_prod, Fintype.card_fin]
  have hm : 0 < Fintype.card (Fin n × X) := by simpa using hp
  have hne := List.length_pos_iff.mp (hl.symm ▸ hm : 0 < I.2.2.length)
  have ht := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun e => cspConstraintSat I a (row e))
  rw [Finset.card_univ] at ht
  rw [cspVal, ite_eq_right hne, count_enum h, hl, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_natCast, sub_div' (by positivity)]
  simp only [decide_eq_true_eq, one_mul]
  congr 1
  exact sub_eq_of_eq_add' (by exact_mod_cast ht.symm)

private theorem length_input {rows : List Edge} {G : ConstraintGraph (Fin n) d (Fin q)}
    (hl : Lists rows G) : rows.length = n * d := by
  rw [hl.1.length_eq, List.length_map, enum_length, Fintype.card_fin]

private theorem unsat_bound {rows : List Edge} {G : ConstraintGraph (Fin n) d (Fin q)}
    (hn : 0 < n) (hq : 0 < q) (hd : 0 < d) (hl : Lists rows G) (δ : ℚ)
    (hg : ∀ a, cspVal (n, q, rows) a ≤ 1 - δ) : (δ : ℝ) ≤ unsat G := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨a, rfl⟩
  have he (p : Fin n × Fin d) : cspConstraintSat (n, q, rows) a (portRow rows p) ↔
      G.constraint p (a p.1) (a (G.graph.rot p).1) := by
    obtain ⟨hu, hv, hm⟩ := hl.2 p
    rw [← hm]
    simp [cspConstraintSat, hu, hv]
  have hh : (cspVal (n, q, rows) a : ℝ) ≤ 1 - δ := by exact_mod_cast hg a
  have hp := port_gap (n, q, rows) a hl.1 (by simpa using Nat.mul_pos hn hd)
  simp only [he] at hp
  exact (show (δ : ℝ) ≤ 1 - (cspVal (n, q, rows) a : ℝ) by linarith).trans hp.le

private theorem value_sound {rows : List Edge} {G : ConstraintGraph (Fin n) d (Fin q)}
    (hn : 0 < n) (hq : 0 < q) (hd : 0 < d) (hl : Lists rows G)
    (a : Fin n → Fin (Fintype.card (View d q t))) :
    poweredUnsat G t ≤ 1 - (cspVal (power d q t (n, q, rows)) a : ℝ) := by
  classical
  let J := power d q t (n, q, rows)
  have hm : n ≤ rows.length := by rw [length_input hl]; exact Nat.le_mul_of_pos_right _ hd
  have hp : 0 < n * Fintype.card (Word d t) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    positivity
  let b (x : Fin n) := (encode d q t).symm (a x)
  have hpass (p : Fin n × Word d t) (hs : cspConstraintSat J a (edgeOf q rows p)) :
      poweredConstraint G t p.1 (walkEnd G t p.1 p.2) (b p.1) (b (walkEnd G t p.1 p.2)) := by
    apply checks_sound hq hl
    refine (mem_table.mp ?_).2.2
    have ho (x : Fin n) : encode d q t (b x) = a x := Equiv.apply_symm_apply _ _
    rw [ho, ho]
    obtain ⟨x, w⟩ := p
    change cspConstraintSat J a (x.val, follow rows t x w,
      table d q t rows x (follow rows t x w)) at hs
    rw [follow_eq hl] at hs
    obtain ⟨hx, hy, h⟩ := hs
    exact h
  rw [port_gap J a (row := edgeOf (n := n) (d := d) (t := t) q rows)
    (List.Perm.of_eq (power_rows rows hm)) hp]
  unfold poweredUnsat minimumViolationFraction
  refine le_trans (csInf_le (Set.finite_range _).bddBelow (Set.mem_range_self b)) ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro p hp'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mt (hpass p) (Finset.mem_filter.mp hp').2⟩

private theorem walks_sum (G : ConstraintGraph (Fin n) d (Fin q)) (f : Fin n → ℕ) (k : ℕ) :
    ∑ p : Fin n × Word d k, f (walkEnd G k p.1 p.2) = d ^ k * ∑ u, f u := by
  induction k with
  | zero => simp [Fintype.sum_prod_type, Word, walkEnd]
  | succ k ih =>
    let g (p : Fin n × Fin d) := ∑ w : Word d k, f (walkEnd G k p.1 w)
    have hfirst (x : Fin n) : (∑ w : Word d (k + 1), f (walkEnd G (k + 1) x w)) =
        ∑ i : Fin d, g (G.graph.rot (x, i)) := by
      unfold g
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 1) => Fin d)
        (fun p => f (walkEnd G k (G.graph.rot (x, p.1)).1 p.2))
        (fun w => f (walkEnd G (k + 1) x w)) (fun _ => rfl)).symm
    have hrot : (∑ p, g (G.graph.rot p)) = ∑ p, g p :=
      Fintype.sum_equiv (Function.Involutive.toPerm _ G.graph.rot_rot) _ _ fun _ => rfl
    rw [Fintype.sum_prod_type]
    simp only [hfirst]
    rw [← Fintype.sum_prod_type', hrot, Fintype.sum_prod_type]
    unfold g
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← Finset.mul_sum, ← Fintype.sum_prod_type', ih, pow_succ]
    ring

private theorem walk_degree {rows : List Edge} {G : ConstraintGraph (Fin n) d (Fin q)}
    (hl : Lists rows G) (hm : n ≤ rows.length) (v : ℕ) :
    cspDegree (power d q t (n, q, rows)) v ≤ 2 * d ^ t := by
  let e := edgeOf (n := n) (d := d) (t := t) q rows
  let f (x : Fin n) := if x.val = v then 1 else 0
  have hs : (∑ x : Fin n, f x) ≤ 1 := by
    by_cases hv : v < n
    · have he : ∀ x : Fin n, x.val = v ↔ x = ⟨v, hv⟩ :=
        fun _ => ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      simp [f, he]
    · have he (x : Fin n) : x.val ≠ v := by omega
      simp [f, he]
  have hperm : (power d q t (n, q, rows)).2.2.Perm ((enum n (Word d t)).map e) :=
    List.Perm.of_eq (power_rows rows hm)
  rw [cspDegree, count_enum hperm, Finset.card_filter]
  calc
    _ ≤ ∑ p : Fin n × Word d t, (f p.1 + f (walkEnd G t p.1 p.2)) := by
      apply Finset.sum_le_sum
      intro p _
      simp only [e, edgeOf, output, follow_eq hl, f, decide_eq_true_eq]
      split_ifs <;> omega
    _ = d ^ t * (∑ x, f x) + d ^ t * (∑ x, f x) := by
      rw [Finset.sum_add_distrib, walks_sum, Fintype.sum_prod_type]
      simp [Word, Finset.mul_sum]
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_left (d ^ t) hs]

private theorem output_wf {rows : List Edge} {G : ConstraintGraph (Fin n) d (Fin q)}
    (hl : Lists rows G) (hm : n ≤ rows.length) : CSPWellFormed (power d q t (n, q, rows)) := by
  intro r hr
  rw [power_rows rows hm] at hr
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hr
  simp only [edgeOf, output, follow_eq hl]
  refine ⟨p.1.isLt, (walkEnd G t p.1 p.2).isLt, ?_⟩
  rintro ⟨i, j⟩ hz
  obtain ⟨hi, hj, -⟩ := mem_table_nat.mp hz
  have hall (z : ℕ) (h : z ∈ alphabet q rows) : z < q := by
    obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp (List.mem_dedup.mp h)
    obtain ⟨r, _, ht⟩ := List.mem_flatMap.mp hp
    have hb : p.1 < q ∧ p.2 < q := of_decide_eq_true (List.mem_filter.mp ht).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact hb.1
    · exact hb.2
  change i < Fintype.card (View d q t) ∧ j < Fintype.card (View d q t)
  rw [card_view]
  exact ⟨codes_lt _ hall _ hi, codes_lt _ hall _ hj⟩

private theorem common_power (d : ℕ) (lam gain : ℝ) (hlam : 0 < lam) (hlamd : lam < d)
    (hgain : 1 ≤ gain) :
    ∃ t : ℕ, 1 ≤ t ∧ ∀ (n q : ℕ) [NeZero n] [NeZero q], q ≤ 3 →
      ∀ G : ConstraintGraph (Fin n) d (Fin q),
        (∀ v, ∃ i, (G.graph.rot (v, i)).1 = v) →
        SpectralExpander.IsSpectralBound G.graph.adjMatrix lam →
        ∀ δ : ℝ, 0 < δ → δ ≤ unsat G →
          min (1 / ((t : ℝ) + 1)) (gain * δ) ≤ poweredUnsat G t := by
  choose β hβ hp using fun q => dinur_graph_powering d q lam hlam hlamd
  obtain ⟨j, -, hmin⟩ := Finset.exists_min_image (Finset.range 4) β (by simp)
  obtain ⟨u, hu⟩ := exists_nat_gt (gain / β j)
  have hg : 0 < gain := zero_lt_one.trans_le hgain
  have hu' : 0 < u := by exact_mod_cast ((div_pos hg (hβ j)).trans hu)
  let t := u ^ 2
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t, ht, ?_⟩
  intro n q _ _ hq G hloop hspec δ hδ hh
  have hb : gain ≤ β q * Real.sqrt (t : ℝ) := by
    rw [show (t : ℝ) = (u : ℝ) ^ 2 by simp [t], Real.sqrt_sq (by positivity)]
    apply le_trans _ (mul_le_mul_of_nonneg_right (hmin q (Finset.mem_range.mpr (by omega)))
      (Nat.cast_nonneg u))
    rw [mul_comm]
    exact ((div_lt_iff₀ (hβ j)).mp hu).le
  have ht' : (0 : ℝ) < t := by positivity
  have hcap : 1 / ((t : ℝ) + 1) ≤ gain * (1 / (t : ℝ)) :=
    (one_div_le_one_div_of_le ht' (by linarith)).trans (le_mul_of_one_le_left (by positivity) hgain)
  refine le_trans ?_ (hp q t ht (Fin n) (Fin q) (Fintype.card_fin _) G hloop hspec)
  calc
    _ ≤ gain * min δ (1 / (t : ℝ)) := by
      rw [mul_min_of_nonneg _ _ hg.le, min_comm]
      exact min_le_min le_rfl hcap
    _ ≤ _ := mul_le_mul hb (min_le_min hh le_rfl) (by positivity) (hg.le.trans hb)

-- A single walk length gives the requested gain up to a cap for one to three letters.
public theorem regular_amplification (d : ℕ) (lam : ℝ) (hlam : 0 < lam)
    (hlamd : lam < d) (gain : ℚ) (hgain : 1 ≤ gain) :
    ∃ (e D : ℕ) (α : ℚ) (A : CSPInstance → CSPInstance),
      2 ≤ e ∧ 1 ≤ D ∧ 0 < α ∧ α < 1 ∧ PolyRaw A ∧
      ∀ (n q : ℕ) (rows : List Edge) (G : ConstraintGraph (Fin n) d (Fin q)),
        0 < n → 0 < q → q ≤ 3 → Lists rows G → (∀ v, ∃ i, (G.graph.rot (v, i)).1 = v) →
        SpectralExpander.IsSpectralBound G.graph.adjMatrix lam →
        Amplifies gain α D D e (n, q, rows) (A (n, q, rows)) := by
  have hd : 0 < d := by exact_mod_cast (hlam.trans hlamd)
  have hg1 : (1 : ℝ) ≤ gain := by exact_mod_cast hgain
  obtain ⟨k, hk, hg⟩ := common_power d lam gain hlam hlamd hg1
  let D := 2 * d ^ k
  let e := d ^ ((k + 1) / 2) + 2
  let α : ℚ := 1 / ((k : ℚ) + 1)
  refine ⟨e, D, α, fun I => power d I.2.1 k I, by unfold e; omega,
    by change 0 < D; unfold D; positivity, by unfold α; positivity, ?_, poly_power _ _, ?_⟩
  · unfold α
    rw [div_lt_one (by positivity)]
    exact lt_add_of_pos_left _ (by positivity)
  intro n q rows G hn hq h3 hl hloop hspec
  change Amplifies gain α D D e (n, q, rows) (power d q k (n, q, rows))
  have hm : n ≤ rows.length := by rw [length_input hl]; exact Nat.le_mul_of_pos_right _ hd
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero q := ⟨hq.ne'⟩
  refine ⟨rfl, ?_, fun _ => output_wf hl hm, ?_, ?_, output_complete hl hm hd, ?_⟩
  · change Fintype.card (View d q k) ≤ q ^ e
    simp only [View, PoweredAlphabet, Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_right hq (Nat.le_add_right _ _)
  · rw [power_rows rows hm, List.length_map, enum_length]
    simp only [Word, Fintype.card_fun, Fintype.card_fin]
    change n * d ^ k ≤ D * rows.length
    rw [Nat.mul_comm n]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) hm
  · intro v
    exact (walk_degree hl hm v).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  intro δ hδ _ h a
  have hbase := unsat_bound hn hq hd hl δ h
  have hpow := hg n q h3 G hloop hspec δ (by exact_mod_cast hδ) hbase
  have hr : min (α : ℝ) (gain * (δ : ℝ)) ≤
      1 - (cspVal (power d q k (n, q, rows)) a : ℝ) := by
    simpa only [α, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using
      (hpow.trans (value_sound hn hq hd hl a))
  have hv := le_sub_comm.mp hr
  exact_mod_cast hv

end MetaMathlibExt.Complexity.KeyTheorems.DinurGapAmplification.Internal.Regular
