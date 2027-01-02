/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit.Correctness
public import CSLibExt.Computability.Complexity.DenseSAT
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Data.List.ProdSigma
import Mathlib.Tactic
import MathlibExt.Computability.TuringMachine.Composition

/-!
# From a formula to its grid graph, in polynomial time

Satisfiability reduces to satisfiability in the dense clause encoding, whose clauses list the signs
of the variables `0, 1, …` one by one. A finite-state scan turns a word in this encoding into the
table of the signs, and the points of the grid graph are then written block by block. A word of
length `n` is given `n` variables, enough for each of its clauses.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit.Blocks

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedFeasible)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.PolyRaw
open Cslib.Complexity.PolynomialEncoding.BinaryNatGcd (add2 eq2 ite_dec le2 mul2 raw_getD sub2)
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DenseSAT (Clause SAT decodeAux decodeCNF length_le_of_mem_decodeAux)

/-! ### The list of the points -/

/- **The points of a block, as a list** of pairs of a row and a column, both below `8`. -/
def cells (b : Band) (s : Strip) (o : Option Bool) : List (ℕ × ℕ) :=
  (List.range 8 ×ˢ List.range 8).filter fun p => isPt b s o p.1 p.2

/- The points of the formula in the block in row `I` and column `J`, as a list. -/
def blockPoints (K V : ℕ) (F : ℕ → ℕ → Option Bool) (I J : ℕ) : List (ℕ × ℕ) :=
  (cells (band K I) (strip V J) (F (I - 1) (J - 1))).map fun p => (8 * I + p.1, 8 * J + p.2)

/- The points of the grid graph of the formula, as a list, block by block. -/
def points (K V : ℕ) (F : ℕ → ℕ → Option Bool) : List (ℕ × ℕ) :=
  (List.range (K + 2)).flatMap fun I => (List.range (V + 2)).flatMap (blockPoints K V F I)

section

variable {K V : ℕ} {F : ℕ → ℕ → Option Bool}

private theorem mem_cells {b : Band} {s : Strip} {o : Option Bool} {p : ℕ × ℕ} :
    p ∈ cells b s o ↔ (p.1 < 8 ∧ p.2 < 8) ∧ isPt b s o p.1 p.2 = true := by
  obtain ⟨i, j⟩ := p
  simp [cells, List.mem_filter]

/- The list `points` contains exactly the points of the grid graph that `inSet` describes. -/
theorem mem_points {r c : ℕ} : (r, c) ∈ points K V F ↔ inSet K V F r c = true := by
  simp only [points, blockPoints, List.mem_flatMap, List.mem_range, List.mem_map, mem_cells,
    Prod.mk.injEq]
  constructor
  · rintro ⟨I, -, J, -, ⟨i, j⟩, ⟨⟨hi, hj⟩, h⟩, rfl, rfl⟩
    rwa [inSet_block I J hi hj]
  · intro h
    have hr := Nat.mod_lt r (show 0 < 8 by omega)
    have hc := Nat.mod_lt c (show 0 < 8 by omega)
    refine ⟨r / 8, ?_, c / 8, ?_, (r % 8, c % 8), ⟨⟨hr, hc⟩, h⟩, Nat.div_add_mod r 8,
      Nat.div_add_mod c 8⟩
    · by_contra hI
      rw [inSet, band_out (by omega)] at h
      simp [isPt, pic] at h
    · by_contra hJ
      rw [inSet, strip_out (by omega)] at h
      cases hb : band K (r / 8) <;> simp [isPt, pic, hb] at h

/- The list `points` of the points of the grid graph of a formula has no repetition. -/
theorem nodup_points : (points K V F).Nodup := by
  have hc (b s o) : (cells b s o).Nodup := (List.nodup_range.product List.nodup_range).filter _
  refine List.nodup_flatMap.mpr ⟨fun I _ => List.nodup_flatMap.mpr ⟨fun J _ => ?_, ?_⟩, ?_⟩
  · refine (hc _ _ _).map fun p q h => ?_
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  · refine List.nodup_range.pairwise_of_forall_ne fun J _ J' _ hne => ?_
    intro p hp hp'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨q', hq', h⟩ := List.mem_map.mp hp'
    have h₁ := (mem_cells.mp hq).1
    have h₂ := (mem_cells.mp hq').1
    simp only [Prod.mk.injEq] at h
    omega
  · refine List.nodup_range.pairwise_of_forall_ne fun I _ I' _ hne => ?_
    intro p hp hp'
    obtain ⟨J, -, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨J', -, hp'⟩ := List.mem_flatMap.mp hp'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨q', hq', h⟩ := List.mem_map.mp hp'
    have h₁ := (mem_cells.mp hq).1
    have h₂ := (mem_cells.mp hq').1
    simp only [Prod.mk.injEq] at h
    omega

end

/-! ### Reading a dense formula -/

/- The number that stands for a slot of a dense clause. -/
private def slotCode (o : Option Bool) : ℕ := o.elim 0 fun b => bif b then 1 else 2

/- The slot that a number stands for. -/
private def slotOf (n : ℕ) : Option Bool :=
  if n = 1 then some true else if n = 2 then some false else none

private theorem slotOf_slotCode (o : Option Bool) : slotOf (slotCode o) = o := by
  rcases o with _ | _ | _ <;> rfl

/- Every bit after a `true`, as inside a self-delimiting block. -/
private def twice (l : List Bool) : List Bool := l.flatMap fun b => [true, b]

private theorem twice_append_false (l : List Bool) : twice l ++ [false] = delimit l := by
  induction l <;> simp_all [twice, delimit]

/- One step of the transducer that rewrites a dense formula as a list of lists of numbers. The state
holds the first bit of a pair of bits, if it is read already. The pair `00` ends a clause, and every
other pair is a slot. -/
private def readStep (first : Option Bool) (b : Bool) : Option Bool × List Bool :=
  first.elim (some b, []) fun a =>
    (none, bif a || b then twice (bitEncode [slotCode (bif a then some !b else none)]) else [false])

private theorem scan_readStep (w : List Bool) (cur : Clause) : ∃ t : List ℕ,
    twice (bitEncode (cur.reverse.map slotCode)) ++ scan readStep (fun _ => [false]) none w =
      bitEncode ((decodeAux w cur).map (List.map slotCode) ++ [t]) := by
  have push (o : Option Bool) (cur : Clause) (z : List Bool) :
      twice (bitEncode (cur.reverse.map slotCode)) ++ (twice (bitEncode [slotCode o]) ++ z) =
        twice (bitEncode ((o :: cur).reverse.map slotCode)) ++ z := by
    rw [List.reverse_cons, List.map_append, encode_append, twice, twice, twice,
      List.flatMap_append, List.append_assoc]
    rfl
  induction w, cur using decodeAux.induct with
  | case1 w cur ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t, ?_⟩
    rw [decodeAux, List.map_cons, List.cons_append, encode_cons, ← ht, ← twice_append_false]
    simp only [scan, readStep, List.append_assoc]
    rfl
  | case2 w cur ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t, ?_⟩
    rw [decodeAux, ← ht, ← push]
    rfl
  | case3 s w cur ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t, ?_⟩
    rw [decodeAux, ← ht, ← push]
    rfl
  | case4 w cur h₁ h₂ h₃ =>
    refine ⟨cur.reverse.map slotCode, ?_⟩
    rw [decodeAux.eq_4 w cur h₁ h₂ h₃, List.map_nil, List.nil_append, encode_cons, encode_nil,
      List.append_nil, ← twice_append_false]
    rcases w with _ | ⟨_ | _, _ | ⟨_ | _, w⟩⟩ <;> simp_all [scan, readStep]

/- **The table of a dense formula is written in polynomial time**, with one more row at the end
for an unfinished clause. -/
private theorem exists_table : ∃ T : List Bool → List (List ℕ), PolyRaw T ∧
    ∀ w, ∃ t, T w = (decodeCNF w).map (List.map slotCode) ++ [t] := by
  choose t ht using fun w => scan_readStep w []
  refine ⟨fun w => (decodeCNF w).map (List.map slotCode) ++ [t w],
    ⟨fun x => scan readStep (fun _ => [false]) none (unframeBits x),
      (polyBlocks _ _ _).comp (polyScan _ _ _), fun w => ?_⟩, fun w => ⟨t w, rfl⟩⟩
  change scan readStep _ none (unframeBits (bitEncode w)) = _
  rw [unframeBits_encode]
  exact ht w

/-! ### Writing the points -/

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem rawKind {γ : Type} {x y z o : γ} {n i : α → ℕ} {g : γ → α → β} (hn : PolyRaw n)
    (hi : PolyRaw i) (hg : ∀ c, PolyRaw (g c)) :
    PolyRaw fun a =>
      g (if i a = 0 then x else if i a ≤ n a then y else if i a = n a + 1 then z else o) a :=
  (ite_dec (eq2 hi (const 0)) (hg x) (ite_dec (le2 hi hn) (hg y)
    (ite_dec (eq2 hi (hn.comp succ)) (hg z) (hg o)))).congr fun a => by
      split_ifs <;> rfl

private theorem rawSlot {n : α → ℕ} {g : Option Bool → α → β} (hn : PolyRaw n)
    (hg : ∀ o, PolyRaw (g o)) : PolyRaw fun a => g (slotOf (n a)) a :=
  (ite_dec (eq2 hn (const 1)) (hg (some true)) (ite_dec (eq2 hn (const 2)) (hg (some false))
    (hg none))).congr fun a => by unfold slotOf; split_ifs <;> rfl

/- The sign of variable `j` in clause `k`, read from a table. -/
private def sign (T : List (List ℕ)) (k j : ℕ) : Option Bool := slotOf ((T.getD k []).getD j 0)

/- What the points are computed from: a word, whose length is the number of variables, and a table
with one row more than there are clauses. -/
private abbrev Source := List Bool × List (List ℕ)

/- The number of clauses. -/
private def Source.rows (a : Source) : ℕ := a.2.length - 1

/- The number of variables. -/
private def Source.cols (a : Source) : ℕ := a.1.length

private theorem rawRows : PolyRaw Source.rows := sub2 (snd.comp PolyRaw.length) (const 1)

private theorem rawCols : PolyRaw Source.cols := fst.comp PolyRaw.length

private theorem counts_le (a : Source) :
    a.rows ≤ (bitEncode a).length ∧ a.cols ≤ (bitEncode a).length := by
  have h₁ := length_le_encode_list a.1
  have h₂ := length_le_encode_list a.2
  rw [encode_prod a, List.length_append, length_delimit, Source.rows, Source.cols]
  omega

private theorem rawSign {T : α → List (List ℕ)} {k j : α → ℕ} (hT : PolyRaw T) (hk : PolyRaw k)
    (hj : PolyRaw j) {g : Option Bool → α → β} (hg : ∀ o, PolyRaw (g o)) :
    PolyRaw fun a => g (sign (T a) (k a) (j a)) a :=
  rawSlot ((((hT.pair hk).comp (raw_getD [])).pair hj).comp (raw_getD 0)) hg

-- The next statements name the maps they combine: unification against the goal is far too slow.
private theorem rawSource : PolyRaw fun q : (Source × ℕ) × ℕ => q.1.1 := fst.comp fst

private theorem rawCells₁ (b : Band) (s : Strip) : PolyRaw fun q : (Source × ℕ) × ℕ =>
    cells b s (sign q.1.1.2 (q.1.2 - 1) (q.2 - 1)) :=
  rawSign (g := fun o _ => cells b s o) (rawSource.comp snd) (sub2 (fst.comp snd) (const 1))
    (sub2 snd (const 1)) fun o => const (cells b s o)

private theorem rawCells₂ (b : Band) : PolyRaw fun q : (Source × ℕ) × ℕ =>
    cells b (strip q.1.1.cols q.2) (sign q.1.1.2 (q.1.2 - 1) (q.2 - 1)) := by
  have h := rawKind (x := .left) (y := .rail) (z := .right) (o := .out)
    (n := fun q : (Source × ℕ) × ℕ => q.1.1.cols) (i := fun q => q.2)
    (g := fun s q => cells b s (sign q.1.1.2 (q.1.2 - 1) (q.2 - 1))) (rawSource.comp rawCols) snd
    (rawCells₁ b)
  exact h

private theorem rawCells : PolyRaw fun q : (Source × ℕ) × ℕ =>
    cells (band q.1.1.rows q.1.2) (strip q.1.1.cols q.2) (sign q.1.1.2 (q.1.2 - 1) (q.2 - 1)) := by
  have h := rawKind (x := .top) (y := .mid) (z := .bot) (o := .out)
    (n := fun q : (Source × ℕ) × ℕ => q.1.1.rows) (i := fun q => q.1.2)
    (g := fun b q => cells b (strip q.1.1.cols q.2) (sign q.1.1.2 (q.1.2 - 1) (q.2 - 1)))
    (rawSource.comp rawRows) (fst.comp snd) rawCells₂
  exact h

private theorem rawCoord {n m : α → ℕ} (hn : PolyRaw n) (hm : PolyRaw m) :
    PolyRaw fun a => 8 * n a + m a := add2 (mul2 (const 8) hn) hm

private theorem rawPoint : PolyRaw fun q : ((Source × ℕ) × ℕ) × (ℕ × ℕ) =>
    enc (8 * q.1.1.2 + q.2.1, 8 * q.1.2 + q.2.2) := by
  have h₁ : PolyRaw fun q : ((Source × ℕ) × ℕ) × (ℕ × ℕ) => 8 * q.1.1.2 + q.2.1 :=
    rawCoord (n := fun q : ((Source × ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.2) (m := fun q => q.2.1)
      ((fst.comp fst).comp snd) (snd.comp fst)
  have h₂ : PolyRaw fun q : ((Source × ℕ) × ℕ) × (ℕ × ℕ) => 8 * q.1.2 + q.2.2 :=
    rawCoord (n := fun q : ((Source × ℕ) × ℕ) × (ℕ × ℕ) => q.1.2) (m := fun q => q.2.2)
      (fst.comp snd) (snd.comp snd)
  have h := (h₁.pair (const 0)).pair (h₂.pair (const 0))
  exact h

private theorem rawBlockPoints : PolyRaw fun q : (Source × ℕ) × ℕ =>
    (blockPoints q.1.1.rows q.1.1.cols (sign q.1.1.2) q.1.2 q.2).map enc := by
  have h := listMap (h := fun q : (Source × ℕ) × ℕ => cells (band q.1.1.rows q.1.2)
      (strip q.1.1.cols q.2) (sign q.1.1.2 (q.1.2 - 1) (q.2 - 1)))
    (f := fun (q : (Source × ℕ) × ℕ) (p : ℕ × ℕ) => enc (8 * q.1.2 + p.1, 8 * q.2 + p.2))
    rawCells rawPoint
  refine h.congr fun q => ?_
  rw [blockPoints, List.map_map]
  rfl

/- **The points of the grid graph are written in polynomial time.** -/
private theorem polyRaw_points :
    PolyRaw fun a : Source => (points a.rows a.cols (sign a.2)).map enc := by
  have hrows : PolyRaw fun a : Source => List.range (a.rows + 2) :=
    PolyRaw.range ((rawRows.comp succ).comp succ) (Polynomial.X + 2) fun a => by
      have := (counts_le a).1
      simpa using this
  have hcols : PolyRaw fun a : Source × ℕ => List.range (a.1.cols + 2) :=
    PolyRaw.range (((fst.comp rawCols).comp succ).comp succ) (Polynomial.X + 2) fun a => by
      have := (counts_le a.1).2
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat, encode_prod a,
        List.length_append, length_delimit]
      omega
  have h := listFlatMap (h := fun a : Source => List.range (a.rows + 2))
    (f := fun a I => (List.range (a.cols + 2)).flatMap fun J =>
      (blockPoints a.rows a.cols (sign a.2) I J).map enc) hrows
    (listFlatMap (h := fun a : Source × ℕ => List.range (a.1.cols + 2))
      (f := fun q J => (blockPoints q.1.rows q.1.cols (sign q.1.2) q.2 J).map enc) hcols
      rawBlockPoints)
  refine h.congr fun a => ?_
  simp only [points, List.map_flatMap]

/-! ### The reduction -/

section

variable {φ : Cslib.Complexity.DenseSAT.CNF} {t : List ℕ}

private theorem sign_eq {k j : ℕ} (hk : k < φ.length) (b : Bool) :
    sign (φ.map (List.map slotCode) ++ [t]) k j = some b ↔ φ[k][j]? = some (some b) := by
  have h : (φ.map (List.map slotCode) ++ [t]).getD k [] = φ[k].map slotCode := by
    rw [List.getD_append _ _ _ _ (by simpa using hk), List.getD_eq_getElem _ _ (by simpa using hk),
      List.getElem_map]
  rw [sign, h, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases φ[k][j]? with
  | none => simp [slotOf]
  | some o => simp [slotOf_slotCode]

private theorem sat_iff (w : List Bool) (h : decodeCNF w = φ) :
    SAT w ↔ ∃ a : ℕ → Bool, ∀ k < φ.length, ∃ j < w.length,
      sign (φ.map (List.map slotCode) ++ [t]) k j = some (a j) := by
  subst h
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun j => a.getD j false, fun k hk => ?_⟩
    obtain ⟨j, b, hj, hb⟩ := ha _ (List.getElem_mem hk)
    have h₁ := (List.getElem?_eq_some_iff.mp hj).1
    have h₂ := length_le_of_mem_decodeAux w [] _ (List.getElem_mem hk)
    rw [List.length_nil, Nat.zero_add] at h₂
    exact ⟨j, h₁.trans_le h₂, (sign_eq hk _).mpr (by simp [hj, List.getD_eq_getElem?_getD, hb])⟩
  · rintro ⟨a, ha⟩
    refine ⟨(List.range w.length).map a, fun c hc => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨j, hj, hs⟩ := ha k hk
    exact ⟨j, a j, (sign_eq hk _).mp hs, by simp [hj]⟩

end

private theorem wellFormed_map {l : List (ℕ × ℕ)} (hl : l.Nodup) : WellFormed (l.map enc) := by
  rw [WellFormed, List.map_map]
  refine hl.map fun p q h => ?_
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  simp only [Function.comp_apply, site, enc, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_zero, sub_zero, Nat.cast_inj] at h₀ h₁
  exact Prod.ext h₀ h₁

/- The grid graph has a Hamiltonian circuit exactly when some assignment satisfies the formula. -/
theorem points_feasible_iff {K V : ℕ} {F : ℕ → ℕ → Option Bool} :
    HamiltonianCycleUndirectedFeasible (toHamiltonianInstance ((points K V F).map enc)) ↔
      ∃ a : ℕ → Bool, ∀ k < K, ∃ j < V, F k j = some (a j) := by
  have hP (r c : ℕ) : inSet K V F r c = true ↔ (r, c) ∈ points K V F := mem_points.symm
  constructor
  · intro h
    obtain ⟨R, D, h⟩ := exists_tour nodup_points hP inSet_zero inSet_zero' h
    exact exists_assignment h
  · rintro ⟨a, ha⟩
    obtain ⟨R, D, h⟩ := exists_tour_of_assignment ha
    exact feasible_of_tour nodup_points hP inSet_zero inSet_zero'
      (List.ne_nil_of_mem (mem_points.mpr inSet_corner)) h

/- A polynomial-time reduction of SAT to Hamiltonian circuit, with graphs of formulas as values. -/
theorem exists_reduction : ∃ G : List Bool → GridGraphHamiltonianCircuitInstance,
    IsPolyTime (fun w => bitEncode (G w)) ∧ ∀ w,
      (∃ K V F, G w = (points K V F).map enc) ∧ WellFormed (G w) ∧
        (Cslib.CookLevin.satDec w = true ↔
          HamiltonianCycleUndirectedFeasible (toHamiltonianInstance (G w))) := by
  obtain ⟨d, hd, hd'⟩ := Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  obtain ⟨T, hT, hT'⟩ := exists_table
  let G (w : List Bool) : GridGraphHamiltonianCircuitInstance :=
    (points (Source.rows (w, T w)) (Source.cols (w, T w)) (sign (T w))).map enc
  have hG : PolyRaw G := (PolyRaw.id.pair hT).comp polyRaw_points
  refine ⟨fun w => G (d w), hd.comp (hG.isPolyTime.comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode),
    fun w => ⟨⟨_, _, _, rfl⟩, wellFormed_map nodup_points, ?_⟩⟩
  obtain ⟨t, ht⟩ := hT' (d w)
  have hK : Source.rows (d w, T (d w)) = (decodeCNF (d w)).length := by simp [Source.rows, ht]
  simp only [hd', Cslib.Complexity.DenseSAT.denseSatDec, decide_eq_true_eq]
  rw [sat_iff (t := t) (d w) rfl, ← ht, points_feasible_iff, hK]
  rfl

end MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit.Blocks
