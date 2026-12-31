/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal.Formulas
import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValue.Internal.Bits
import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValue.Internal.Evaluation
import CSLibExt.Computability.Complexity.ACGateBridge

/-!
# The formula of a succinctly described circuit

Let `C` be a well-formed circuit with `n` inputs and at least `2 * n + 3` gates, which describes a
circuit with `2 ^ n` gates, and let `x` be an input. The formula `circuitFm n C x` is satisfiable if
and only if the described circuit is well-formed and its last gate is true on `x`
(`satisfiable_circuitFm_iff`).

A world stands for a gate `i`: the atoms `4 * b` give the binary digits of `i`, the atoms
`4 * j + 1` the values of the gates of `C` on these digits, and the atom `3` the value of gate `i`.
The successors with the marks `7` and `11` stand for the two predecessors of gate `i`, and the ones
with the mark `4 * b + 2` for the gate whose number differs from `i` in the digit `b`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal

open Cslib.Modal Cslib.Modal.MuCalculus Cslib.Complexity.Classes SuccinctCircuitValueEXPComplete
open SuccinctCircuitValueEXPComplete.Internal

/-! ### Values of an encoded circuit -/

/-- The value of an encoded gate, given the values of the gates and of the inputs. -/
private def bitOf (g : SCVGate) (val inp : ℕ → Bool) : Bool :=
  if g.1 = 0 then decide (g.2.length = 1) && inp (g.2.headD 0)
  else if g.1 = 1 then decide (g.2.length = 1) && decide (g.2.headD 0 = 1)
  else if g.1 = 2 then decide (g.2.length = 1) && !val (g.2.headD 0)
  else if g.1 = 3 then g.2.all val
  else decide (g.1 = 4) && g.2.any val

private theorem gateValue_eq_bitOf {n : ℕ} (vs x : List Bool) (hx : x.length = n) (g : SCVGate) :
    gateValue vs (fun i : Fin n => x.getD i.val false) (acGateOfPair g) =
      bitOf g (fun a => vs.getD a false) fun i => x.getD i false := by
  subst hx
  obtain ⟨k, l⟩ := g
  match k, l with
  | 0, [i] => by_cases h : i < x.length <;> simp [acGateOfPair, gateValue, bitOf, h]
  | 0, [] | 0, _ :: _ :: _ | 1, [] | 1, [_] | 1, _ :: _ :: _ | 2, [] | 2, [_]
  | 2, _ :: _ :: _ | 3, _ | 4, _ => simp [acGateOfPair, gateValue, bitOf]
  | k + 5, _ => simp [acGateOfPair, gateValue, bitOf]

private theorem bitOf_congr {g : SCVGate} {val val' inp : ℕ → Bool}
    (h : ∀ a ∈ refs g, val a = val' a) : bitOf g val inp = bitOf g val' inp := by
  obtain ⟨k, l⟩ := g
  match k, l with
  | 2, [a] => simpa [bitOf, refs] using h a (by simp [refs])
  | 0, _ | 1, _ | 2, [] | 2, _ :: _ :: _ => simp [bitOf]
  | 3, l =>
    have h : ∀ a ∈ l, val a = val' a := by simpa [refs] using h
    refine Bool.eq_iff_iff.mpr ?_
    simpa [bitOf] using forall₂_congr fun a ha => by rw [h a ha]
  | 4, l =>
    have h : ∀ a ∈ l, val a = val' a := by simpa [refs] using h
    refine Bool.eq_iff_iff.mpr ?_
    simpa [bitOf] using exists_congr fun a => and_congr_right fun ha => by rw [h a ha]
  | k + 5, _ => simp [bitOf]

/-- In a well-formed circuit, the value of a gate is given by the values of the gates it reads. -/
private theorem getD_scvCircuitEval {n : ℕ} {C : List SCVGate} {x : List Bool} (hx : x.length = n)
    (hC : ∀ j g, C[j]? = some g → ∀ a ∈ refs g, a < j) {j : ℕ} {g : SCVGate}
    (hg : C[j]? = some g) : (scvCircuitEval C x n).getD j false =
      bitOf g (fun a => (scvCircuitEval C x n).getD a false) fun i => x.getD i false := by
  induction C using List.reverseRecOn generalizing j g with
  | nil => simp at hg
  | append_singleton C g' ih =>
    have hc : scvCircuitEval (C ++ [g']) x n = scvCircuitEval C x n ++ [gateValue
        (scvCircuitEval C x n) (fun i : Fin n => x.getD i.val false) (acGateOfPair g')] := by
      rw [scvCircuitEval, List.map_append, List.map_singleton, circuitEval_append_singleton]
      rfl
    have hl : (scvCircuitEval C x n).length = C.length := by simp [scvCircuitEval]
    have hlt {a : ℕ} (ha : a < C.length) : (scvCircuitEval (C ++ [g']) x n).getD a false =
        (scvCircuitEval C x n).getD a false := by
      rw [hc, List.getD_append _ _ _ _ (by omega)]
    have hj : j < C.length + 1 := by simpa using (List.getElem?_eq_some_iff.mp hg).1
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · have hr (a : ℕ) (ha : a ∈ refs g) := (hC j g hg a ha).trans hj
      rw [List.getElem?_append_left hj] at hg
      rw [hlt hj, ih (fun j g hg => hC j g (by
        rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hg).1])) hg]
      exact bitOf_congr fun a ha => (hlt (hr a ha)).symm
    · obtain rfl : g' = g := by simpa using hg
      rw [bitOf_congr fun a ha => hlt (hC _ _ hg a ha), ← gateValue_eq_bitOf _ _ hx, hc,
        List.getD_append_right _ _ _ _ hl.le, hl]
      simp

/-- The description of a gate is read off the values of the last `2 * n + 3` gates. -/
private theorem succGateInfo_eq {n i : ℕ} {C : List SCVGate} {val : ℕ → Bool} {e : ℕ}
    (he : C.length = e + (2 * n + 3))
    (h : ∀ j < C.length, (scvCircuitEval C (scvBitsOf i n) n).getD j false = val j) :
    succGateInfo C n i = (num 3 fun k => val (e + k), num n fun k => val (e + (3 + k)),
      num n fun k => val (e + (3 + n + k))) := by
  have hl : (scvCircuitEval C (scvBitsOf i n) n).length = C.length := by simp [scvCircuitEval]
  have hd : succDesc C n i = ((List.range 3).map fun k => val (e + k)) ++
      ((List.range n).map fun k => val (e + (3 + k))) ++
        (List.range n).map fun k => val (e + (3 + n + k)) := by
    have : succDesc C n i = (List.range (3 + n + n)).map fun k => val (e + k) := by
      refine List.ext_getElem (by simp [succDesc, scvCircuitOutputs, hl]; omega) fun k hk hk' => ?_
      rw [List.length_map, List.length_range] at hk'
      have := h (e + k) (by omega)
      rw [List.getD_eq_getElem _ _ (by omega)] at this
      simp only [succDesc, scvCircuitOutputs, List.getElem_drop, List.getElem_map,
        List.getElem_range, ← this]
      congr 1
      omega
    rw [this, List.range_add, List.range_add]
    simp [Function.comp_def]
  have key (A B D : List Bool) (hA : A.length = 3) (hB : B.length = n) :
      (A ++ B ++ D).take 3 = A ∧ ((A ++ B ++ D).drop 3).take n = B ∧
        (A ++ B ++ D).drop (3 + n) = D :=
    ⟨by rw [List.append_assoc, List.take_left' hA],
      by rw [List.append_assoc, List.drop_left' hA, List.take_left' hB],
      List.drop_left' (by simp [hA, hB])⟩
  obtain ⟨h₁, h₂, h₃⟩ := key ((List.range 3).map fun k => val (e + k))
    ((List.range n).map fun k => val (e + (3 + k)))
      ((List.range n).map fun k => val (e + (3 + n + k))) (by simp) (by simp)
  simp only [succGateInfo, hd, h₁, h₂, h₃, scvBitsToNum_map_range]

/-! ### The formula -/

-- The value of the gate `g`, which is gate `j` of a circuit with `n` inputs, is as it should be.
@[nolint docBlame]
def gateFm (n : ℕ) (g : SCVGate) (j : ℕ) : Fm :=
  if g.1 = 0 then
    if g.2.length = 1 ∧ g.2.headD 0 < n then iffOf (4 * j + 1) (4 * g.2.headD 0)
    else lit (4 * j + 1) false
  else if g.1 = 1 then lit (4 * j + 1) (decide (g.2.length = 1) && decide (g.2.headD 0 = 1))
  else if g.1 = 2 then
    if g.2.length = 1 then defines (4 * j + 1) (lit (4 * g.2.headD 0 + 1) false)
      (lit (4 * g.2.headD 0 + 1) true)
    else lit (4 * j + 1) false
  else if g.1 = 3 then defines (4 * j + 1) (allOf g.2 fun a => lit (4 * a + 1) true)
    (anyOf g.2 fun a => lit (4 * a + 1) false)
  else if g.1 = 4 then defines (4 * j + 1) (anyOf g.2 fun a => lit (4 * a + 1) true)
    (allOf g.2 fun a => lit (4 * a + 1) false)
  else lit (4 * j + 1) false

-- There is a successor with the mark `m`, and the digit `k` of the number of every such successor
-- is given by the literal of the atom `a k` with the sign `s k`.
@[nolint docBlame]
def moveFm (n m : ℕ) (a : ℕ → ℕ) (s : ℕ → Bool) : Fm :=
  .and (.dia (lit m true)) (allOf (List.range n) fun k => copyTo m (a k) (s k) (4 * k))

-- The value of a gate of kind `t` is as its kind and the values of its predecessors say.
@[nolint docBlame]
def kindFm (t : ℕ) : Fm :=
  if t = 1 then defines 3 (.and (atMarked 7 3 true) (atMarked 11 3 true))
    (.or (atMarked 7 3 false) (atMarked 11 3 false))
  else if t = 2 then defines 3 (.or (atMarked 7 3 true) (atMarked 11 3 true))
    (.and (atMarked 7 3 false) (atMarked 11 3 false))
  else if t = 3 then defines 3 (atMarked 7 3 false) (atMarked 7 3 true)
  else lit 3 (decide (t = 4))

-- The atom for the output `k` of a circuit whose outputs start at gate `e`.
@[nolint docBlame]
abbrev outAtom (e k : ℕ) : ℕ := 4 * (e + k) + 1

-- A gate of kind `t` that is not an input is constant or has earlier predecessors, and has the
-- right value.
@[nolint docBlame]
def ruleFm (n e t : ℕ) : Fm :=
  if t = 4 ∨ t = 5 then lit 3 (decide (t = 4))
  else .and (.and (ltNum n (fun k => outAtom e (3 + k)) fun b => 4 * b)
    (ltNum n (fun k => outAtom e (3 + n + k)) fun b => 4 * b)) (kindFm t)

-- The gate of a world is well-formed and has the right value, and the successors of the world exist
-- and have the right numbers. The outputs of `C` start at gate `e`.
@[nolint docBlame]
def localFm (n e : ℕ) (C : List SCVGate) (x : List Bool) : Fm :=
  .and (allOf C.zipIdx fun g => gateFm n g.1 g.2)
    (.and (moveFm n 7 (fun k => outAtom e (3 + k)) fun _ => true)
    (.and (moveFm n 11 (fun k => outAtom e (3 + n + k)) fun _ => true)
    (.and (allOf (List.range n) fun b =>
      moveFm n (4 * b + 2) (fun k => 4 * k) fun k => !decide (k = b))
    (.and (allOf (List.range n) fun i => .or (isNotNum n (fun b => 4 * b) i)
      (.and (isNum 3 (fun k => outAtom e k) 0) (lit 3 (x.getD i false))))
    (.or (anyOf (List.range n) fun i => isNum n (fun b => 4 * b) i)
      (allOf (List.range 8) fun t => .or (isNotNum 3 (fun k => outAtom e k) t) (ruleFm n e t)))))))

-- The formula of the circuit that `C` describes and its input `x`: the world stands for the last
-- gate, which is true, and the gates of all reachable worlds are as they should be.
@[nolint docBlame]
def circuitFm (n : ℕ) (C : List SCVGate) (x : List Bool) : Fm :=
  .and (allOf (List.range n) fun b => lit (4 * b) true)
    (.and (lit 3 true) (always (localFm n (C.length - (2 * n + 3)) C x)))

/-! ### Closed formulas -/

private theorem closedAt_allOf {κ : Type} {d : ℕ} {l : List κ} {F : κ → Fm}
    (h : ∀ k, (F k).ClosedAt d) : (allOf l F).ClosedAt d := by
  induction l with
  | nil => trivial
  | cons k l ih => exact ⟨h k, ih⟩

private theorem closedAt_anyOf {κ : Type} {d : ℕ} {l : List κ} {F : κ → Fm}
    (h : ∀ k, (F k).ClosedAt d) : (anyOf l F).ClosedAt d := by
  induction l with
  | nil => trivial
  | cons k l ih => exact ⟨h k, ih⟩

private theorem closedAt_lit {d a : ℕ} {s : Bool} : (lit a s).ClosedAt d := by
  cases s <;> trivial

private theorem closedAt_localFm {d n e : ℕ} {C : List SCVGate} {x : List Bool} :
    (localFm n e C x).ClosedAt d := by
  have h₁ {a : ℕ} {φ ψ : Fm} (h : φ.ClosedAt d) (h' : ψ.ClosedAt d) : (defines a φ ψ).ClosedAt d :=
    ⟨⟨closedAt_lit, h⟩, closedAt_lit, h'⟩
  have h₂ {m q : ℕ} {s : Bool} : (atMarked m q s).ClosedAt d := ⟨closedAt_lit, closedAt_lit⟩
  have h₃ {n m : ℕ} {a : ℕ → ℕ} {s : ℕ → Bool} : (moveFm n m a s).ClosedAt d :=
    ⟨closedAt_lit, closedAt_allOf fun _ => ⟨⟨closedAt_lit, h₂⟩, closedAt_lit, h₂⟩⟩
  have h₄ {n : ℕ} {a b : ℕ → ℕ} : (ltNum n a b).ClosedAt d :=
    closedAt_anyOf fun _ => ⟨closedAt_lit, closedAt_lit, closedAt_allOf fun _ => by
      split_ifs
      · exact h₁ closedAt_lit closedAt_lit
      · trivial⟩
  have h₅ {n k : ℕ} {a : ℕ → ℕ} : (isNum n a k).ClosedAt d := closedAt_allOf fun _ => closedAt_lit
  have h₆ {n k : ℕ} {a : ℕ → ℕ} : (isNotNum n a k).ClosedAt d :=
    closedAt_anyOf fun _ => closedAt_lit
  refine ⟨closedAt_allOf fun g => ?_, h₃, h₃, closedAt_allOf fun _ => h₃,
    closedAt_allOf fun _ => ⟨h₆, h₅, closedAt_lit⟩, closedAt_anyOf fun _ => h₅,
      closedAt_allOf fun t => ⟨h₆, ?_⟩⟩
  · unfold gateFm iffOf
    split_ifs
    all_goals first
      | exact closedAt_lit
      | exact h₁ closedAt_lit closedAt_lit
      | exact h₁ (closedAt_allOf fun _ => closedAt_lit) (closedAt_anyOf fun _ => closedAt_lit)
      | exact h₁ (closedAt_anyOf fun _ => closedAt_lit) (closedAt_allOf fun _ => closedAt_lit)
  · unfold ruleFm kindFm
    split_ifs
    all_goals first
      | exact closedAt_lit
      | exact ⟨⟨h₄, h₄⟩, closedAt_lit⟩
      | exact ⟨⟨h₄, h₄⟩, h₁ ⟨h₂, h₂⟩ ⟨h₂, h₂⟩⟩
      | exact ⟨⟨h₄, h₄⟩, h₁ h₂ h₂⟩

theorem closed_circuitFm {n : ℕ} {C : List SCVGate} {x : List Bool} : (circuitFm n C x).Closed :=
  ⟨closedAt_allOf fun _ => closedAt_lit, closedAt_lit, closedAt_localFm, Nat.one_pos⟩

/-! ### The meaning of the parts of the formula -/

section Meaning

variable {W : Type} {M : KripkeModel W ℕ} {env : ℕ → W → Prop} {w : W}

/-- The number of the gate that a world stands for. -/
private noncomputable def addr (M : KripkeModel W ℕ) (n : ℕ) (w : W) : ℕ :=
  num n fun b => value M w (4 * b)

private theorem getD_scvBitsOf {n b : ℕ} : (scvBitsOf (addr M n w) n).getD b false =
    (decide (b < n) && value M w (4 * b)) := by
  by_cases hb : b < n
  · rw [List.getD_eq_getElem _ _ (by simpa using hb)]
    simp only [scvBitsOf, List.getElem_map, List.getElem_range, ← Nat.testBit_eq_decide_div_mod_eq]
    exact testBit_num n _ b
  · rw [List.getD_eq_default _ _ (by simpa using hb)]
    simp [hb]

private theorem sat_gateFm {n j : ℕ} {g : SCVGate} : sat M env (gateFm n g j) w ↔
    value M w (4 * j + 1) = bitOf g (fun a => value M w (4 * a + 1))
      fun b => (scvBitsOf (addr M n w) n).getD b false := by
  simp only [getD_scvBitsOf]
  unfold gateFm bitOf
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ h₇
  · simp only [sat_iffOf, decide_eq_true h₂.1, decide_eq_true h₂.2, Bool.true_and]
  · rcases not_and_or.mp h₂ with h | h <;>
      simp only [sat_lit, decide_eq_false h, Bool.false_and, Bool.and_false]
  · exact sat_lit
  · rw [decide_eq_true h₅, Bool.true_and]
    exact sat_defines (by simp) (by simp)
  · simp [h₅]
  · exact sat_defines (by simp [sat_allOf]) (by simp [sat_anyOf])
  · rw [decide_eq_true h₇, Bool.true_and]
    exact sat_defines (by simp [sat_anyOf]) (by simp [sat_allOf])
  · simp [h₇]

private theorem sat_moveFm {n m : ℕ} {a : ℕ → ℕ} {s : ℕ → Bool} : sat M env (moveFm n m a s) w ↔
    (∃ v, M.rel w v ∧ value M v m = true) ∧ ∀ v, M.rel w v → value M v m = true →
      addr M n v = num n fun k => value M w (a k) == s k := by
  simp only [moveFm, sat_and, sat_dia, sat_lit, sat_allOf, List.mem_range, sat_copyTo]
  refine and_congr_right fun _ => ⟨fun h v hv hm => num_congr fun k hk => h k hk v hv hm,
    fun h k hk v hv hm => ?_⟩
  have := congrArg (Nat.testBit · k) (h v hv hm)
  simpa [addr, testBit_num, hk] using this

/-- The truth of the formula for the value of a gate, if `a` and `b` are the values of its
predecessors. -/
private theorem sat_kindFm {t : ℕ} {a b : Bool} (ha : ∃ v, M.rel w v ∧ value M v 7 = true)
    (ha' : ∀ v, M.rel w v → value M v 7 = true → value M v 3 = a)
    (hb : ∃ v, M.rel w v ∧ value M v 11 = true)
    (hb' : ∀ v, M.rel w v → value M v 11 = true → value M v 3 = b) :
    sat M env (kindFm t) w ↔ value M w 3 = kindBit t a b := by
  have h₁ (s : Bool) : sat M env (atMarked 7 3 s) w ↔ a = s := by
    obtain ⟨v, hv, hm⟩ := ha
    exact sat_atMarked.trans ⟨fun h => (ha' v hv hm).symm.trans (h v hv hm),
      fun h v hv hm => (ha' v hv hm).trans h⟩
  have h₂ (s : Bool) : sat M env (atMarked 11 3 s) w ↔ b = s := by
    obtain ⟨v, hv, hm⟩ := hb
    exact sat_atMarked.trans ⟨fun h => (hb' v hv hm).symm.trans (h v hv hm),
      fun h v hv hm => (hb' v hv hm).trans h⟩
  unfold kindFm kindBit
  split_ifs
  · exact sat_defines (by simp [h₁, h₂]) (by rw [sat_or, h₁, h₂, Bool.and_eq_false_iff])
  · exact sat_defines (by simp [h₁, h₂]) (by simp [h₁, h₂])
  · exact sat_defines (by simp [h₁]) (by simp [h₁])
  · exact sat_lit

/-- The meaning of the formula for one world, where `t`, `p₁` and `p₂` are the kind and the
predecessors that the atoms for the outputs of `C` give. -/
private theorem sat_localFm {n e t p₁ p₂ : ℕ} {C : List SCVGate} {x : List Bool}
    (ht : (num 3 fun k => value M w (outAtom e k)) = t)
    (hp₁ : (num n fun k => value M w (outAtom e (3 + k))) = p₁)
    (hp₂ : (num n fun k => value M w (outAtom e (3 + n + k))) = p₂) :
    sat M env (localFm n e C x) w ↔
      (∀ j g, C[j]? = some g → value M w (4 * j + 1) = bitOf g (fun a => value M w (4 * a + 1))
        fun b => (scvBitsOf (addr M n w) n).getD b false) ∧
      ((∃ v, M.rel w v ∧ value M v 7 = true) ∧
        ∀ v, M.rel w v → value M v 7 = true → addr M n v = p₁) ∧
      ((∃ v, M.rel w v ∧ value M v 11 = true) ∧
        ∀ v, M.rel w v → value M v 11 = true → addr M n v = p₂) ∧
      (∀ b < n, (∃ v, M.rel w v ∧ value M v (4 * b + 2) = true) ∧
        ∀ v, M.rel w v → value M v (4 * b + 2) = true → addr M n v = addr M n w ^^^ 2 ^ b) ∧
      (addr M n w < n → t = 0 ∧ value M w 3 = x.getD (addr M n w) false) ∧
      (addr M n w < n ∨ if t = 4 ∨ t = 5 then value M w 3 = decide (t = 4) else
        (p₁ < addr M n w ∧ p₂ < addr M n w) ∧ sat M env (kindFm t) w) := by
  have hflip (b : ℕ) (hb : b < n) : (num n fun k => value M w (4 * k) == !decide (k = b)) =
      addr M n w ^^^ 2 ^ b := by
    refine Nat.eq_of_testBit_eq fun k => ?_
    rw [Nat.testBit_xor, addr, testBit_num, testBit_num, Nat.testBit_two_pow]
    by_cases hk : k < n
    · by_cases hkb : k = b
      · subst hkb
        simp [hk]
      · simp [hk, hkb, Ne.symm hkb]
    · simp [hk, show b ≠ k by omega]
  have hlt {i : ℕ} (hi : i < n) : i < 2 ^ n := hi.trans Nat.lt_two_pow_self
  have ht8 : t < 2 ^ 3 := ht ▸ num_lt 3 _
  simp only [localFm, sat_and, sat_allOf, sat_anyOf, sat_or, sat_moveFm, sat_gateFm, sat_lit,
    List.mem_range, beq_true, hp₁, hp₂]
  refine and_congr ⟨fun h j g hg => h (g, j) (List.mem_zipIdx_iff_getElem?.mpr hg),
    fun h g hg => h g.2 g.1 (List.mem_zipIdx_iff_getElem?.mp hg)⟩ (and_congr_right fun _ =>
      and_congr_right fun _ => and_congr ?_ (and_congr ?_ (or_congr ?_ ?_)))
  · refine forall₂_congr fun b hb => and_congr_right fun _ => ?_
    rw [hflip b hb]
  · constructor
    · intro h hA
      rcases h _ hA with h | h
      · exact absurd rfl ((sat_isNotNum (hlt hA)).mp h)
      · exact ⟨ht ▸ (sat_isNum (by norm_num)).mp h.1, h.2⟩
    · intro h i hi
      by_cases hA : addr M n w = i
      · exact .inr ⟨(sat_isNum (by norm_num)).mpr (ht.trans (h (hA ▸ hi)).1), hA ▸ (h (hA ▸ hi)).2⟩
      · exact .inl ((sat_isNotNum (hlt hi)).mpr hA)
  · constructor
    · rintro ⟨i, hi, h⟩
      exact (((sat_isNum (hlt hi)).mp h : addr M n w = i)).trans_lt hi
    · exact fun h => ⟨_, h, (sat_isNum (hlt h)).mpr rfl⟩
  · have hr : sat M env (ruleFm n e t) w ↔ if t = 4 ∨ t = 5 then value M w 3 = decide (t = 4) else
        (p₁ < addr M n w ∧ p₂ < addr M n w) ∧ sat M env (kindFm t) w := by
      unfold ruleFm
      split_ifs
      · exact sat_lit
      · rw [sat_and, sat_and, sat_ltNum, sat_ltNum, hp₁, hp₂]
        exact Iff.rfl
    rw [← hr]
    constructor
    · intro h
      exact (h t ht8).resolve_left fun h' => (sat_isNotNum ht8).mp h' ht
    · intro h i hi
      by_cases hi' : t = i
      · exact .inr (hi' ▸ h)
      · exact .inl ((sat_isNotNum hi).mpr fun h' => hi' (ht.symm.trans h'))

/-! ### Correctness -/

private theorem succWellFormed_iff {n : ℕ} {C : List SCVGate} : succWellFormed C n ↔ ∀ i < 2 ^ n,
    (i < n → (succGateInfo C n i).1 = 0) ∧
      (i < n ∨ ((succGateInfo C n i).1 = 4 ∨ (succGateInfo C n i).1 = 5) ∨
        (succGateInfo C n i).2.1 < i ∧ (succGateInfo C n i).2.2 < i) := by
  refine forall₂_congr fun i _ => ?_
  obtain ⟨t, p, q⟩ := succGateInfo C n i
  by_cases h : i < n
  · simp [h]
  · match t with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp [h]
    | t + 6 => simp [h]

private theorem gateBit_eq_ite (C : List SCVGate) (n : ℕ) (x : List Bool) (i : ℕ) :
    gateBit C n x i = if i < n then x.getD i false else kindBit (succGateInfo C n i).1
      ((firstValues C n x i).getD (succGateInfo C n i).2.1 false)
        ((firstValues C n x i).getD (succGateInfo C n i).2.2 false) := by
  have hl (m : ℕ) : (firstValues C n x m).length = m := by
    induction m <;> simp_all [firstValues, List.range_succ, List.foldl_append]
  have h : firstValues C n x (i + 1) =
      firstValues C n x i ++ [succGateVal C n x (firstValues C n x i) i] := by
    simp [firstValues, List.range_succ, List.foldl_append]
  rw [← getD_firstValues C n x i.lt_succ_self, h, List.getD_append_right _ _ _ _ (hl i).le, hl,
    ← succGateVal_eq]
  simp

/-- Assume the descriptor circuit `C` is well-formed and has at least `2 * n + 3` gates. If the
formula holds at some world, then the described circuit is well-formed and its last gate is true. -/
private theorem of_sat_circuitFm {n : ℕ} {C : List SCVGate} {x : List Bool}
    (hC : succDescWellFormed C n) (h : sat M env (circuitFm n C x) w) :
    succWellFormed C n ∧ (succEval C n x).getLast? = some true := by
  obtain ⟨hlen, hwf⟩ := hC
  rw [wellFormedCircuit_iff] at hwf
  simp only [circuitFm, sat_and, sat_allOf, List.mem_range, sat_lit,
    sat_always closedAt_localFm] at h
  obtain ⟨hw, hv, hall⟩ := h
  generalize he : C.length - (2 * n + 3) = e at hall
  -- Every reachable world describes the gate with its number as `C` does.
  have hinfo (v : W) (hv : Relation.ReflTransGen M.rel w v) : succGateInfo C n (addr M n v) =
      (num 3 fun k => value M v (outAtom e k), num n fun k => value M v (outAtom e (3 + k)),
        num n fun k => value M v (outAtom e (3 + n + k))) := by
    have hgate := ((sat_localFm rfl rfl rfl).mp (hall v hv)).1
    refine succGateInfo_eq (val := fun j => value M v (4 * j + 1)) (by omega) fun j hj => ?_
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      have hg := List.getElem?_eq_getElem hj
      have hr := hwf _ _ hg
      rw [getD_scvCircuitEval (by simp) hwf hg, hgate _ _ hg]
      exact bitOf_congr fun a ha => ih a (hr a ha) ((hr a ha).trans hj)
  have hloc (v : W) (hv : Relation.ReflTransGen M.rel w v) := (sat_localFm
    (congrArg Prod.fst (hinfo v hv)).symm (congrArg (·.2.1) (hinfo v hv)).symm
      (congrArg (·.2.2) (hinfo v hv)).symm).mp (hall v hv)
  -- Every gate has a reachable world.
  have hreach (i : ℕ) (hi : i < 2 ^ n) :
      ∃ v, Relation.ReflTransGen M.rel w v ∧ addr M n v = i := by
    have : ∀ k ≤ n, ∃ v, Relation.ReflTransGen M.rel w v ∧
        ∀ b < k, (addr M n v).testBit b = i.testBit b := by
      intro k
      induction k with
      | zero => exact fun _ => ⟨w, .refl, by simp⟩
      | succ k ih =>
        intro hk
        obtain ⟨v, hv, h⟩ := ih (by omega)
        by_cases hb : (addr M n v).testBit k = i.testBit k
        · refine ⟨v, hv, fun b hb' => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hb' | rfl
          · exact h b hb'
          · exact hb
        · obtain ⟨⟨u, hu, hm⟩, hu'⟩ := (hloc v hv).2.2.2.1 k (by omega)
          refine ⟨u, hv.tail hu, fun b hb' => ?_⟩
          rw [hu' u hu hm, Nat.testBit_xor, Nat.testBit_two_pow]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hb' | rfl
          · simp [h b hb', show k ≠ b by omega]
          · simpa using (Bool.eq_not.mpr (Ne.symm hb)).symm
    obtain ⟨v, hv, h⟩ := this n le_rfl
    refine ⟨v, hv, Nat.eq_of_testBit_eq fun b => ?_⟩
    by_cases hb : b < n
    · exact h b hb
    · have hb := Nat.pow_le_pow_right two_pos (not_lt.mp hb)
      rw [addr, Nat.testBit_lt_two_pow ((num_lt n _).trans_le hb),
        Nat.testBit_lt_two_pow (hi.trans_le hb)]
  -- Every reachable world gives the value of its gate.
  have hval : ∀ i v, Relation.ReflTransGen M.rel w v → addr M n v = i →
      value M v 3 = gateBit C n x i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      rintro v hv rfl
      obtain ⟨-, ⟨hL, hL'⟩, ⟨hR, hR'⟩, -, hin, hrule⟩ := hloc v hv
      by_cases hi : addr M n v < n
      · rw [(hin hi).2, gateBit_eq_ite, ite_eq_left hi]
      · have hrule := hrule.resolve_left hi
        split_ifs at hrule with ht
        · rw [hrule, gateBit_eq_ite, ite_eq_right hi]
          rcases ht with ht | ht <;> simp [kindBit, ht]
        · obtain ⟨⟨h₁, h₂⟩, hk⟩ := hrule
          rw [gateBit_eq (not_lt.mp hi) rfl h₁ h₂]
          exact (sat_kindFm hL (fun u hu hm => ih _ h₁ u (hv.tail hu) (hL' u hu hm)) hR
            fun u hu hm => ih _ h₂ u (hv.tail hu) (hR' u hu hm)).mp hk
  constructor
  · rw [succWellFormed_iff]
    intro i hi
    obtain ⟨v, hv, rfl⟩ := hreach i hi
    obtain ⟨-, -, -, -, hin, hrule⟩ := hloc v hv
    refine ⟨fun h => (hin h).1, hrule.imp_right fun h => ?_⟩
    split_ifs at h with ht
    · exact .inl ht
    · exact .inr h.1
  · rw [getLast?_succEval, ← hval _ w .refl, hv]
    refine (num_eq_iff (Nat.sub_lt (Nat.two_pow_pos n) one_pos)).mpr fun b hb => ?_
    rw [hw b hb, Nat.testBit_two_pow_sub_one, decide_eq_true hb]

end Meaning

/-- The model whose worlds are marked copies of the gates of the described circuit. -/
private def gateModel (n : ℕ) (C : List SCVGate) (x : List Bool) :
    KripkeModel (ℕ × Fin (2 ^ n)) ℕ where
  nonempty_world := ⟨0, 0⟩
  rel w v := (v.1 = 7 ∧ v.2.val = (succGateInfo C n w.2).2.1) ∨
    (v.1 = 11 ∧ v.2.val = (succGateInfo C n w.2).2.2) ∨
      ∃ b < n, v.1 = 4 * b + 2 ∧ v.2.val = w.2.val ^^^ 2 ^ b
  valuation w a := (if a % 4 = 0 then w.2.val.testBit (a / 4)
    else if a % 4 = 1 then (scvCircuitEval C (scvBitsOf w.2 n) n).getD (a / 4) false
    else if a = 3 then gateBit C n x w.2 else decide (w.1 = a)) = true

/-- Assume the descriptor circuit `C` is well-formed and has at least `2 * n + 3` gates. If the
described circuit is well-formed and its last gate is true, then the formula holds in the model of
marked copies of its gates. -/
private theorem sat_circuitFm {n : ℕ} {C : List SCVGate} {x : List Bool} {env}
    (hC : succDescWellFormed C n) (h : succWellFormed C n)
    (hx : (succEval C n x).getLast? = some true) : sat (gateModel n C x) env (circuitFm n C x)
      (0, ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) one_pos⟩) := by
  obtain ⟨hlen, hwf⟩ := hC
  rw [wellFormedCircuit_iff] at hwf
  rw [succWellFormed_iff] at h
  rw [getLast?_succEval, Option.some_inj] at hx
  set M := gateModel n C x with hM
  -- The values of the atoms.
  have hbit (v : ℕ × Fin (2 ^ n)) (b : ℕ) : value M v (4 * b) = v.2.val.testBit b := by
    simp [value, hM, gateModel]
  have hgate (v : ℕ × Fin (2 ^ n)) (j : ℕ) :
      value M v (4 * j + 1) = (scvCircuitEval C (scvBitsOf v.2 n) n).getD j false := by
    simp [value, hM, gateModel, show (4 * j + 1) % 4 = 1 by omega,
      show (4 * j + 1) / 4 = j by omega]
  have hvalue (v : ℕ × Fin (2 ^ n)) : value M v 3 = gateBit C n x v.2 := by
    simp [value, hM, gateModel]
  have hmark (v : ℕ × Fin (2 ^ n)) (b : ℕ) : value M v (4 * b + 2) = true ↔ v.1 = 4 * b + 2 := by
    simp [value, hM, gateModel, show (4 * b + 2) % 4 = 2 by omega,
      show 4 * b + 2 ≠ 3 by omega]
  have h₇ (v : ℕ × Fin (2 ^ n)) : value M v 7 = true ↔ v.1 = 7 := by
    simp [value, hM, gateModel]
  have h₁₁ (v : ℕ × Fin (2 ^ n)) : value M v 11 = true ↔ v.1 = 11 := by
    simp [value, hM, gateModel]
  have haddr (v : ℕ × Fin (2 ^ n)) : addr M n v = v.2 :=
    (num_eq_iff v.2.isLt).mpr fun b _ => hbit v b
  simp only [circuitFm, sat_and, sat_allOf, List.mem_range, sat_lit,
    sat_always closedAt_localFm, hbit, hvalue]
  refine ⟨fun b hb => by rw [Nat.testBit_two_pow_sub_one, decide_eq_true hb], hx, fun v _ => ?_⟩
  generalize he : C.length - (2 * n + 3) = e
  have hinfo := succGateInfo_eq (i := v.2) (e := e) (val := fun j => value M v (4 * j + 1))
    (by omega) fun j _ => (hgate v j).symm
  obtain ⟨h₁, h₂⟩ := h v.2 v.2.isLt
  have hp₁ : (succGateInfo C n v.2).2.1 < 2 ^ n := by simp only [hinfo, num_lt]
  have hp₂ : (succGateInfo C n v.2).2.2 < 2 ^ n := by simp only [hinfo, num_lt]
  refine (sat_localFm (congrArg Prod.fst hinfo).symm (congrArg (·.2.1) hinfo).symm
    (congrArg (·.2.2) hinfo).symm).mpr ?_
  have hL (u : ℕ × Fin (2 ^ n)) (hu : M.rel v u) (hm : u.1 = 7) :
      u.2.val = (succGateInfo C n v.2).2.1 := by
    rcases hu with ⟨-, h⟩ | ⟨h, -⟩ | ⟨b, -, h, -⟩
    · exact h
    all_goals omega
  have hR (u : ℕ × Fin (2 ^ n)) (hu : M.rel v u) (hm : u.1 = 11) :
      u.2.val = (succGateInfo C n v.2).2.2 := by
    rcases hu with ⟨h, -⟩ | ⟨-, h⟩ | ⟨b, -, h, -⟩
    · omega
    · exact h
    · omega
  have hL' : ∃ u, M.rel v u ∧ u.1 = 7 := ⟨(7, ⟨_, hp₁⟩), .inl ⟨rfl, rfl⟩, rfl⟩
  have hR' : ∃ u, M.rel v u ∧ u.1 = 11 := ⟨(11, ⟨_, hp₂⟩), .inr (.inl ⟨rfl, rfl⟩), rfl⟩
  simp only [haddr, hmark, h₇, h₁₁, hgate, hvalue]
  refine ⟨fun j g hg => getD_scvCircuitEval (by simp) hwf hg, ⟨hL', hL⟩, ⟨hR', hR⟩, fun b hb =>
    ⟨⟨(4 * b + 2, ⟨v.2.val ^^^ 2 ^ b, Nat.xor_lt_two_pow v.2.isLt
      (Nat.pow_lt_pow_right one_lt_two hb)⟩), .inr (.inr ⟨b, hb, rfl, rfl⟩), rfl⟩,
        fun u hu hm => ?_⟩, fun hi => ⟨h₁ hi, by rw [gateBit_eq_ite, ite_eq_left hi]⟩, ?_⟩
  · rcases hu with ⟨h, -⟩ | ⟨h, -⟩ | ⟨b', -, h, h'⟩
    · omega
    · omega
    · obtain rfl : b' = b := by omega
      exact h'
  · by_cases hi : v.2.val < n
    · exact .inl hi
    · refine .inr ?_
      split_ifs with ht
      · rw [gateBit_eq_ite, ite_eq_right hi]
        rcases ht with ht | ht <;> simp [kindBit, ht]
      · have hp := (h₂.resolve_left hi).resolve_left ht
        refine ⟨hp, (sat_kindFm (a := gateBit C n x (succGateInfo C n v.2).2.1)
          (b := gateBit C n x (succGateInfo C n v.2).2.2) (by simpa only [h₇] using hL')
            (fun u hu hm => ?_) (by simpa only [h₁₁] using hR') fun u hu hm => ?_).mpr ?_⟩
        · rw [hvalue, hL u hu ((h₇ u).mp hm)]
        · rw [hvalue, hR u hu ((h₁₁ u).mp hm)]
        · rw [hvalue, gateBit_eq (not_lt.mp hi) rfl hp.1 hp.2]

-- The formula of a circuit describes its value. If the circuit `C` with `n` inputs is well-formed
-- and has at least `2 * n + 3` gates, then its formula is satisfiable if and only if the circuit
-- that it describes is well-formed and has a last gate that is true on the input `x`.
theorem satisfiable_circuitFm_iff {n : ℕ} {C : List SCVGate} {x : List Bool}
    (hC : succDescWellFormed C n) :
    (∃ (W : Type) (M : KripkeModel W ℕ) (w : W), sat M (fun _ _ => False) (circuitFm n C x) w) ↔
      succWellFormed C n ∧ (succEval C n x).getLast? = some true :=
  ⟨fun ⟨_, _, _, h⟩ => of_sat_circuitFm hC h, fun h => ⟨_, _, _, sat_circuitFm hC h.1 h.2⟩⟩

end MetaMathlibExt.Complexity.KeyTheorems.MuCalculusEXPTIMEComplete.Internal
