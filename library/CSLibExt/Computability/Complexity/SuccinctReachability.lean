/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolySpaceIteration
public import Mathlib.Logic.Relation
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.Savitch

/-!
# Reachability in succinctly presented graphs is in polynomial space

A graph on the bitstrings of a given length is presented succinctly when its edges are given by a
polynomial-time test. Such a graph has exponentially many vertices, but a problem which asks one
reachability query about it is in `PSPACE` (`mem_PSPACE_of_reach`).

Source: derived here.
-/

namespace Cslib.Complexity.SuccinctReachability

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.Classes Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop

set_option autoImplicit false

/-! ### Enumerating bit vectors -/

-- Little-endian successor on bit vectors, with wrap-around.
private def inc : List Bool → List Bool
  | [] => []
  | false :: w => true :: w
  | true :: w => false :: inc w

private theorem polyInc : PolyRaw inc := by
  let step (c b : Bool) : Bool × List Bool := (c && b, [xor c b])
  have h (w : List Bool) (c : Bool) :
      scan step (fun _ => []) c w = if c then inc w else w := by
    induction w generalizing c with
    | nil => cases c <;> rfl
    | cons b w ih => cases c <;> cases b <;> simp [scan, step, ih, inc]
  refine (PolyRaw.of_bits (polyScan step (fun _ => []) true)).congr fun w => by simp [h]

-- The `n` low bits of `j`, least significant first.
private def bits : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, j => decide (j % 2 = 1) :: bits n (j / 2)

private theorem length_bits (n j : ℕ) : (bits n j).length = n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [bits, ih]

private theorem inc_bits (n j : ℕ) : inc (bits n j) = bits n (j + 1) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · have h₁ : (j + 1) % 2 = 1 := by omega
      have h₂ : (j + 1) / 2 = j / 2 := by omega
      simp [bits, h, h₁, h₂, inc]
    · have h₁ : (j + 1) % 2 = 0 := by omega
      have h₂ : (j + 1) / 2 = j / 2 + 1 := by omega
      simp [bits, h, h₁, h₂, inc, ih]

private theorem bits_zero (n : ℕ) : bits n 0 = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bits, ih, List.replicate_succ]

private theorem any_bits (n j : ℕ) : (bits n j).any id = true ↔ j % 2 ^ n ≠ 0 := by
  induction n generalizing j with
  | zero => simp [bits, Nat.mod_one]
  | succ n ih =>
    have h₁ : j % 2 ^ (n + 1) = j % 2 + 2 * (j / 2 % 2 ^ n) := by
      rw [pow_succ']; exact Nat.mod_mul
    have := ih (j / 2)
    simp only [bits, List.any_cons, id, Bool.or_eq_true, decide_eq_true_eq, this, h₁]
    omega

private theorem exists_bits (w : List Bool) : ∃ j < 2 ^ w.length, bits w.length j = w := by
  induction w with
  | nil => exact ⟨0, by simp, rfl⟩
  | cons b w ih =>
    obtain ⟨j, hj, h⟩ := ih
    refine ⟨2 * j + b.toNat, ?_, ?_⟩
    · have := b.toNat_lt
      rw [List.length_cons, pow_succ]; omega
    · have := b.toNat_lt
      have h₁ : (2 * j + b.toNat) / 2 = j := by omega
      have h₂ : (2 * j + b.toNat) % 2 = b.toNat := by omega
      simp only [List.length_cons, bits, h₁, h₂, h]
      cases b <;> simp

/-! ### Midpoint recursion on bit vectors -/

variable (R : List Bool → List Bool → Prop) (n : ℕ)

-- A path of at most `2 ^ l` steps from `u` to `v`, by the midpoint recursion.
private def Mid : ℕ → List Bool → List Bool → Prop
  | 0, u, v => u = v ∨ R u v
  | l + 1, u, v => ∃ w, w.length = n ∧ Mid l u w ∧ Mid l w v

private theorem mid_iff (u v : List Bool) (hu : u.length = n) (hv : v.length = n) :
    Mid R n n u v ↔
      Relation.ReflTransGen (fun a b => a.length = n ∧ b.length = n ∧ R a b) u v := by
  classical
  let C := List.Vector Bool n
  let S : C → C → Prop := fun a b => R a.1 b.1
  have key : ∀ l (a b : C), Mid R n l a.1 b.1 ↔ Savitch.reachIn S l a b = true := by
    intro l
    induction l with
    | zero =>
      intro a b
      have : a = b ↔ a.1 = b.1 := Subtype.ext_iff
      simp [Mid, Savitch.reachIn, S, this]
    | succ l ih =>
      intro a b
      simp only [Mid, Savitch.reachIn, decide_eq_true_eq]
      constructor
      · rintro ⟨w, hw, h₁, h₂⟩
        exact ⟨⟨w, hw⟩, (ih _ _).mp h₁, (ih _ _).mp h₂⟩
      · rintro ⟨w, h₁, h₂⟩
        exact ⟨w.1, w.2, (ih _ _).mpr h₁, (ih _ _).mpr h₂⟩
  refine (key n ⟨u, hu⟩ ⟨v, hv⟩).trans ((Savitch.reachIn_iff_relatesWithinSteps _ _ _).trans ?_)
  constructor
  · rintro ⟨m, -, hm⟩
    have := hm.reflTransGen
    exact this.lift Subtype.val fun a b h => ⟨a.2, b.2, h⟩
  · intro h
    have h' : Relation.ReflTransGen S ⟨u, hu⟩ ⟨v, hv⟩ := by
      clear key
      induction h with
      | refl => exact .refl
      | @tail b c _ hbc ih => exact (ih hbc.1).tail (c := ⟨c, hbc.2.1⟩) hbc.2.2
    obtain ⟨m, hm, hlt⟩ := h'.relatesInSteps_lt_encard
    refine ⟨m, ?_, hm⟩
    have hle := hlt.le.trans (Set.encard_le_encard (Set.subset_univ _))
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card] at hle
    have : Fintype.card C = 2 ^ n := by simp [C, card_vector]
    rw [this] at hle
    exact_mod_cast hle

/-! ### The search machine -/

section Machine

variable {κ : Type}

-- A pending query: remaining levels in unary, its two ends, the midpoint under test, and whether
-- the first half has succeeded.
private abbrev Frame := (List Bool × (List Bool × List Bool)) × (List Bool × Bool)

-- The context; whether an answer is being returned, and which; the current query; the stack.
private abbrev St (κ : Type) :=
  κ × (((Bool × Bool) × (List Bool × (List Bool × List Bool))) × List Frame)

private def top (s : St κ) : Frame := s.2.2.headD (([], ([], [])), ([], false))

variable (E : κ × (List Bool × List Bool) → Bool) (z : κ → List Bool)

private def step (s : St κ) : St κ :=
  if s.2.1.1.1 then
    if s.2.2.isEmpty then s
    else if s.2.1.1.2 then
      if (top s).2.2 then (s.1, (((true, true), s.2.1.2), s.2.2.tail))
      else (s.1, (((false, false), ((top s).1.1.tail, ((top s).2.1, (top s).1.2.2))),
        ((top s).1, ((top s).2.1, true)) :: s.2.2.tail))
    else if (inc (top s).2.1).any id then
      (s.1, (((false, false), ((top s).1.1.tail, ((top s).1.2.1, inc (top s).2.1))),
        ((top s).1, (inc (top s).2.1, false)) :: s.2.2.tail))
    else (s.1, (((true, false), s.2.1.2), s.2.2.tail))
  else if s.2.1.2.1.isEmpty then
    (s.1, (((true, decide (s.2.1.2.2.1 = s.2.1.2.2.2) || E (s.1, s.2.1.2.2)), s.2.1.2), s.2.2))
  else (s.1, (((false, false), (s.2.1.2.1.tail, (s.2.1.2.2.1, z s.1))),
    (s.2.1.2, (z s.1, false)) :: s.2.2))

private def done (s : St κ) : Bool := s.2.1.1.1 && s.2.2.isEmpty

private def ans (s : St κ) : Bool := s.2.1.1.2

section Poly

variable [BitstringEncoding κ] {E z}

private theorem polyStep (hE : PolyRaw E) (hz : PolyRaw z) : PolyRaw (step E z) := by
  have c : PolyRaw fun s : St κ => s.1 := .fst
  have r : PolyRaw fun s : St κ => s.2 := .snd
  have stk : PolyRaw fun s : St κ => s.2.2 := r.comp .snd
  have cur : PolyRaw fun s : St κ => s.2.1 := r.comp .fst
  have ret : PolyRaw fun s : St κ => s.2.1.1.1 := (cur.comp .fst).comp .fst
  have b : PolyRaw fun s : St κ => s.2.1.1.2 := (cur.comp .fst).comp .snd
  have q : PolyRaw fun s : St κ => s.2.1.2 := cur.comp .snd
  have lvl : PolyRaw fun s : St κ => s.2.1.2.1 := q.comp .fst
  have uv : PolyRaw fun s : St κ => s.2.1.2.2 := q.comp .snd
  have hzc : PolyRaw fun s : St κ => z s.1 := c.comp hz
  have t : PolyRaw fun s : St κ => top s := stk.headD_comp _
  have t1 : PolyRaw fun s : St κ => (top s).1 := t.comp .fst
  have t2 : PolyRaw fun s : St κ => (top s).2 := t.comp .snd
  have tl : PolyRaw fun s : St κ => (top s).1.1.tail := (t1.comp .fst).tailList
  have tw : PolyRaw fun s : St κ => (top s).2.1 := t2.comp .fst
  have ti : PolyRaw fun s : St κ => inc (top s).2.1 := tw.comp polyInc
  have ff : PolyRaw fun _ : St κ => (false, false) := .const _
  exact ret.ite (stk.isEmpty_comp.ite .id (b.ite ((t2.comp .snd).ite
      (c.pair (((PolyRaw.const _).pair q).pair stk.tailList))
      (c.pair ((ff.pair (tl.pair (tw.pair ((t1.comp .snd).comp .snd)))).pair
        ((t1.pair (tw.pair (.const true))).cons stk.tailList))))
    ((ti.any_comp (p := fun _ b => b) .snd).ite
      (c.pair ((ff.pair (tl.pair (((t1.comp .snd).comp .fst).pair ti))).pair
        ((t1.pair (ti.pair (.const false))).cons stk.tailList)))
      (c.pair (((PolyRaw.const _).pair q).pair stk.tailList)))))
    (lvl.isEmpty_comp.ite
      (c.pair ((((PolyRaw.const true).pair (((uv.comp .fst).decide_eq (uv.comp .snd)).or_comp
        ((c.pair uv).comp hE))).pair q).pair stk))
      (c.pair ((ff.pair (lvl.tailList.pair ((uv.comp .fst).pair hzc))).pair
        ((q.pair (hzc.pair (.const false))).cons stk))))

private theorem polyDone : PolyRaw (done (κ := κ)) :=
  (((PolyRaw.snd.comp .fst).comp .fst).comp .fst).and_comp (PolyRaw.snd.comp .snd).isEmpty_comp

private theorem polyAns : PolyRaw (ans (κ := κ)) :=
  ((PolyRaw.snd.comp .fst).comp .fst).comp .snd

end Poly

/-! ### Correctness of the search machine -/

variable (c : κ) (n : ℕ)

private def FrameOK (f : Frame) : Prop :=
  f.1.1.length ≤ n ∧ f.1.2.1.length = n ∧ f.1.2.2.length = n ∧ f.2.1.length = n

private def Inv (s : St κ) : Prop :=
  s.1 = c ∧ s.2.1.2.1.length ≤ n ∧ s.2.1.2.2.1.length = n ∧ s.2.1.2.2.2.length = n ∧
    (∀ f ∈ s.2.2, FrameOK n f) ∧ s.2.2.length ≤ n

-- The machine runs from `s` to `s'`; before `s'` it is not done and satisfies the invariant.
private def Runs (s s' : St κ) : Prop :=
  ∃ t, (step E z)^[t] s = s' ∧ ∀ i < t, done ((step E z)^[i] s) = false ∧
    Inv c n ((step E z)^[i] s)

variable {E z c n}

private theorem Runs.refl (s : St κ) : Runs E z c n s s := ⟨0, rfl, by simp⟩

private theorem Runs.trans {s₁ s₂ s₃ : St κ} (h₁ : Runs E z c n s₁ s₂) (h₂ : Runs E z c n s₂ s₃) :
    Runs E z c n s₁ s₃ := by
  obtain ⟨t, rfl, ht⟩ := h₁
  obtain ⟨u, rfl, hu⟩ := h₂
  refine ⟨t + u, by rw [Nat.add_comm, Function.iterate_add_apply], fun i hi => ?_⟩
  rcases Nat.lt_or_ge i t with h | h
  · exact ht i h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact hu j (by omega)

private theorem Runs.one {s s' : St κ} (h : step E z s = s') (hd : done s = false)
    (hi : Inv c n s) : Runs E z c n s s' :=
  ⟨1, h, fun i hi' => by obtain rfl : i = 0 := by omega
                         exact ⟨hd, hi⟩⟩

private abbrev call (c : κ) (l u v : List Bool) (stk : List Frame) : St κ :=
  (c, (((false, false), (l, (u, v))), stk))

private abbrev ret (c : κ) (b : Bool) (q : List Bool × (List Bool × List Bool))
    (stk : List Frame) : St κ :=
  (c, (((true, b), q), stk))

private def QueryOK (n : ℕ) (q : List Bool × (List Bool × List Bool)) : Prop :=
  q.1.length ≤ n ∧ q.2.1.length = n ∧ q.2.2.length = n

private theorem runs_call (hz : z c = List.replicate n false) :
    ∀ (l u v : List Bool) (stk : List Frame), u.length = n → v.length = n →
      (∀ f ∈ stk, FrameOK n f) → stk.length + l.length ≤ n →
      ∃ b q, (b = true ↔ Mid (fun a b => E (c, (a, b)) = true) n l.length u v) ∧ QueryOK n q ∧
        Runs E z c n (call c l u v stk) (ret c b q stk) := by
  intro l
  induction l with
  | nil =>
    intro u v stk hu hv hstk hlen
    refine ⟨decide (u = v) || E (c, (u, v)), ([], (u, v)), by simp [Mid], ⟨by simp, hu, hv⟩,
      Runs.one (by simp [step]) (by simp [done]) ⟨rfl, by simp, hu, hv, hstk, by simpa using hlen⟩⟩
  | cons a l ih =>
    intro u v stk hu hv hstk hlen
    simp only [List.length_cons] at hlen
    have hfr (w : List Bool) (hw : w.length = n) (b : Bool) :
        ∀ f ∈ ((a :: l, (u, v)), (w, b)) :: stk, FrameOK n f := by
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨by simp; omega, hu, hv, hw⟩
      · exact hstk f hf
    -- if the midpoint `bits n j` fails, `next` says how the search goes on
    have attempt : ∀ j, (∀ q sec, QueryOK n q →
          ¬ (Mid (fun a b => E (c, (a, b)) = true) n l.length u (bits n j) ∧
            Mid (fun a b => E (c, (a, b)) = true) n l.length (bits n j) v) →
          ∃ b q', (b = true ↔ Mid (fun a b => E (c, (a, b)) = true) n (l.length + 1) u v) ∧
            QueryOK n q' ∧ Runs E z c n
              (ret c false q (((a :: l, (u, v)), (bits n j, sec)) :: stk)) (ret c b q' stk)) →
        ∃ b q, (b = true ↔ Mid (fun a b => E (c, (a, b)) = true) n (l.length + 1) u v) ∧
          QueryOK n q ∧ Runs E z c n
            (call c l u (bits n j) (((a :: l, (u, v)), (bits n j, false)) :: stk))
            (ret c b q stk) := by
      intro j next
      have hw := length_bits n j
      obtain ⟨b₁, q₁, hb₁, hq₁, h₁⟩ := ih u (bits n j)
        (((a :: l, (u, v)), (bits n j, false)) :: stk) hu hw (hfr _ hw _) (by simp; omega)
      cases b₁ with
      | false =>
        obtain ⟨b, q, hb, hq, h⟩ := next q₁ false hq₁ fun h => by simp [← hb₁] at h
        exact ⟨b, q, hb, hq, h₁.trans h⟩
      | true =>
        obtain ⟨b₂, q₂, hb₂, hq₂, h₂⟩ := ih (bits n j) v
          (((a :: l, (u, v)), (bits n j, true)) :: stk) hw hv (hfr _ hw _) (by simp; omega)
        have h₁₂ := h₁.trans ((Runs.one (by simp [step, top]) (by simp [done]) ⟨rfl, hq₁.1,
          hq₁.2.1, hq₁.2.2, hfr _ hw _, show stk.length + 1 ≤ n by omega⟩).trans h₂)
        cases b₂ with
        | false =>
          obtain ⟨b, q, hb, hq, h⟩ := next q₂ true hq₂ fun h => by simp [← hb₂] at h
          exact ⟨b, q, hb, hq, h₁₂.trans h⟩
        | true =>
          refine ⟨true, q₂, ?_, hq₂, h₁₂.trans (Runs.one (by simp [step, top]) (by simp [done])
            ⟨rfl, hq₂.1, hq₂.2.1, hq₂.2.2, hfr _ hw _, show stk.length + 1 ≤ n by omega⟩)⟩
          simp only [true_iff, Mid]
          exact ⟨_, hw, hb₁.mp rfl, hb₂.mp rfl⟩
    -- test the midpoints `bits n j`, `bits n (j + 1)`, …
    have loop : ∀ k j, j + k + 1 = 2 ^ n →
        (∀ i < j, ¬ (Mid (fun a b => E (c, (a, b)) = true) n l.length u (bits n i) ∧
          Mid (fun a b => E (c, (a, b)) = true) n l.length (bits n i) v)) →
        ∃ b q, (b = true ↔ Mid (fun a b => E (c, (a, b)) = true) n (l.length + 1) u v) ∧
          QueryOK n q ∧ Runs E z c n
            (call c l u (bits n j) (((a :: l, (u, v)), (bits n j, false)) :: stk))
            (ret c b q stk) := by
      intro k
      induction k with
      | zero =>
        intro j hj hfail
        refine attempt j fun q sec hq hno => ⟨false, q, ?_, hq, Runs.one ?_ (by simp [done])
          ⟨rfl, hq.1, hq.2.1, hq.2.2, hfr _ (length_bits n j) _,
            show stk.length + 1 ≤ n by omega⟩⟩
        · simp only [Bool.false_eq_true, Mid, false_iff, not_exists, not_and]
          intro w hw h₁ h₂
          obtain ⟨i, hi, he⟩ := exists_bits w
          rw [hw] at hi he
          subst he
          rcases Nat.lt_or_ge i j with h | h
          · exact hfail i h ⟨h₁, h₂⟩
          · obtain rfl : i = j := by omega
            exact hno ⟨h₁, h₂⟩
        · have : (inc (bits n j)).any id = false := by
            rw [inc_bits, Bool.eq_false_iff, Ne, any_bits]
            simp [show j + 1 = 2 ^ n by omega]
          simp [step, top, this]
      | succ k ihk =>
        intro j hj hfail
        refine attempt j fun q sec hq hno => ?_
        obtain ⟨b, q', hb, hq', h⟩ := ihk (j + 1) (by omega) fun i hi => by
          rcases Nat.lt_or_ge i j with h | h
          · exact hfail i h
          · obtain rfl : i = j := by omega
            exact hno
        refine ⟨b, q', hb, hq', (Runs.one ?_ (by simp [done]) ⟨rfl, hq.1, hq.2.1, hq.2.2,
          hfr _ (length_bits n j) _, show stk.length + 1 ≤ n by omega⟩).trans h⟩
        have : true ∈ bits n (j + 1) := by
          have := (any_bits n (j + 1)).mpr (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
          simpa using this
        simp [step, top, this, inc_bits]
    obtain ⟨b, q, hb, hq, h⟩ := loop (2 ^ n - 1) 0 (by have := Nat.one_le_two_pow (n := n); omega)
      (by simp)
    refine ⟨b, q, hb, hq, (Runs.one ?_ (by simp [done]) ⟨rfl, by simp; omega, hu, hv, hstk,
      show stk.length ≤ n by omega⟩).trans h⟩
    simp [step, hz, bits_zero]

/-! ### Size of the states -/

private theorem length_encode_bits (w : List Bool) : (bitEncode w).length = 3 * w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [PolyRaw.encode_cons, List.length_append, length_delimit, ih, PolyRaw.encode_bool]
    simp; omega

private theorem length_encode_le {α : Type} [BitstringEncoding α] (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ B) : (bitEncode l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp [PolyRaw.encode_nil]
  | cons a l ih =>
    have h₁ := h a List.mem_cons_self
    have h₂ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h₃ := Nat.add_one_mul l.length (2 * B + 1)
    rw [PolyRaw.encode_cons, List.length_append, length_delimit, List.length_cons]
    omega

private theorem length_state_le [BitstringEncoding κ] {s : St κ} (h : Inv c n s) :
    (bitEncode s).length ≤ 2 * (bitEncode c).length + 50 * (n + 1) + n * (100 * (n + 1)) := by
  obtain ⟨c', ⟨⟨⟨r, b⟩, l, u, v⟩, stk⟩⟩ := s
  obtain ⟨rfl, hl, hu, hv, hf, hs⟩ := h
  simp only at hl hu hv hf hs
  have h₁ := length_encode_le stk (49 * (n + 1)) fun f hm => by
    obtain ⟨⟨l, u, v⟩, w, b⟩ := f
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hf _ hm
    simp only at h₁ h₂ h₃ h₄
    simp only [PolyRaw.encode_pair, List.length_append, length_delimit, length_encode_bits,
      PolyRaw.encode_bool, List.length_singleton, h₂, h₃, h₄]
    omega
  have h₂ : stk.length * (2 * (49 * (n + 1)) + 1) ≤ n * (100 * (n + 1)) :=
    Nat.mul_le_mul hs (by omega)
  simp only [PolyRaw.encode_pair, List.length_append, length_delimit, length_encode_bits,
    PolyRaw.encode_bool, List.length_singleton, hu, hv]
  omega

end Machine

/-- **Reachability in a succinctly presented graph is in polynomial space.** Let $\kappa$ be a type
of graph presentations with a canonical bitstring encoding. Let $c$ be a raw polynomial-time map
from bitstrings to $\kappa$, let $E$ be a raw polynomial-time test on triples of a presentation and
two bitstrings, let $z$ be a raw polynomial-time map from $\kappa$ to bitstrings of zeros, and let
$\mathrm{post}$ be a raw polynomial-time test on pairs of a presentation and a Boolean. For
$a \in \kappa$ let $n = |z(a)|$, and let $G_a$ be the graph on the bitstrings of length $n$ with an
edge from $u$ to $v$ when $E(a, u, v)$ is true. If $L$ is a decision problem such that for every
bitstring $x$, $L(x) = \mathrm{post}(c(x), b)$, where $b$ is the truth value of the statement that
$1^n$ is reachable from $0^n$ in $G_{c(x)}$ with $n = |z(c(x))|$, then $L$ is in $\mathrm{PSPACE}$.

The graph $G_a$ has $2^n$ vertices.

Source: derived here. -/
public theorem mem_PSPACE_of_reach {κ : Type} [BitstringEncoding κ] {L : DecisionProblem}
    {c : List Bool → κ} {E : κ × (List Bool × List Bool) → Bool} {z : κ → List Bool}
    {post : κ × Bool → Bool} (hc : PolyRaw c) (hE : PolyRaw E) (hz : PolyRaw z)
    (hpost : PolyRaw post) (hz₀ : ∀ a, z a = List.replicate (z a).length false)
    (h : ∀ x b, (b = true ↔ Relation.ReflTransGen
      (fun u v => u.length = (z (c x)).length ∧ v.length = (z (c x)).length ∧
        E (c x, (u, v)) = true)
      (List.replicate (z (c x)).length false) (List.replicate (z (c x)).length true)) →
      L x = post (c x, b)) :
    L ∈ PSPACE := by
  have hinit : PolyRaw fun x => call (c x) (z (c x)) (z (c x)) ((z (c x)).map fun _ => true) [] :=
    hc.pair (((PolyRaw.const (false, false)).pair ((hc.comp hz).pair ((hc.comp hz).pair
      (PolyRaw.listMap (f := fun _ _ => true) (hc.comp hz) (.const _))))).pair .nil)
  have hlc : ∃ p : Polynomial ℕ, ∀ x, (bitEncode (c x)).length ≤ p.eval x.length :=
    IsPolyTime.length_bound (hc.isPolyTime.comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode)
  have hlz : ∃ p : Polynomial ℕ, ∀ x, (z (c x)).length ≤ p.eval x.length :=
    IsPolyTime.length_bound (hc.comp hz).isPolyTime
  obtain ⟨p, hp⟩ := hlc
  obtain ⟨q, hq⟩ := hlz
  refine mem_PSPACE_of_iterate hinit (polyStep hE hz) polyDone
    (out := fun s => post (s.1, ans s)) ((PolyRaw.fst.pair polyAns).comp hpost)
    (2 * p + 50 * (q + 1) + q * (100 * (q + 1))) fun x => ?_
  set n := (z (c x)).length with hn
  obtain ⟨b, r, hb, hr, t, ht, hlt⟩ := runs_call (E := E) (z := z) (c := c x) (n := n) (hz₀ _)
    (z (c x)) (z (c x)) ((z (c x)).map fun _ => true) [] rfl (by simp [hn]) (by simp) (by simp [hn])
  have hinv : ∀ i ≤ t, Inv (c x) n ((step E z)^[i]
      (call (c x) (z (c x)) (z (c x)) ((z (c x)).map fun _ => true) [])) := by
    intro i hi
    rcases Nat.lt_or_ge i t with h' | h'
    · exact (hlt i h').2
    · obtain rfl : i = t := by omega
      rw [ht]
      exact ⟨rfl, hr.1, hr.2.1, hr.2.2, by simp, Nat.zero_le _⟩
  refine ⟨t, by rw [ht]; rfl, fun i hi => (hlt i hi).1, ?_, fun i hi => ?_⟩
  · rw [ht]
    refine (h x b (hb.trans ?_)).symm
    rw [← hn, mid_iff _ n _ _ rfl (by simp [hn])]
    have h₁ : (z (c x)).map (fun _ => true) = List.replicate n true := by
      simp [hn, List.map_const']
    rw [h₁, hz₀ (c x)]
  · refine (length_state_le (hinv i hi)).trans ?_
    have h₁ := hp x
    have h₂ : n ≤ q.eval x.length := hq x
    have h₃ : n * (100 * (n + 1)) ≤ q.eval x.length * (100 * (q.eval x.length + 1)) :=
      Nat.mul_le_mul h₂ (by omega)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_one]
    omega

end Cslib.Complexity.SuccinctReachability
