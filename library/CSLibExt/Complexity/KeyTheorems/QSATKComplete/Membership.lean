/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.QSATKComplete.Blocks
import CSLibExt.Complexity.KeyTheorems.QSATKComplete.Verifier
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# QSAT membership

Each bounded word assigns one maximal run in prefix order, not label order. A lookup folds
updates at just the requested label, so the verifier never needs to encode a function.
The raw input length bounds every run even for noncanonical successful decodings.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.QSATKComplete

open Cslib.Complexity.Classes Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding

private abbrev Prefix := List (Bool × ℕ)
private abbrev Matrix := List QBFMatrixGate
private abbrev Word := List Bool

private def spanLen (e : Bool) (p : Prefix) : ℕ :=
  p.foldr (fun y n => if y.1 == e then n + 1 else 0) 0

private def labels (e : Bool) (p : Prefix) : List ℕ :=
  (p.take (spanLen e p)).map Prod.snd

private def rest (e : Bool) (p : Prefix) : Prefix := p.drop (spanLen e p)

private theorem span_le (e : Bool) (p : Prefix) : spanLen e p ≤ p.length := by
  induction p with
  | nil => exact le_rfl
  | cons y p ih =>
    simp only [spanLen, List.foldr_cons, List.length_cons] at ih ⊢
    split <;> omega

private theorem label_length (e : Bool) (p : Prefix) : (labels e p).length = spanLen e p := by
  rw [labels, List.length_map, List.length_take, min_eq_left (span_le e p)]

private theorem split_run (e : Bool) (p : Prefix) :
    (labels e p).map (Prod.mk e) ++ rest e p = p ∧ (rest e p).head?.map Prod.fst ≠ some e := by
  induction p with
  | nil => simp [labels, rest]
  | cons y p ih =>
    obtain ⟨b, i⟩ := y
    by_cases h : b = e
    · subst b
      have hs : spanLen e ((e, i) :: p) = spanLen e p + 1 := by simp [spanLen]
      simpa only [labels, rest, hs, List.take_succ_cons, List.drop_succ_cons, List.map_cons,
        List.cons_append, List.cons.injEq, true_and] using ih
    · have hs : spanLen e ((b, i) :: p) = 0 := by simp [spanLen, h]
      simp [labels, rest, hs, h]

private def shape (k : ℕ) (e : Bool) (p : Prefix) : Prop :=
  blockCount p = k ∧ (p = [] ∨ p.head?.map Prod.fst = some e)

private theorem shape_zero (e : Bool) (p : Prefix) : shape 0 e p ↔ p = [] := by
  rcases p with _ | ⟨⟨b, i⟩, p⟩ <;> simp [shape, blockCount]

private theorem shape_succ (k : ℕ) (e : Bool) (p : Prefix) :
    shape (k + 1) e p ↔ 0 < spanLen e p ∧ shape k (!e) (rest e p) := by
  have hpos : 0 < spanLen e p ↔ p.head?.map Prod.fst = some e := by
    rcases p with _ | ⟨⟨b, i⟩, p⟩
    · simp [spanLen]
    · by_cases h : b = e <;> simp [spanLen, h]
  have hnext : rest e p = [] ∨ (rest e p).head?.map Prod.fst = some (!e) := by
    have h := (split_run e p).2
    cases hr : rest e p with
    | nil => exact Or.inl rfl
    | cons y q =>
      obtain ⟨b, v⟩ := y
      rw [hr] at h
      right
      change some b = _
      exact congrArg some (by cases e <;> cases b <;> simp_all)
  have hcount (hp : 0 < spanLen e p) : blockCount p = 1 + blockCount (rest e p) := by
    have hne : labels e p ≠ [] := by
      intro h
      rw [← label_length, h, List.length_nil] at hp
      omega
    have h := count_run e (labels e p) (rest e p) hne (split_run e p).2
    rwa [(split_run e p).1] at h
  constructor
  · rintro ⟨hc, h | h⟩
    · simp [h, blockCount] at hc
    · have hp := hpos.mpr h
      rw [hcount hp] at hc
      exact ⟨hp, by omega, hnext⟩
  · rintro ⟨hp, hc, _⟩
    exact ⟨by rw [hcount hp, hc, Nat.add_comm], Or.inr (hpos.mp hp)⟩

private def pad (n : ℕ) (w : Word) := (w ++ List.replicate n false).take n

private theorem choose_padded {n l : ℕ} {e : Bool} {F F' : Word → Prop} {G : Prop}
    (hn : n ≤ l) (hf : ∀ w, w.length ≤ l → (F w ↔ G ∧ F' (pad n w))) :
    chooseWord e (fun w => w.length ≤ l) F ↔ G ∧ chooseWord e (fun v => v.length = n) F' := by
  have h : chooseWord e (fun w => w.length ≤ l) F ↔
      chooseWord e (fun v => v.length = n) (fun v => G ∧ F' v) := by
    refine chooseWord_onto (pad n) (fun w _ => ?_) ?_ hf
    · simp [pad]
    · intro v hv
      exact ⟨v, hv.le.trans hn, by unfold pad; rw [← hv, List.take_left]⟩
  rw [h]
  cases e <;> simp only [chooseWord, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨fun h => ⟨(h (List.replicate n false) List.length_replicate).1,
      fun v hv => (h v hv).2⟩, fun h v hv => ⟨h.1, h.2 v hv⟩⟩
  · exact ⟨fun ⟨v, hv, hg, h⟩ => ⟨hg, v, hv, h⟩,
      fun ⟨hg, v, hv, h⟩ => ⟨v, hv, hg, h⟩⟩

private def play (A : Matrix) : ℕ → Bool → Prefix → (ℕ → Bool) → List Word → Bool
  | 0, _, p, a, _ => p.isEmpty && decide ((qbfCircuitEval A a).getLast? = some true)
  | k + 1, e, p, a, ws =>
    decide (0 < spanLen e p) && play A k (!e) (rest e p)
      (putBits (labels e p) (pad (spanLen e p) (listHead ws)) a) ws.tail

private theorem alt_play (x : Word) (A : Matrix) (k : ℕ) (e : Bool) (p : Prefix) (a : ℕ → Bool)
    (G : Prop) (R : Word × List Word → Bool) (hp : p.length ≤ x.length)
    (hR : ∀ ws, R (x, ws) = true ↔ G ∧ play A k e p a ws = true) :
    AltQuant id k e R x ↔ (G ∧ shape k e p) ∧ EvalQBFK p A a := by
  induction k generalizing e p a G R with
  | zero =>
    rw [AltQuant, hR, play, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, shape_zero]
    cases p <;> simp [EvalQBFK]
  | succ k ih =>
    have he : EvalQBFK p A a ↔ chooseWord e (fun v => v.length = spanLen e p)
        (fun v => EvalQBFK (rest e p) A (putBits (labels e p) v a)) := by
      have h := eval_run e (labels e p) (rest e p) A a
      rwa [(split_run e p).1, label_length] at h
    rw [alt_succ, he, shape_succ]
    refine choose_padded ((span_le e p).trans hp) ?_
    intro w _
    have hl : (rest e p).length ≤ x.length := by rw [rest, List.length_drop]; omega
    rw [ih (!e) (rest e p) (putBits (labels e p) (pad (spanLen e p) w) a)
      (G ∧ 0 < spanLen e p) _ hl]
    · simp only [and_assoc]
    · intro ws
      rw [hR, play, Bool.and_eq_true, decide_eq_true_eq, listHead_cons, List.tail_cons, and_assoc]

section Complexity

variable {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]

private theorem poly_span {p : α → Prefix} (hp : IsPolyTime p) (e : Bool) :
    UPoly fun x => spanLen e (p x) := by
  have hn : UPoly fun q : α × List Unit × Bool × ℕ => q.2.1.length :=
    upoly_length (isPolyTime_prod_snd.comp isPolyTime_prod_fst)
  have hb : IsPolyTime fun q : α × List Unit × Bool × ℕ => q.2.2.1 :=
    (isPolyTime_prod_snd.comp isPolyTime_prod_snd).comp isPolyTime_prod_fst
  refine upoly_foldr_drop (f := fun _ y n => if y.1 == e then n + 1 else 0) hp
    (UPoly.ite (isPolyTime_fun_combine (· == ·) hb (isPolyTime_fun_const e))
      (hn.add (upoly_const 1)) (upoly_const 0)) (upoly_const 0) (upoly_length hp) ?_
  intro x j
  exact (span_le e _).trans (by rw [List.length_drop]; omega)

private theorem poly_pad {n : α → ℕ} {w : α → Word} (hn : UPoly n) (hw : IsPolyTime w) :
    IsPolyTime fun x => pad (n x) (w x) := by
  have h := (isPolyTime_fun_pair hw (isPolyTime_replicate_false hn)).comp isPolyTime_list_append
  exact isPolyTime_congr (isPolyTime_take h hn) fun _ => by rw [List.length_replicate]; rfl

private theorem read_updates (ps : List (ℕ × Bool)) (a : ℕ → Bool) (i : ℕ) :
    ps.foldl (fun b y => if decide (i = y.1) then y.2 else b) (a i) =
      ps.foldl (fun f y => Function.update f y.1 y.2) a i := by
  induction ps generalizing a with
  | nil => rfl
  | cons y ps ih =>
    rw [List.foldl_cons, List.foldl_cons, ← ih, Function.update_apply]
    simp only [decide_eq_true_eq]

private theorem poly_put {vs : α → List ℕ} {w : α → Word} {a : α → ℕ → Bool}
    (hv : IsPolyTime vs) (hw : IsPolyTime w) (ha : IsPolyTime fun q : α × ℕ => a q.1 q.2) :
    IsPolyTime fun q : α × ℕ => putBits (vs q.1) (w q.1) (a q.1) q.2 := by
  let Q := (α × ℕ) × Bool × ℕ × Bool
  have hy : IsPolyTime fun q : Q => q.2.2 := isPolyTime_prod_snd.comp isPolyTime_prod_snd
  have hb : IsPolyTime fun q : Q => if decide (q.1.2 = q.2.2.1) then q.2.2.2 else q.2.1 :=
    isPolyTime_fun_ite ((isPolyTime_fun_pair (isPolyTime_prod_fst.comp isPolyTime_prod_snd)
      (hy.comp isPolyTime_prod_fst)).comp PolyRaw.natEq.isPolyTime) (hy.comp isPolyTime_prod_snd)
        (isPolyTime_prod_snd.comp isPolyTime_prod_fst)
  refine isPolyTime_congr (isPolyTime_foldl
    (step := fun q b y => if decide (q.2 = y.1) then y.2 else b)
    (isPolyTime_prod_fst.comp (isPolyTime_zip hv hw)) ha hb 1 ?_) ?_
  · intro q k
    rw [encode_bool, Polynomial.eval_one]
    exact le_rfl
  · intro q
    exact read_updates _ _ _

private theorem poly_play {A : α → Matrix} {p : α → Prefix} {a : α → ℕ → Bool}
    {ws : α → List Word} (hA : IsPolyTime A) (hp : IsPolyTime p)
    (ha : IsPolyTime fun q : α × ℕ => a q.1 q.2) (hw : IsPolyTime ws) (k : ℕ) (e : Bool) :
    IsPolyTime fun x => play (A x) k e (p x) (a x) (ws x) := by
  induction k generalizing e p a ws with
  | zero => exact isPolyTime_fun_and (hp.comp isPolyTime_list_isEmpty) (poly_last hA ha)
  | succ k ih =>
    have hn := poly_span hp e
    have ht : IsPolyTime fun x => (p x).take (spanLen e (p x)) :=
      isPolyTime_congr (isPolyTime_take hp hn) fun _ => by rw [List.length_replicate]
    have hr : IsPolyTime fun x => rest e (p x) :=
      isPolyTime_congr (isPolyTime_drop hp hn) fun _ => by rw [List.length_replicate]; rfl
    have hv : IsPolyTime fun x => labels e (p x) :=
      isPolyTime_map (g := fun _ => Prod.snd) ht (isPolyTime_prod_snd.comp isPolyTime_prod_snd)
    have hu := poly_put hv (poly_pad hn (hw.comp isPolyTime_listHead)) ha
    exact isPolyTime_fun_and (isPolyTime_ult (upoly_const 0) hn)
      (ih hr hu (hw.comp isPolyTime_list_tail) (!e))

end Complexity

private def verify (k : ℕ) (q : Word × List Word) : Bool :=
  let i := decodeD (α := Prefix × Matrix) q.1
  ((bitDecode (α := Prefix × Matrix) q.1).isSome && validMatrix i.1 i.2) &&
    play i.2 k true i.1 (fun _ => false) q.2

private theorem poly_verify (k : ℕ) : IsPolyTime (verify k) := by
  have hd : IsPolyTime fun q : Word × List Word => decodeD (α := Prefix × Matrix) q.1 :=
    isPolyTime_prod_fst.comp PolyDecode.isPolyTime_decodeD
  exact isPolyTime_fun_and (isPolyTime_fun_and
    (isPolyTime_prod_fst.comp (PolyDecode.isPolyTime_isSome (α := Prefix × Matrix)))
    (hd.comp poly_validMatrix)) (poly_play (hd.comp isPolyTime_prod_snd)
      (hd.comp isPolyTime_prod_fst) (a := fun _ _ => false) (isPolyTime_fun_const false)
        isPolyTime_prod_snd k true)

/-- For every positive number of blocks, circuit QSAT lies in the corresponding existential
level. The length of the raw input suffices as a bound for each quantified word. -/
public theorem qsat_mem (k : ℕ) : qsatKDec (k + 1) ∈ SigmaK (k + 1) := by
  refine ⟨Polynomial.X, verify (k + 1), poly_verify _, fun x => ?_⟩
  simp only [Polynomial.eval_X]
  let i := decodeD (α := Prefix × Matrix) x
  have hl : i.1.length ≤ x.length := by
    unfold i decodeD
    cases h : bitDecode (α := Prefix × Matrix) x with
    | none => exact Nat.zero_le _
    | some z => exact decoded_fst_list_length_le h
  have ht := alt_play x i.2 (k + 1) true i.1 (fun _ => false)
    (((bitDecode (α := Prefix × Matrix) x).isSome && validMatrix i.1 i.2) = true)
      (verify (k + 1)) hl (fun _ => Iff.of_eq (Bool.and_eq_true _ _))
  refine Iff.trans ?_ ht.symm
  unfold i decodeD qsatKDec
  cases h : bitDecode (α := Prefix × Matrix) x with
  | none => simp
  | some z =>
    obtain ⟨p, A⟩ := z
    simp only [Option.getD_some, Option.isSome_some, Bool.true_and, validMatrix_iff,
      decide_eq_true_eq, shape]
    cases p with
    | nil => simp [blockCount]
    | cons y p => simp only [List.cons_ne_nil, false_or]; tauto

end MetaMathlibExt.Complexity.KeyTheorems.QSATKComplete
