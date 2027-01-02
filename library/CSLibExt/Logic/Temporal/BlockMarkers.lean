/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.HyperLTL
public import MathlibExt.Dynamics.EventuallyPeriodicSequence

/-!
# Synchronized trace blocks for HyperLTL

`encode` writes a pair of marker bits and separates all data bits by zeros. `test` is an LTL
formula over the whole target alphabet. The translation uses the indexed HyperLTL grammar of
`Cslib.HyperLTL.satisfies_ofIndexed`, in which the only base formulas are indexed atoms.
-/

@[expose] public section

namespace Cslib.HyperLTL.BlockMarkers

open HMuWanted MetaMathlibExt
open LTL.Word

variable {P A : Type*} {r m n : ℕ}

/-- The length of a block for `r` source propositions. -/
def width (r : ℕ) := 2 * r + 3

/-- Encode `t` with `p` as the only active proposition. With zero-based enumeration `e`,
block `n` begins with `110` and has the bit for `a` at offset `2 * e a + 3`. -/
def encode (e : P ≃ Fin r) (p : A) (t : Trace P) : Trace A := fun j =>
  {q | q = p ∧ (j % width r < 2 ∨
    ∃ a, j % width r = 2 * (e a).val + 3 ∧ a ∈ t (j / width r))}

/-- Read the data bits at the prescribed offsets, ignoring the other positions. -/
def decode (e : P ≃ Fin r) (p : A) (w : Trace A) : Trace P := fun k =>
  {a | p ∈ w (width r * k + (2 * (e a).val + 3))}

/-- `p` holds now and at the next position. -/
def marker (p : A) : LTL.Formula A := .and (.atom p) (.next (.atom p))

private abbrev Holds (w : Trace A) (k : ℕ) (φ : LTL.Formula A) :=
  SatisfiesAt (fun (s : Set A) a => a ∈ s) ⟨w⟩ k φ

private abbrev AtTime (φ : SynchronousBody A n) (ρ : HMuWanted.Assignment A n) (k : ℕ) :=
  (fun _ => k) ∈ synchronousDenote φ ρ

private theorem until_blocks {d : ℕ} (hd : 0 < d) (f g : ℕ → Prop) :
    (∃ j, (d ∣ j ∧ g j) ∧ ∀ i < j, ¬d ∣ i ∨ f i) ↔
      ∃ k, g (d * k) ∧ ∀ l < k, f (d * l) := by
  constructor
  · rintro ⟨_, ⟨⟨k, rfl⟩, hg⟩, hf⟩
    exact ⟨k, hg, fun l hl => (hf _ (Nat.mul_lt_mul_of_pos_left hl hd)).resolve_left
      (not_not.mpr (dvd_mul_right d l))⟩
  · rintro ⟨k, hg, hf⟩
    refine ⟨d * k, ⟨dvd_mul_right _ _, hg⟩, fun i hi => ?_⟩
    by_cases h : d ∣ i
    · obtain ⟨l, rfl⟩ := h
      exact .inr (hf l ((Nat.mul_lt_mul_left hd).mp hi))
    · exact .inl h

/-- Conjunction in the indexed grammar with just negation and disjunction as Boolean operations. -/
def both (b c : SynchronousBody A n) : SynchronousBody A n :=
  .neg (.disj (.neg b) (.neg c))

private theorem both_iff (b c : SynchronousBody A n) (ρ : HMuWanted.Assignment A n) (k : ℕ) :
    AtTime (both b c) ρ k ↔ AtTime b ρ k ∧ AtTime c ρ k := by
  change (¬(¬AtTime b ρ k ∨ ¬AtTime c ρ k)) ↔ _
  tauto

/-- Index an LTL formula by the innermost variable. Use `p ∨ ¬ p` at that variable for truth. -/
def index (p : A) : LTL.Formula A → SynchronousBody A (n + 1)
  | .atom a => .atom a 0
  | .top => .disj (.atom p 0) (.neg (.atom p 0))
  | .not b => .neg (index p b)
  | .and b c => both (index p b) (index p c)
  | .next b => .next (index p b)
  | .until b c => .until (index p b) (index p c)

private theorem index_iff (p : A) (φ : LTL.Formula A) (z : Trace A)
    (ρ : HMuWanted.Assignment A n) (k : ℕ) : AtTime (index p φ) (Fin.cons z ρ) k ↔ Holds z k φ := by
  induction φ generalizing k with
  | atom a =>
    rw [index, Holds, satisfiesAt_atom]
    change a ∈ (Fin.cons z ρ : HMuWanted.Assignment A (n + 1)) 0 k ↔ a ∈ z k
    rw [Fin.cons_zero]
  | top =>
    rw [index]
    exact iff_true_intro (Classical.em _)
  | not b ih => rw [index]; exact not_congr (ih k)
  | and b c hb hc => rw [index, both_iff]; exact and_congr (hb k) (hc k)
  | next b ih => rw [index, Holds, satisfiesAt_next]; exact ih (k + 1)
  | «until» b c hb hc =>
    rw [index, Holds, SatisfiesAt, Satisfies.until_iff]
    exact exists_congr fun i => and_congr ((hc (k + i)).trans satisfiesAt_drop.symm)
      (forall₂_congr fun j _ => (hb (k + j)).trans satisfiesAt_drop.symm)

/-- The extra trace has index zero. Old indices move up by one. Next skips a block and
until tests its right operand only at markers, ignoring other positions on the left. -/
def matrix (e : P ≃ Fin r) (p : A) : SynchronousBody P n → SynchronousBody A (n + 1)
  | .atom a i => SynchronousBody.next^[2 * (e a).val + 3] (.atom p i.succ)
  | .next b => SynchronousBody.next^[width r] (matrix e p b)
  | .neg b => .neg (matrix e p b)
  | .disj b c => .disj (matrix e p b) (matrix e p c)
  | .until b c => .until (.disj (.neg (index p (marker p))) (matrix e p b))
      (both (index p (marker p)) (matrix e p c))

private theorem advance (b : SynchronousBody A n) (ρ : HMuWanted.Assignment A n) (k j : ℕ) :
    AtTime (SynchronousBody.next^[j] b) ρ k ↔ AtTime b ρ (k + j) := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', show k + j.succ = k + 1 + j by omega]
    exact ih (k + 1)

private theorem matrix_iff (e : P ≃ Fin r) (p : A)
    (bit : ∀ (t : Trace P) (k : ℕ) (a : P),
      p ∈ encode e p t (width r * k + (2 * (e a).val + 3)) ↔ a ∈ t k)
    (mark : ∀ (t : Trace P) j, Holds (encode e p t) j (marker p) ↔ width r ∣ j)
    (b : SynchronousBody P n) (ρ : HMuWanted.Assignment P n) (z : Trace P) (k : ℕ) :
    AtTime (matrix e p b) (Fin.cons (encode e p z) (encode e p ∘ ρ)) (width r * k) ↔
      AtTime b ρ k := by
  let σ : HMuWanted.Assignment A (n + 1) := Fin.cons (encode e p z) (encode e p ∘ ρ)
  induction b generalizing k with
  | atom a i =>
    rw [matrix, advance]
    change p ∈ σ i.succ (width r * k + (2 * (e a).val + 3)) ↔ a ∈ ρ i k
    rw [show σ i.succ = encode e p (ρ i) by simp [σ]]
    exact bit _ _ _
  | next b ih =>
    rw [matrix, advance, ← Nat.mul_succ]
    exact ih (k + 1)
  | neg b ih => rw [matrix]; exact not_congr (ih k)
  | disj b c hb hc => rw [matrix]; exact or_congr (hb k) (hc k)
  | «until» b c hb hc =>
    rw [matrix]
    let f (j : ℕ) := AtTime (matrix e p b) σ (width r * k + j)
    let g (j : ℕ) := AtTime (matrix e p c) σ (width r * k + j)
    have hm (j) : AtTime (index p (marker p)) σ (width r * k + j) ↔ width r ∣ j :=
      (index_iff p _ _ _ _).trans ((mark z _).trans (Nat.dvd_add_iff_right
        (dvd_mul_right _ _)).symm)
    refine Iff.trans ?_ ((until_blocks (d := width r) (by unfold width; omega) f g).trans ?_)
    · exact exists_congr fun j => and_congr ((both_iff _ _ _ _).trans
        (and_congr (hm j) Iff.rfl)) (forall₂_congr fun i _ => or_congr (not_congr (hm i)) Iff.rfl)
    · exact exists_congr fun j => and_congr (by simpa only [f, g, Nat.mul_add] using hc (k + j))
        (forall₂_congr fun i _ => by simpa only [f, g, Nat.mul_add] using hb (k + i))

private theorem slot (e : P ≃ Fin r) (p q : A) (t : Trace P) (k i : ℕ) (hi : i < width r) :
    q ∈ encode e p t (width r * k + i) ↔ q = p ∧
      (i < 2 ∨ ∃ a, i = 2 * (e a).val + 3 ∧ a ∈ t k) := by
  have hd : 0 < width r := by unfold width; omega
  simp only [encode, Set.mem_ofPred_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hi,
    Nat.mul_add_div hd, Nat.div_eq_of_lt hi, Nat.add_zero]

private theorem read_bit (e : P ≃ Fin r) (p : A) (t : Trace P) (k : ℕ) (a : P) :
    p ∈ encode e p t (width r * k + (2 * (e a).val + 3)) ↔ a ∈ t k := by
  rw [slot e p p t k _ (by unfold width; omega)]
  constructor
  · rintro ⟨_, h | ⟨b, hb, hmem⟩⟩
    · omega
    · have : a = b := e.injective (Fin.ext (by omega))
      exact this.symm ▸ hmem
  · exact fun ha => ⟨rfl, .inr ⟨a, rfl, ha⟩⟩

private theorem marker_at (p : A) (t : Trace A) (j : ℕ) :
    Holds t j (marker p) ↔ p ∈ t j ∧ p ∈ t (j + 1) := by
  change (Holds t j (.atom p) ∧ Holds t j (.next (.atom p))) ↔ _
  simp only [Holds, satisfiesAt_next, satisfiesAt_atom]
  rfl

private theorem marked (e : P ≃ Fin r) (p : A) (t : Trace P) (j : ℕ) :
    Holds (encode e p t) j (marker p) ↔ width r ∣ j := by
  have hd : 0 < width r := by unfold width; omega
  rw [marker_at]
  constructor
  · let i := j % width r
    have hi : i < width r := Nat.mod_lt _ hd
    have he : j = width r * (j / width r) + i := (Nat.div_add_mod j _).symm
    rintro ⟨h, h'⟩
    rw [he, slot e p p _ _ _ hi] at h
    have hlt : i + 1 < width r := by
      unfold width at hi ⊢
      rcases h.2 with h0 | ⟨a, ha, _⟩ <;> omega
    rw [he, Nat.add_assoc, slot e p p _ _ _ hlt] at h'
    apply Nat.dvd_iff_mod_eq_zero.mpr
    change i = 0
    rcases h.2 with h0 | ⟨a, ha, _⟩ <;> rcases h'.2 with h1 | ⟨b, hb, _⟩ <;> omega
  · rintro ⟨k, rfl⟩
    constructor
    · rw [← Nat.add_zero (width r * k), slot e p p t k 0 hd]
      exact ⟨rfl, .inl (by decide)⟩
    · rw [slot e p p t k 1 (by unfold width; omega)]
      exact ⟨rfl, .inl (by decide)⟩

/-- Conjoin the formulas selected by a finite list. The empty list denotes truth. -/
def conjoin {ι : Type*} (l : List ι) (f : ι → LTL.Formula A) : LTL.Formula A :=
  l.foldr (fun i b => .and (f i) b) .top

/-- The range test starts at a marker, propagates markers one block at a time, requires
zeros at all positive even offsets, and globally excludes every proposition except `p`.
`b` enumerates the entire target alphabet. -/
def test (r : ℕ) (b : Fin m ≃ A) (p : A) : LTL.Formula A :=
  .and (marker p) (.and
    (.always (.imp (marker p) (.and (LTL.Formula.next^[width r] (marker p))
      (conjoin (List.range (r + 1)) fun i => LTL.Formula.next^[2 * i + 2] (.not (.atom p))))))
    (conjoin (List.ofFn b) fun q =>
      if b.symm q = b.symm p then .top else .always (.not (.atom q))))

private theorem conjoin_iff {ι : Type*} (l : List ι) (f : ι → LTL.Formula A)
    (w : Trace A) (k : ℕ) : Holds w k (conjoin l f) ↔ ∀ i ∈ l, Holds w k (f i) := by
  induction l with
  | nil => simp [Holds, conjoin, SatisfiesAt, Satisfies.top_iff]
  | cons i l ih =>
    rw [List.forall_mem_cons]
    exact and_congr Iff.rfl ih

private theorem next_iff (w : Trace A) (k j : ℕ) (φ : LTL.Formula A) :
    Holds w k (LTL.Formula.next^[j] φ) ↔ Holds w (k + j) φ := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Holds, satisfiesAt_next, show k + j.succ = k + 1 + j by omega]
    exact ih (k + 1)

private theorem test_iff (r : ℕ) (b : Fin m ≃ A) (p : A) (w : Trace A) :
    Holds w 0 (test r b p) ↔ Holds w 0 (marker p) ∧
      (∀ j, Holds w j (marker p) → Holds w (j + width r) (marker p) ∧
        ∀ i ≤ r, p ∉ w (j + (2 * i + 2))) ∧ (∀ q, q ≠ p → ∀ j, q ∉ w j) := by
  apply and_congr Iff.rfl
  apply and_congr
  · rw [Satisfies.always_iff]
    refine forall_congr' fun j => ?_
    rw [SatisfiesAt, Satisfies.imp_iff]
    refine imp_congr_right fun _ => and_congr (next_iff w j _ _) ?_
    refine (conjoin_iff _ _ w j).trans ?_
    simp only [List.mem_range, Nat.lt_succ_iff, next_iff]
    exact forall₂_congr fun i _ => not_congr (satisfiesAt_atom (w := ⟨w⟩))
  · refine (conjoin_iff _ _ w 0).trans ?_
    rw [List.forall_mem_ofFn_iff, b.surjective.forall]
    refine forall_congr' fun q => ?_
    by_cases he : b q = p
    · rw [ite_eq_left (congrArg b.symm he)]
      simp [he, Holds, SatisfiesAt, Satisfies.top_iff]
    · rw [ite_eq_right (b.symm.injective.ne he), imp_iff_right he]
      exact Satisfies.always_iff.trans (forall_congr' fun _ => not_congr
        (satisfiesAt_atom (w := ⟨w⟩)))

private theorem test_encode (e : P ≃ Fin r) (b : Fin m ≃ A) (p : A) (t : Trace P) :
    Holds (encode e p t) 0 (test r b p) := by
  rw [test_iff]
  refine ⟨(marked e p t 0).mpr (dvd_zero _), ?_, fun q hq j hj => hq hj.1⟩
  intro j hj
  obtain ⟨k, rfl⟩ := (marked e p t j).mp hj
  refine ⟨(marked e p t _).mpr (dvd_add (dvd_mul_right _ _) (dvd_refl _)), ?_⟩
  intro i hi h
  rw [slot e p p t k _ (by unfold width; omega)] at h
  rcases h.2 with h | ⟨a, ha, _⟩ <;> omega

private theorem reconstruct (e : P ≃ Fin r) (b : Fin m ≃ A) (p : A) (w : Trace A)
    (hw : Holds w 0 (test r b p)) : encode e p (decode e p w) = w := by
  obtain ⟨h0, hstep, hother⟩ := (test_iff r b p w).mp hw
  have hm (k : ℕ) : Holds w (width r * k) (marker p) := by
    induction k with
    | zero => simpa using h0
    | succ k ih => rw [Nat.mul_succ]; exact (hstep _ ih).1
  have recover (k i : ℕ) (hi : i < width r) :
      p ∈ encode e p (decode e p w) (width r * k + i) ↔ p ∈ w (width r * k + i) := by
    rw [slot e p p _ k i hi]
    constructor
    · rintro ⟨_, h | ⟨a, rfl, ha⟩⟩
      · have hbit := (marker_at p w _).mp (hm k)
        rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · exact hbit.1
        · exact hbit.2
      · exact ha
    · intro h
      refine ⟨rfl, ?_⟩
      by_cases hlt : i < 2
      · exact .inl hlt
      have hzero := (hstep _ (hm k)).2
      unfold width at hi
      by_cases he : i % 2 = 0
      · have hsep := hzero ((i - 2) / 2) (by omega)
        rw [show 2 * ((i - 2) / 2) + 2 = i by omega] at hsep
        exact (hsep h).elim
      · let a : Fin r := ⟨(i - 3) / 2, by omega⟩
        have ha : i = 2 * (e (e.symm a)).val + 3 := by rw [e.apply_symm_apply]; dsimp [a]; omega
        exact .inr ⟨e.symm a, ha, by rw [ha] at h; exact h⟩
  funext j
  apply Set.ext
  intro q
  by_cases he : q = p
  · subst q
    rw [← Nat.div_add_mod j (width r)]
    exact recover _ _ (Nat.mod_lt _ (by unfold width; omega))
  · exact iff_of_false (fun h => he h.1) (hother q he j)

private theorem periodic_iff (e : P ≃ Fin r) (p : A) (t : Trace P) :
    IsUltimatelyPeriodic t ↔ IsUltimatelyPeriodic (encode e p t) := by
  have hd : 0 < width r := by unfold width; omega
  constructor
  · intro h
    obtain ⟨l, N, hl, hrep⟩ := IsEventuallyPeriodic.witness_spec h
    refine IsEventuallyPeriodic.of_witness (n₀ := width r * N) (Nat.mul_pos hd hl) ?_
    intro j hj
    have hq : N ≤ j / width r := (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])
    simp only [encode, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hd, hrep _ hq]
  · intro h
    obtain ⟨l, N, hl, hrep⟩ := IsEventuallyPeriodic.witness_spec h
    have repeat_mul (j : ℕ) (hj : N ≤ j) (k : ℕ) :
        encode e p t (j + k * l) = encode e p t j := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, hrep _ (by omega), ih]
    refine IsEventuallyPeriodic.of_witness (n₀ := N) hl ?_
    intro j hj
    ext a
    have hle := hj.trans (Nat.le_mul_of_pos_left j hd)
    rw [← read_bit e p t (j + l) a, ← read_bit e p t j a, Nat.mul_add,
      Nat.add_right_comm, repeat_mul _ (by omega)]

/-- **Recognition and decoding of synchronized trace blocks.** For finite alphabets enumerated
by `e` and `b`, with distinguished target atom `p`, the language of `test` is precisely the
range of `encode`. Markers occur exactly at multiples of `2 * r + 3`, and reading the data
slots recovers every source trace. Encoding preserves and reflects ultimate periodicity.
This includes the source alphabet of size zero, whose blocks are `110`. -/
theorem range_and_decoding (e : P ≃ Fin r) (b : Fin m ≃ A) (p : A) :
    Set.range (fun t => (⟨encode e p t⟩ : ωSequence (Set A))) =
      language (fun (s : Set A) a => a ∈ s) (test r b p) ∧
    Function.Injective (encode e p) ∧
    ∀ t, decode e p (encode e p t) = t ∧
      (∀ k a, a ∈ t k ↔ p ∈ encode e p t (width r * k + (2 * (e a).val + 3))) ∧
      (∀ j, SatisfiesAt (fun (s : Set A) a => a ∈ s) (⟨encode e p t⟩ : ωSequence (Set A)) j
        (marker p) ↔ width r ∣ j) ∧
      (IsUltimatelyPeriodic t ↔ IsUltimatelyPeriodic (encode e p t)) := by
  have left : Function.LeftInverse (decode e p) (encode e p) := by
    intro t
    funext k
    exact Set.ext (read_bit e p t k)
  refine ⟨?_, left.injective, fun t => ⟨left t, fun k a => (read_bit e p t k a).symm,
    marked e p t, periodic_iff e p t⟩⟩
  ext w
  constructor
  · rintro ⟨t, rfl⟩
    exact test_encode e b p t
  · intro hw
    exact ⟨decode e p w.get, congrArg ωSequence.mk (reconstruct e b p w.get hw)⟩

/-- Keep the original trace prefix and append one universal quantifier just before the
matrix. Its fresh variable, index zero, checks the range and guards every translated until. -/
def translate (e : P ≃ Fin r) (b : Fin m ≃ A) (p : A) :
    {n : ℕ} → Prefix (SynchronousBody P) n → Prefix (SynchronousBody A) n
  | _, .matrix ψ => .forallPath (.matrix (both (index p (test r b p)) (matrix e p ψ)))
  | _, .existsPath φ => .existsPath (translate e b p φ)
  | _, .forallPath φ => .forallPath (translate e b p φ)

private theorem matrix_has_atom (ψ : SynchronousBody P n) : Nonempty P ∧ Nonempty (Fin n) := by
  induction ψ with
  | atom a i => exact ⟨⟨a⟩, ⟨i⟩⟩
  | next _ ih | neg _ ih | disj _ _ ih _ | «until» _ _ ih _ => exact ih

private theorem on_image (e : P ≃ Fin r) (b : Fin m ≃ A) (p : A) (T : Set (Trace P))
    (φ : Prefix (SynchronousBody P) n) (ρ : HMuWanted.Assignment P n) (hρ : ∀ i, ρ i ∈ T) :
    hyperLTLSatisfies (encode e p '' T) (translate e b p φ) (encode e p ∘ ρ) ↔
      hyperLTLSatisfies T φ ρ := by
  have cons_in {n} (σ : HMuWanted.Assignment P n) (hs : ∀ i, σ i ∈ T) (t : Trace P) (ht : t ∈ T) :
      ∀ i, (Fin.cons t σ : HMuWanted.Assignment P (n + 1)) i ∈ T := by
    intro i
    cases i using Fin.cases with
    | zero => simpa using ht
    | succ j => simpa using hs j
  induction φ with
  | matrix ψ =>
    simp only [translate, hyperLTLSatisfies]
    have at_zero (z : Trace P) :
        AtTime (both (index p (test r b p)) (matrix e p ψ))
          (Fin.cons (encode e p z) (encode e p ∘ ρ)) 0 ↔ AtTime ψ ρ 0 := by
      rw [both_iff, index_iff, and_iff_right (test_encode e b p z)]
      simpa only [Nat.mul_zero] using matrix_iff e p (read_bit e p) (marked e p) ψ ρ z 0
    obtain ⟨i⟩ := (matrix_has_atom ψ).2
    constructor
    · exact fun h => (at_zero (ρ i)).mp (h _ ⟨_, hρ i, rfl⟩)
    · rintro h _ ⟨z, _, rfl⟩
      exact (at_zero z).mpr h
  | existsPath φ ih =>
    rw [translate, hyperLTLSatisfies, hyperLTLSatisfies, Set.exists_mem_image]
    refine exists_congr fun t => and_congr_right fun ht => ?_
    rw [← Fin.comp_cons]
    exact ih _ (cons_in ρ hρ t ht)
  | forallPath φ ih =>
    rw [translate, hyperLTLSatisfies, hyperLTLSatisfies]
    constructor
    · intro h t ht
      exact (ih _ (cons_in ρ hρ t ht)).mp (by rw [Fin.comp_cons]; exact h _ ⟨t, ht, rfl⟩)
    · rintro h _ ⟨t, ht, rfl⟩
      rw [← Fin.comp_cons]
      exact (ih _ (cons_in ρ hρ t ht)).mpr (h t ht)

private theorem valid_of_model (e : P ≃ Fin r) (b : Fin m ≃ A) (p : A) (S : Set (Trace A))
    (φ : Prefix (SynchronousBody P) n) (ρ : HMuWanted.Assignment A n)
    (hs : hyperLTLSatisfies S (translate e b p φ) ρ) (w : Trace A) (hw : w ∈ S) :
    Holds w 0 (test r b p) := by
  induction φ with
  | matrix ψ =>
    simp only [translate, hyperLTLSatisfies] at hs
    exact (index_iff p _ w ρ 0).mp ((both_iff _ _ _ 0).mp (hs w hw)).1
  | existsPath φ ih =>
    rw [translate, hyperLTLSatisfies] at hs
    obtain ⟨t, _, ht⟩ := hs
    exact ih _ ht
  | forallPath φ ih =>
    rw [translate, hyperLTLSatisfies] at hs
    exact ih _ (hs w hw)

/-- **Exact trace-set translation of HyperLTL to one active proposition.** For alphabets
enumerated by `e` and `b` and an active target proposition `p`, `translate` takes each closed
indexed sentence to a closed indexed sentence. The source grammar requires an atom and a
nonempty quantifier prefix. For every target set, including the empty set, satisfaction is
equivalent to being exactly the image of a source model. No other target proposition can
hold anywhere in a model. Indices refer to the most recently bound variable first, as in
`Cslib.HyperLTL.satisfies_ofIndexed`. -/
theorem exact_translation (e : P ≃ Fin r) (b : Fin m ≃ A) (p : A)
    (φ : Prefix (SynchronousBody P) 0) :
    Nonempty P ∧ (∃ ψ, φ = .existsPath ψ ∨ φ = .forallPath ψ) ∧
    ∀ S : Set (Trace A),
      (hyperLTLSatisfies S (translate e b p φ) Fin.elim0 ↔
        ∃ T, hyperLTLSatisfies T φ Fin.elim0 ∧ S = encode e p '' T) ∧
      (hyperLTLSatisfies S (translate e b p φ) Fin.elim0 →
        ∀ w ∈ S, ∀ j, w j ⊆ {p}) := by
  have atom {n} (ψ : Prefix (SynchronousBody P) n) : Nonempty P := by
    induction ψ with
    | matrix c => exact (matrix_has_atom c).1
    | existsPath _ ih | forallPath _ ih => exact ih
  refine ⟨atom φ, ?_, fun S => ?_⟩
  · cases φ with
    | matrix c => exact (matrix_has_atom c).2.elim Fin.elim0
    | existsPath ψ => exact ⟨ψ, .inl rfl⟩
    | forallPath ψ => exact ⟨ψ, .inr rfl⟩
  · have image_iff (T : Set (Trace P)) :
        hyperLTLSatisfies (encode e p '' T) (translate e b p φ) Fin.elim0 ↔
          hyperLTLSatisfies T φ Fin.elim0 := by
      have h := on_image e b p T φ Fin.elim0 (fun i => Fin.elim0 i)
      rwa [show encode e p ∘ Fin.elim0 = (Fin.elim0 : HMuWanted.Assignment A 0) from
        Subsingleton.elim _ _] at h
    constructor
    · constructor
      · intro hs
        have sub : S ⊆ Set.range (encode e p) := by
          intro w hw
          exact ⟨decode e p w, reconstruct e b p w (valid_of_model e b p S φ _ hs w hw)⟩
        have h := Set.image_preimage_eq_of_subset sub
        exact ⟨_, (image_iff _).mp (h.symm ▸ hs), h.symm⟩
      · rintro ⟨T, ht, rfl⟩
        exact (image_iff T).mpr ht
    · intro hs w hw j q hq
      exact by_contra fun h => ((test_iff r b p w).mp
        (valid_of_model e b p S φ _ hs w hw)).2.2 q h j hq

end Cslib.HyperLTL.BlockMarkers
