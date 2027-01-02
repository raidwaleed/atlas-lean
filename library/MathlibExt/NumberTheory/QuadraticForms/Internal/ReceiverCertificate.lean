/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.TernaryArithmetic
public import MathlibExt.NumberTheory.QuadraticForms.Internal.ReceiverSearch
public import MathlibExt.NumberTheory.QuadraticForms.Internal.ReduceReceiver
import Mathlib.Tactic.FinCases

/-!
# Certificates for classifying receiving ternaries

Each candidate has either an integral basis change into the specified list or a single
radical residue, nonzero modulo a small prime, whose required image is absent. In the
second case there is no need to count all marks of a given order and norm.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Receiver

local notation "Gram3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "Vec3" => Fin 3 → ℤ

/- Expanded arithmetic in a classification certificate. -/
def pull (M U : Gram3) (i j : Fin 3) : ℤ :=
  let y := fun k => U k j
  U 0 i * row M y 0 + U 1 i * row M y 1 + U 2 i * row M y 2

/- The expanded pullback is the indicated entry of the congruence matrix. -/
theorem pull_eq (M U : Gram3) (i j : Fin 3) : pull M U i j = (Uᵀ * M * U) i j := by
  rw [Matrix.mul_assoc]
  simp only [pull, row, Matrix.mul_apply, transpose_apply, Fin.sum_univ_three]

/- A vector lying in the radical modulo `r`, with some coordinate not divisible by `p`. -/
def radical (B : Gram3) (r p : ℤ) (x : Vec3) : Bool :=
  every (fun i => decide (r ∣ row B x i)) && !(every fun i => decide (p ∣ x i))

private theorem radical_iff (B : Gram3) (r p : ℤ) (x : Vec3) :
    radical B r p x = true ↔ (∀ i, r ∣ (B *ᵥ x) i) ∧ ¬ ∀ i, p ∣ x i := by
  have hn (a : Bool) : (!a) = true ↔ ¬a = true := by cases a <;> decide
  simp only [radical, Bool.and_eq_true, hn, every_iff, decide_eq_true_eq, row_eq]

/- The full cube of representatives modulo a positive modulus. -/
def cube (r : ℕ) (f : Vec3 → Bool) : Bool :=
  (List.range r).all fun i => (List.range r).all fun j => (List.range r).all fun k =>
    f ![(i : ℤ),(j : ℤ),(k : ℤ)]

theorem cube_sound {r : ℕ} {f : Vec3 → Bool} (h : cube r f = true)
    (x : Vec3) (hx : ∀ i, 0 ≤ x i ∧ x i < r) : f x = true := by
  have hmem (i : Fin 3) : (x i).toNat ∈ List.range r := by
    rw [List.mem_range]
    specialize hx i
    omega
  have h0 := List.all_eq_true.mp h _ (hmem 0)
  have h1 := List.all_eq_true.mp h0 _ (hmem 1)
  have h2 := List.all_eq_true.mp h1 _ (hmem 2)
  have he : ![((x 0).toNat : ℤ),((x 1).toNat : ℤ),((x 2).toNat : ℤ)] = x := by
    ext i
    fin_cases i
    · exact Int.toNat_of_nonneg (hx 0).1
    · exact Int.toNat_of_nonneg (hx 1).1
    · exact Int.toNat_of_nonneg (hx 2).1
  rw [he] at h2
  exact h2

/- A witness against a rational isometry onto a lattice of the same determinant whose denominator
is prime to that determinant. -/
structure Obstruction where
  /- Modulus dividing the determinant. -/
  r : ℕ
  /- Divisor of the modulus. Some coordinate of the vector must not be a multiple of it. -/
  p : ℤ
  /- A radical vector for the source. -/
  x : Vec3

/- The small radical test for a proposed receiving matrix. -/
def Obstruction.rejects (o : Obstruction) (T B : Gram3) : Bool :=
  decide (0 < (o.r : ℤ) ∧ (o.r : ℤ) ∣ det T ∧ o.p ∣ (o.r : ℤ)) &&
    radical T o.r o.p o.x && cube o.r fun y =>
      !(radical B o.r o.p y &&
        decide (2 * (o.r : ℤ) ^ 2 ∣ val B y - val T o.x))

/- A verified obstruction is inconsistent with transport of all radical residues. -/
private theorem Obstruction.rejects_sound {o : Obstruction} {T B : Gram3}
    (h : o.rejects T B = true) (him : RadicalImage T B) : False := by
  simp only [rejects, Bool.and_eq_true, decide_eq_true_eq, det_eq] at h
  obtain ⟨⟨⟨hr, hd, hp⟩, hx⟩, hcube⟩ := h
  obtain ⟨hrx, hpx⟩ := (radical_iff _ _ _ _).mp hx
  obtain ⟨y, hy, hry, hpy, hq⟩ := him o.r o.p o.x hr hd hp hrx hpx
  have hy' := (radical_iff B o.r o.p y).mpr ⟨hry, hpy⟩
  have hbad := cube_sound hcube y hy
  simp [hy', val_eq, hq] at hbad

/- An isometry into a specified position of the list or an exclusion by residues. -/
inductive Witness where
  /- Columns of an integral basis for the indicated matrix in the list. -/
  | change (index : ℕ) (U : Gram3)
  /- A residue present in the source but absent from the candidate. -/
  | reject (o : Obstruction)

/- Verify a certificate for one candidate. -/
def verify (T B : Gram3) (family : List Gram3) : Witness → Bool
  | .change j U =>
    match family[j]? with
    | none => false
    | some C => decide (det U ^ 2 = 1) &&
      every fun i => every fun k => decide (pull B U i k = C i k)
  | .reject o => o.rejects T B

private theorem verify_sound {T B : Gram3} {family : List Gram3} (c : Witness)
    (h : verify T B family c = true) (him : RadicalImage T B) :
    ∃ U : Gram3, U.det ^ 2 = 1 ∧ Uᵀ * B * U ∈ family := by
  cases c with
  | reject o => exact (Obstruction.rejects_sound h him).elim
  | change j U =>
    simp only [verify] at h
    split at h
    · contradiction
    next C hC =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, every_iff, det_eq, pull_eq] at h
      have he : Uᵀ * B * U = C := by ext i k; exact h.2 i k
      exact ⟨U, h.1, he.symm ▸ List.mem_of_getElem? hC⟩

/- Check one witness per candidate. Unequal list lengths always fail the check. -/
def verifyList (T : Gram3) (family : List Gram3) : List TernaryData → List Witness → Bool
  | [], [] => true
  | t :: ts, c :: cs => verify T t.matrix family c && verifyList T family ts cs
  | _, _ => false

private theorem verifyList_sound {T : Gram3} {family : List Gram3}
    {ts : List TernaryData} {cs : List Witness} (h : verifyList T family ts cs = true)
    {t : TernaryData} (ht : t ∈ ts) (him : RadicalImage T t.matrix) :
    ∃ U : Gram3, U.det ^ 2 = 1 ∧ Uᵀ * t.matrix * U ∈ family := by
  induction ts generalizing cs with
  | nil => simp at ht
  | cons a ts ih =>
    cases cs with
    | nil => simp [verifyList] at h
    | cons c cs =>
      simp only [verifyList, Bool.and_eq_true] at h
      rcases List.mem_cons.mp ht with ha | ht
      · subst a; exact verify_sound c h.1 him
      · exact ih h.2 ht

/- An exhaustive test for the chosen family of ternary matrices. -/
def classified (T : Gram3) (family : List Gram3) (cs : List Witness) : Bool :=
  decide (det T ≤ 80 ∧ 2 ∣ det T) && verifyList T family (TernaryData.candidates (det T)) cs

/- Transfer an actual representation from a bounded triple into the verified family. -/
theorem classified_sound {A : Extension} {m : ℕ} {w l : ℤ} {B : Gram3}
    (hb : A.carries m w l B) (hr : BoundedTriple B) (family : List Gram3) (cs : List Witness)
    (h : classified A.T family cs = true) : ∃ C ∈ family, A.carries m w l C := by
  simp only [classified, Bool.and_eq_true, decide_eq_true_eq, det_eq] at h
  have hp := hb.1
  have he := hb.2.1
  have hd := hb.2.2.1
  obtain ⟨_, hlift, _, _⟩ := hb.2.2.2
  have him := hlift.radicalImage hp he hd h.1.2
  obtain ⟨t, ht, heq⟩ := TernaryData.enumerate hp.isHermitian.isSymm he hr
    (hd.trans_le h.1.1)
  rw [hd] at ht
  obtain ⟨U, hu, hmem⟩ := verifyList_sound h.2 ht (heq.symm ▸ him)
  rw [heq] at hmem
  exact ⟨_, hmem, hb.pull U hu⟩

end NumberTheory.QuadraticForms.Internal.Receiver
