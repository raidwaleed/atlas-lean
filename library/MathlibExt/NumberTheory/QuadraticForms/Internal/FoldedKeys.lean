/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.MarkGrid
public import MathlibExt.NumberTheory.QuadraticForms.Internal.PeriodicMask
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Linear residues distinguishing extensions of equal determinant

A linear functional annihilating the columns of the ternary matrix modulo its
modulus takes the same value on any two pairings giving the same shift. Fold its
residue about zero to allow a sign change. Only a small grid of shifts needs to be
checked for separation by the resulting tag and the quadratic norm.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Folded

local notation "Vec" => Fin 3 → ℤ
local notation "Gram" => Matrix (Fin 3) (Fin 3) ℤ

structure Axis where
  h : Vec
  e : ℤ
  weight : ℕ

def tag (xs : List Axis) (M : ℕ) (b : Vec) : ℕ :=
  (xs.map (fun x =>
    let z := (x.h ⬝ᵥ b) % x.e
    x.weight * (min z (x.e - z)).toNat)).sum % M

def pairOf (T : Gram) (z : Vec) : Vec := fun i => (T *ᵥ z) i / T.det

def Separates (G : MarkGrid) (T : Gram) (xs : List Axis) (M : ℕ) : Prop :=
  ∀ a ∈ G.box, ∀ b ∈ G.box,
    let x := G.gen *ᵥ a
    let y := G.gen *ᵥ b
    (∀ i, T.det ∣ (T *ᵥ x) i) → (∀ i, T.det ∣ (T *ᵥ y) i) →
    (2 * T.det ^ 2 ∣ x ⬝ᵥ T *ᵥ x - y ⬝ᵥ T *ᵥ y) →
    tag xs M (pairOf T x) = tag xs M (pairOf T y) →
    ∃ e : ℤ, e ^ 2 = 1 ∧ MarkGrid.equiv T.det (e • y) x

def code (xs : List Axis) (M : ℕ) (A : Extension) : ℕ :=
  A.discriminant.toNat * M + tag xs M A.b

variable {G : MarkGrid} {T : Gram} {xs : List Axis} {M : ℕ}

private theorem tag_eq (hs : T.IsSymm) (hx : ∀ x ∈ xs, ∀ i, x.e ∣ (T *ᵥ x.h) i)
    (M : ℕ) (b z : Vec) : tag xs M (b + T *ᵥ z) = tag xs M b := by
  unfold tag
  congr 2
  apply List.map_congr_left
  intro x h
  have he : x.e ∣ x.h ⬝ᵥ T *ᵥ z := by
    rw [hs.dotProduct_mulVec_comm]
    exact Finset.dvd_sum fun i _ => (hx x h i).mul_left _
  obtain ⟨k,hk⟩ := he
  simp only [dotProduct_add, hk, Int.add_mul_emod_self_left]

private theorem reduce_tag (ht : T.PosDef) (hx : ∀ x ∈ xs, ∀ i, x.e ∣ (T *ᵥ x.h) i)
    {b x : Vec} (he : MarkGrid.equiv T.det x (T.adjugate *ᵥ b)) (M : ℕ) :
    (∀ i, T.det ∣ (T *ᵥ x) i) ∧ tag xs M (pairOf T x) = tag xs M b := by
  choose z hz using he
  have heq : x = T.adjugate *ᵥ b + T.det • z := by
    ext i
    change x i = (T.adjugate *ᵥ b) i + T.det * z i
    exact (sub_eq_iff_eq_add'.mp (hz i))
  have hp : T *ᵥ x = T.det • (b + T *ᵥ z) := by
    rw [heq, mulVec_add, mulVec_smul, mulVec_adjugate_mulVec, smul_add]
  have hq : pairOf T x = b + T *ᵥ z := by
    ext i
    rw [pairOf, hp, Pi.smul_apply, smul_eq_mul, Int.mul_ediv_cancel_left _ ht.det_pos.ne']
  rw [hq, hp]
  exact ⟨fun i => dvd_mul_right _ _, tag_eq ht.isHermitian.isSymm hx M b z⟩

theorem separate (ht : T.PosDef) (he : ∀ i, 2 ∣ T i i) (hg : G.spans T = true)
    (hx : ∀ x ∈ xs, ∀ i, x.e ∣ (T *ᵥ x.h) i) (hs : Separates G T xs M)
    {b c : Vec} (hn : (2 * T.det) ∣ b ⬝ᵥ T.adjugate *ᵥ b - c ⬝ᵥ T.adjugate *ᵥ c)
    (hh : tag xs M b = tag xs M c) :
    ∃ e : ℤ, e ^ 2 = 1 ∧ MarkGrid.equiv T.det (e • (T.adjugate *ᵥ c)) (T.adjugate *ᵥ b) := by
  obtain ⟨ha,hb⟩ := MarkGrid.reduce_sound hg b
  obtain ⟨hd,hc⟩ := MarkGrid.reduce_sound hg c
  obtain ⟨hb',htb⟩ := reduce_tag ht hx hb M
  obtain ⟨hc',htc⟩ := reduce_tag ht hx hc M
  have rad := mulVec_adjugate_mulVec T
  have hr (v : Vec) (i) : T.det ∣ (T *ᵥ (T.adjugate *ᵥ v)) i := by
    rw [rad]; exact dvd_mul_right _ _
  have hnorm : 2 * T.det ^ 2 ∣ (T.adjugate *ᵥ b) ⬝ᵥ T *ᵥ (T.adjugate *ᵥ b) -
      (T.adjugate *ᵥ c) ⬝ᵥ T *ᵥ (T.adjugate *ᵥ c) := by
    obtain ⟨k,hk⟩ := hn
    rw [rad, rad, dotProduct_smul, dotProduct_smul, dotProduct_comm _ b, dotProduct_comm _ c,
      smul_eq_mul, smul_eq_mul]
    exact ⟨k, by linear_combination T.det * hk⟩
  have hq := dvd_sub (dvd_add (hb.norm ht.isHermitian.isSymm he (hr b)) hnorm)
    (hc.norm ht.isHermitian.isSymm he (hr c))
  rw [sub_add_sub_cancel, sub_sub_sub_cancel_right] at hq
  obtain ⟨e,he',hv⟩ := hs _ ha _ hd hb' hc' hq (htb.trans (hh.trans htc.symm))
  refine ⟨e,he', fun i => ?_⟩
  have hi := dvd_sub (dvd_add (hv i) (hb i)) ((hc i).mul_left e)
  simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
  convert hi using 1
  ring

theorem tag_sound {K : Keys} {A : Extension} (hT : A.T = K.stage.T) (ht : A.T.PosDef)
    (he : ∀ i, 2 ∣ A.T i i) (hd : 0 < A.discriminant) (hm : 0 < M)
    (hg : G.spans A.T = true) (hx : ∀ x ∈ xs, ∀ i, x.e ∣ (A.T *ᵥ x.h) i)
    (hs : Separates G A.T xs M)
    (hit : ∃ i < K.count, code xs M (K.row i) = code xs M A) :
    ∃ i < K.count, A.sameKey (K.row i) := by
  obtain ⟨i,hi,hcode⟩ := hit
  have hdiv (C : Extension) : code xs M C / M = C.discriminant.toNat := by
    rw [code, Nat.mul_comm _ M, Nat.mul_add_div hm, show tag xs M C.b / M = 0 from
      Nat.div_eq_of_lt (Nat.mod_lt _ hm), add_zero]
  have heq := congrArg (· / M) hcode
  rw [hdiv,hdiv] at heq
  have hd' : (K.row i).discriminant = A.discriminant := by omega
  have ht' : (K.row i).T = A.T := hT.symm
  have hh : tag xs M A.b = tag xs M (K.row i).b := by
    rw [code, code, hd'] at hcode
    exact (Nat.add_left_cancel hcode).symm
  have hn : 2 * A.T.det ∣ A.b ⬝ᵥ A.T.adjugate *ᵥ A.b -
      (K.row i).b ⬝ᵥ A.T.adjugate *ᵥ (K.row i).b := by
    unfold Extension.discriminant at hd'
    rw [ht'] at hd'
    exact ⟨A.t - (K.row i).t, by linear_combination hd'⟩
  refine ⟨i,hi,ht',hd',?_⟩
  simpa only [Extension.shift, ht', one_mul, MarkGrid.equiv, Pi.smul_apply, smul_eq_mul]
    using separate ht he hg hx hs hn hh

end NumberTheory.QuadraticForms.Internal.Folded
