/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import MathlibExt.GroupTheory.KourovkaNotebookShared
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import MathlibExt.GroupTheory.BraidGroupFourAutFreeGroupTwo
import MathlibExt.GroupTheory.FreeByCyclic.TriangularMonodromy
import MathlibExt.GroupTheory.FreeGroup.Automorphism.Triangular
import MathlibExt.GroupTheory.FreeGroup.Automorphism.TwistedClassesRankTwo

/-!
# Free-by-cyclic groups with a fibre of rank two

The semidirect product of the free group `F₂` of rank two by `ℤ` is conjugacy separable for every
automorphism `φ` of `F₂`. If no positive power of `φ` fixes a nonzero vector of the abelianization
`ℤ²`, this is the theorem on such automorphisms. Otherwise the square of a power of `φ` acts on `ℤ²`
by a transvection, possibly the identity. In a suitable basis of `F₂` and up to an inner
automorphism, this square fixes the first generator and multiplies the second one by a power of the
first, so it is triangular, and the theorem on triangular monodromy applies.
-/

open FreeGroup (of)
open Multiplicative
open scoped Matrix
open MathlibExt.GroupTheory.BraidGroupFourAutFreeGroupTwoKourovka17Problem14Wanted
  (coord action iaInner)
open MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal (Filtered exists_filtered_conj)
open MathlibExt.GroupTheory.FreeGroupAutomorphism.Internal.Punctures
  (abelianization_deck alongA alongA_a alongA_b Deck point pos ray_exists)

namespace MathlibExt.GroupTheory.FreeByCyclic.Internal

private abbrev F := FreeGroup (Fin 2)

/- The image of an element in `ℤ²`. -/
private def vec (w : F) : Fin 2 → ℤ := fun i => (coord i w).toAdd

private theorem vec_mul (v w : F) : vec (v * w) = vec v + vec w := by
  ext i; simp [vec]

private theorem vec_inv (w : F) : vec w⁻¹ = -vec w := by
  ext i; simp [vec]

private theorem vec_of (j : Fin 2) : vec (of j) = Pi.single j 1 := by
  ext i; simp [vec, coord, Pi.single_apply]

private theorem vec_apply (φ : MulAut F) (w : F) : vec (φ w) = action φ *ᵥ vec w := by
  induction w using FreeGroup.induction_on with
  | one => ext i; simp [vec, Matrix.mulVec, dotProduct]
  | of j => rw [vec_of, Matrix.mulVec_single_one]; rfl
  | inv_of j h => rw [map_inv, vec_inv, vec_inv, h, Matrix.mulVec_neg]
  | mul v w hv hw => rw [map_mul, vec_mul, vec_mul, hv, hw, Matrix.mulVec_add]

private theorem vec_eq_zero {w : F} : vec w = 0 ↔ w ∈ commutator F := by
  obtain ⟨-, -, hk⟩ := abelianization_deck
  rw [← hk, MonoidHom.mem_ker, funext_iff, Fin.forall_fin_two]
  simp [vec, pos, Prod.ext_iff]

/- Every nonzero vector is a multiple of the image of the first generator under some
automorphism. -/
private theorem exists_primitive {z : Fin 2 → ℤ} (hz : z ≠ 0) :
    ∃ (γ : MulAut F) (n : ℤ), n ≠ 0 ∧ z = n • vec (γ (of 0)) := by
  obtain ⟨u, ⟨γ, n, -, rfl⟩, hu⟩ := ray_exists (point (z 0) (z 1))
  have h (i : Fin 2) : z i = n * vec (γ (of 0)) i := by
    have h0 := congrArg (fun p : Deck => p.1.toAdd) hu
    have h1 := congrArg (fun p : Deck => p.2.toAdd) hu
    fin_cases i
    · simpa [pos, vec, eq_comm] using h0
    · simpa [pos, vec, eq_comm] using h1
  refine ⟨γ, n, fun hn => hz (funext fun i => by simp [h i, hn]), funext fun i => by simp [h i]⟩

private theorem action_transvection (k : ℤ) : action (alongA k) = !![1, k; 0, 1] := by
  ext i j
  change (coord i (alongA k (of j))).toAdd = _
  fin_cases i <;> fin_cases j <;> simp [alongA_a, alongA_b, coord]

/- If `φ ^ m` fixes a nonzero vector, then in another basis and up to an inner automorphism its
square is a transvection, possibly the identity. -/
private theorem exists_transvection (φ : MulAut F) {m : ℕ} {w : F} (hw : w ∉ commutator F)
    (h : w⁻¹ * (φ ^ m) w ∈ commutator F) :
    ∃ (γ : MulAut F) (v : F) (k : ℤ),
      φ ^ (m * 2) = γ * (MulAut.conj v * alongA k) * γ⁻¹ := by
  rw [← vec_eq_zero] at hw h
  obtain ⟨γ, n, hn, hz⟩ := exists_primitive hw
  let χ := γ⁻¹ * φ ^ m * γ
  have h0 : vec (χ (of 0)) = vec (of 0) := by
    have h1 : vec ((φ ^ m) (γ (of 0))) = vec (γ (of 0)) := by
      rw [vec_mul, vec_inv, vec_apply, hz, Matrix.mulVec_smul, neg_add_eq_zero] at h
      rw [vec_apply]
      exact (smul_right_injective _ hn h).symm
    change vec (γ⁻¹ ((φ ^ m) (γ (of 0)))) = _
    rw [vec_apply, h1, ← vec_apply, MulAut.inv_apply_self]
  have h00 : action χ 0 0 = 1 := (congrFun h0 0).trans (by simp [vec, coord])
  have h10 : action χ 1 0 = 0 := (congrFun h0 1).trans (by simp [vec, coord])
  have h11 : action χ 1 1 * action χ 1 1 = 1 := by
    have hu : IsUnit (action χ).det := by
      rw [← Matrix.isUnit_iff_isUnit_det]
      exact (Group.isUnit χ).map action
    rw [Matrix.det_fin_two, h00, h10, one_mul, mul_zero, sub_zero] at hu
    exact Int.isUnit_mul_self hu
  let k := action χ 0 1 * (1 + action χ 1 1)
  have hk : action (χ * χ * (alongA k)⁻¹) = 1 := by
    have : action (χ * χ) = action (alongA k) := by
      rw [map_mul, action_transvection, Matrix.eta_fin_two (action χ), h00, h10,
        Matrix.mul_fin_two]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [k, h11]; ring
    rw [map_mul, this, ← map_mul, mul_inv_cancel, map_one]
  obtain ⟨v, hv⟩ := iaInner _ hk
  refine ⟨γ, v, k, ?_⟩
  rw [hv, inv_mul_cancel_right, pow_mul, pow_two]
  simp only [χ]
  group

private theorem filtered_transvection (k : ℤ) :
    Filtered of (fun i : Fin 2 => (i : ℕ)) (alongA k).toMonoidHom := by
  intro i
  fin_cases i
  · exact ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp [alongA_a]⟩
  · refine ⟨1, Subgroup.one_mem _, of 0 ^ k, Subgroup.zpow_mem _ ?_ k, by simp [alongA_b]⟩
    exact Subgroup.subset_closure ⟨0, Nat.zero_lt_one, rfl⟩

/- If `m > 0` and `φ ^ m` fixes a nonzero vector of `ℤ²`, then a positive power of `φ` embeds
equivariantly into a triangular automorphism of a free group of finite rank. -/
private theorem exists_triangular_of_fixed_vector (φ : MulAut F) {m : ℕ} (hm : 0 < m) {w : F}
    (hw : w ∉ commutator F) (h : w⁻¹ * (φ ^ m) w ∈ commutator F) :
    ∃ d, 0 < d ∧ ∃ (S : Type) (_ : Finite S) (r : S → ℕ) (α : MulAut (FreeGroup S)),
      (∀ s : S, let H := Subgroup.closure (FreeGroup.of '' {t | r t < r s})
        ∃ u ∈ H, ∃ v ∈ H, α (FreeGroup.of s) = u * FreeGroup.of s * v) ∧
      ∃ j : F →* FreeGroup S, Function.Injective j ∧ ∀ x, j ((φ ^ d) x) = α (j x) := by
  obtain ⟨γ, v, k, hφ⟩ := exists_transvection φ hw h
  obtain ⟨r, α, hα, i, hi, he⟩ := exists_filtered_conj (filtered_transvection k) v
  refine ⟨m * 2, mul_pos hm two_pos, Option (Fin 2), inferInstance, r, α, hα,
    i.comp (γ⁻¹).toMonoidHom, hi.comp (γ⁻¹).injective, fun x => ?_⟩
  change i (γ⁻¹ ((φ ^ (m * 2)) x)) = α (i (γ⁻¹ x))
  rw [hφ, ← he]
  simp [MulAut.mul_apply]

end MathlibExt.GroupTheory.FreeByCyclic.Internal

open MathlibExt.GroupTheory.KourovkaNotebookShared MathlibExt.GroupTheory.FreeByCyclic.Internal in
/-- **Free-by-cyclic groups with a fibre of rank two are conjugacy separable.** Let $\varphi$ be an
automorphism of the free group $F_2$ of rank two, and let $G = F_2 \rtimes_\varphi \mathbb{Z}$ be
the semidirect product in which the generator $1$ of $\mathbb{Z}$ acts on $F_2$ as $\varphi$. If the
images of two elements of $G$ are conjugate in $G/N$ for every normal subgroup $N$ of finite index
in $G$, then the two elements are conjugate in $G$.

See also E. Hamilton, H. Wilton and P. Zalesskii,
J. London Math. Soc. (2) 87 (2013) (not read; unverified).

See also F. Dahmani, S. Hughes, M. Kudlinska and N. Touikan,
arXiv:2509.22346v2 (2026) (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem FreeGroup.isConjugacySeparable_semidirectProduct_fin_two
    (φ : MulAut (FreeGroup (Fin 2))) : IsConjugacySeparable
      (FreeGroup (Fin 2) ⋊[zpowersHom (MulAut (FreeGroup (Fin 2))) φ] Multiplicative ℤ) := by
  by_cases h : ∀ m : ℕ, 0 < m → ∀ w, w⁻¹ * (φ ^ m) w ∈ commutator (FreeGroup (Fin 2)) →
      w ∈ commutator (FreeGroup (Fin 2))
  · exact FreeGroup.isConjugacySeparable_semidirectProduct_of_fin_two_hyperbolic φ h
  push Not at h
  obtain ⟨m, hm, w, hw, hn⟩ := h
  obtain ⟨d, hd, S, _, r, α, hα, j, hj, he⟩ := exists_triangular_of_fixed_vector φ hm hn hw
  exact FreeGroup.isConjugacySeparable_semidirectProduct_of_triangular φ hd r α hα j hj he
