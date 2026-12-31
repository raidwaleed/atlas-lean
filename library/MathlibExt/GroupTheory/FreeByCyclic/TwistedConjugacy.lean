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
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group
import MathlibExt.GroupTheory.FreeGroup.ConjugacyClassOrbit
import MathlibExt.GroupTheory.FreeGroup.FreeByFinite

/-!
# Conjugacy in free-by-cyclic groups and twisted conjugacy

Let `F` be a free group of finite rank with an automorphism `φ`, and suppose that two elements of
`F ⋊_φ ℤ` are conjugate in every finite quotient. They have the same exponent `k`, their image in
`ℤ`. If `k = 0`, both lie in `F`, and the orbits of conjugacy classes under `φ` decide whether they
are conjugate. If `k ≠ 0`, they are conjugate as soon as certain twisted conjugacy classes
`{w * x * (φ ^ k) w⁻¹}` of `F` are closed in the profinite topology.
-/

open MathlibExt.GroupTheory.KourovkaNotebookShared Multiplicative SemidirectProduct

namespace MathlibExt.GroupTheory.FreeByCyclic

section Exponent

variable {F : Type*} [Group F] {θ : Multiplicative ℤ →* MulAut F}

/- Two elements that are conjugate in every finite quotient have the same exponent. -/
private theorem right_eq_of_forall_finiteIndex {x y : F ⋊[θ] Multiplicative ℤ}
    (h : ∀ M : Subgroup (F ⋊[θ] Multiplicative ℤ), M.Normal → M.FiniteIndex →
      ∃ g, g * x * g⁻¹ * y⁻¹ ∈ M) : x.right = y.right := by
  by_contra hne
  set d : ℤ := toAdd x.right - toAdd y.right with hd
  have hd0 : d ≠ 0 := fun h0 => hne (toAdd.injective (by omega))
  set m : ℕ := d.natAbs + 1 with hm
  have : NeZero m := ⟨by omega⟩
  let f : F ⋊[θ] Multiplicative ℤ →* Multiplicative (ZMod m) :=
    (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod m))).comp rightHom
  obtain ⟨g, hg⟩ := h f.ker inferInstance inferInstance
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (f g) (f x),
    mul_assoc (f x), mul_inv_cancel, mul_one, mul_inv_eq_one] at hg
  have hcast : ((toAdd y.right : ℤ) : ZMod m) = ((toAdd x.right : ℤ) : ZMod m) := by
    simpa [f] using (congrArg toAdd hg).symm
  have hdvd : (m : ℤ) ∣ d := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast
  have := Int.natAbs_le_of_dvd_ne_zero hdvd hd0
  simp only [Int.natAbs_natCast] at this
  omega

/- The `F`-coordinate of a conjugate in `F ⋊ ℤ`. -/
private theorem conj_left_eq (g x : F ⋊[θ] Multiplicative ℤ) :
    (g * x * g⁻¹).left = g.left * θ g.right x.left * (θ x.right g.left)⁻¹ := by
  have hcomm : θ g.right * θ x.right = θ x.right * θ g.right := by
    rw [← map_mul, ← map_mul, mul_comm]
  simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left, map_inv, map_mul, mul_assoc]
  congr 2
  rw [show (θ g.right) ((θ x.right) ((θ g.right)⁻¹ g.left)) =
    (θ g.right * θ x.right * (θ g.right)⁻¹) g.left from rfl, hcomm, mul_inv_cancel_right]

end Exponent

section Congruence

variable {F : Type*} [Group F] (θ : Multiplicative ℤ →* MulAut F) (K : Subgroup F)
  (hK : ∀ j : Multiplicative ℤ, ∀ w ∈ K, θ j w ∈ K)

include hK in
/- `F ⋊ ℤ` acts on the cosets of a `θ`-invariant subgroup `K` by `w K ↦ g.left θ(g.right)(w) K`. -/
@[reducible] private def cosetAction : MulAction (F ⋊[θ] Multiplicative ℤ) (F ⧸ K) where
  smul g := Quotient.map' (fun w => g.left * θ g.right w) fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    have := hK g.right _ hab
    simpa [mul_assoc] using this
  one_smul q := by
    induction q using QuotientGroup.induction_on with
    | H w => exact congrArg (fun w : F => (w : F ⧸ K)) (by simp)
  mul_smul g h q := by
    induction q using QuotientGroup.induction_on with
    | H w =>
      exact congrArg (fun w : F => (w : F ⧸ K)) (by
        simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul, mul_assoc])

include hK in
/- If two elements of `F ⋊ ℤ` are conjugate in every finite quotient, then for every `θ`-invariant
subgroup `K` of finite index some conjugate of the first has the `F`-coordinate of the second
modulo `K`. -/
private theorem exists_conj_left_mod [K.FiniteIndex] {x y : F ⋊[θ] Multiplicative ℤ}
    (h : ∀ M : Subgroup (F ⋊[θ] Multiplicative ℤ), M.Normal → M.FiniteIndex →
      ∃ g, g * x * g⁻¹ * y⁻¹ ∈ M) :
    ∃ g : F ⋊[θ] Multiplicative ℤ, ((g * x * g⁻¹).left)⁻¹ * y.left ∈ K := by
  let := cosetAction θ K hK
  obtain ⟨g, hg⟩ := h (MulAction.toPermHom _ (F ⧸ K)).ker inferInstance inferInstance
  rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hg
  refine ⟨g, ?_⟩
  have := congrArg (fun σ : Equiv.Perm (F ⧸ K) => σ ((1 : F) : F ⧸ K)) hg
  simp only [MulAction.toPermHom_apply] at this
  change (((g * x * g⁻¹).left * θ (g * x * g⁻¹).right 1 : F) : F ⧸ K) =
    ((y.left * θ y.right 1 : F) : F ⧸ K) at this
  rw [map_one, map_one, mul_one, mul_one, QuotientGroup.eq] at this
  exact this

end Congruence

section Approximation

variable {ι : Type*} [Finite ι] {θ : Multiplicative ℤ →* MulAut (FreeGroup ι)}
  {x y : FreeGroup ι ⋊[θ] Multiplicative ℤ}

/- The same for every normal subgroup of finite index of a free group of finite rank, invariant or
not. -/
private theorem exists_conj_left_any (N : Subgroup (FreeGroup ι)) [N.Normal] [N.FiniteIndex]
    (h : ∀ M : Subgroup (FreeGroup ι ⋊[θ] Multiplicative ℤ), M.Normal → M.FiniteIndex →
      ∃ g, g * x * g⁻¹ * y⁻¹ ∈ M) :
    ∃ g : FreeGroup ι ⋊[θ] Multiplicative ℤ, (g * x * g⁻¹).left * y.left⁻¹ ∈ N := by
  obtain ⟨K, _, _, hle, hi⟩ := MathlibExt.GroupTheory.FreeByFinite.Internal.exists_core N
  obtain ⟨g, hg⟩ := exists_conj_left_mod θ K (fun j => hi (θ j)) h
  refine ⟨g, ?_⟩
  have hN := hle hg
  rw [← N.inv_mem_iff, mul_inv_rev, inv_inv] at hN
  simpa using ‹N.Normal›.conj_mem _ hN y.left

omit [Finite ι] in
/- The conjugating element can be chosen with one of finitely many exponents. -/
private theorem exists_reduced_right (hk : toAdd x.right ≠ 0)
    (g : FreeGroup ι ⋊[θ] Multiplicative ℤ) :
    ∃ (r : Fin (toAdd x.right).natAbs) (B : FreeGroup ι),
      (g * x * g⁻¹).left = B * θ (ofAdd (r : ℤ)) x.left * (θ x.right B)⁻¹ := by
  let k := toAdd x.right
  let j := toAdd g.right
  let z := -(j / k)
  let g' := g * x ^ z
  have hpos := Int.emod_nonneg j hk
  have hlt := Int.emod_lt_abs j hk
  change 0 ≤ j % k at hpos
  change j % k < |k| at hlt
  have hj : toAdd g'.right = j % k := by
    have he : (x ^ z).right = x.right ^ z := map_zpow rightHom x z
    rw [show g' = g * x ^ z from rfl, mul_right, he, toAdd_mul, toAdd_zpow, zsmul_eq_mul]
    change j + -(j / k) * k = _
    rw [neg_mul, mul_comm (j / k), Int.emod_def, sub_eq_add_neg]
  have hconj : g * x * g⁻¹ = g' * x * g'⁻¹ := by
    dsimp only [g']
    rw [mul_assoc g (x ^ z) x, ((Commute.refl x).zpow_left z).eq]
    group
  rw [← Int.natCast_natAbs] at hlt
  refine ⟨⟨(j % k).toNat, show (j % k).toNat < k.natAbs by omega⟩, g'.left, ?_⟩
  rw [hconj, conj_left_eq, show g'.right = ofAdd (↑(j % k).toNat : ℤ) from
    toAdd.injective (by simpa [Int.toNat_of_nonneg hpos] using hj)]

/- One exponent serves for all finite quotients of `F`. -/
private theorem exists_residue (hk : toAdd x.right ≠ 0)
    (h : ∀ M : Subgroup (FreeGroup ι ⋊[θ] Multiplicative ℤ), M.Normal → M.FiniteIndex →
      ∃ g, g * x * g⁻¹ * y⁻¹ ∈ M) :
    ∃ r : ℤ, ∀ N : Subgroup (FreeGroup ι), N.Normal → N.FiniteIndex → ∃ B : FreeGroup ι,
      B * θ (ofAdd r) x.left * (θ x.right B)⁻¹ * y.left⁻¹ ∈ N := by
  by_contra! hn
  choose N hnN hfN hN using fun r : Fin (toAdd x.right).natAbs => hn r
  have : (⨅ r, N r).Normal := Subgroup.normal_iInf_normal hnN
  have : (⨅ r, N r).FiniteIndex := Subgroup.finiteIndex_iInf hfN
  obtain ⟨g, hg⟩ := exists_conj_left_any (⨅ r, N r) h
  obtain ⟨r, B, hr⟩ := exists_reduced_right hk g
  exact hN r B (hr ▸ Subgroup.mem_iInf.mp hg r)

end Approximation

end MathlibExt.GroupTheory.FreeByCyclic

open MathlibExt.GroupTheory.FreeByCyclic in
/-- **A criterion for the conjugacy separability of free-by-cyclic groups with a fibre of finite
rank.** Let $F$ be the free group on a finite set and $\varphi$ an automorphism of $F$. Suppose that
the following holds for every integer $k \neq 0$ and all $x, y \in F$: if for every normal subgroup
$N$ of finite index in $F$ there is $w \in F$ with $w x \varphi^k(w)^{-1} y^{-1} \in N$, then there
is $w \in F$ with $w x \varphi^k(w)^{-1} = y$. Let $G = F \rtimes_\varphi \mathbb{Z}$ be the
semidirect product in which the generator $1$ of $\mathbb{Z}$ acts on $F$ as $\varphi$. If the
images of two elements of $G$ are conjugate in $G/N$ for every normal subgroup $N$ of finite index
in $G$, then the two elements are conjugate in $G$. -/
public theorem FreeGroup.isConjugacySeparable_semidirectProduct_of_twisted {ι : Type*} [Finite ι]
    (φ : MulAut (FreeGroup ι))
    (hφ : ∀ k : ℤ, k ≠ 0 → ∀ x y : FreeGroup ι,
      (∀ N : Subgroup (FreeGroup ι), N.Normal → N.FiniteIndex →
        ∃ w, w * x * ((φ ^ k) w)⁻¹ * y⁻¹ ∈ N) → ∃ w, w * x * ((φ ^ k) w)⁻¹ = y) :
    IsConjugacySeparable
      (FreeGroup ι ⋊[zpowersHom (MulAut (FreeGroup ι)) φ] Multiplicative ℤ) := by
  intro x y h
  have hxy := right_eq_of_forall_finiteIndex h
  suffices ∃ (j : ℤ) (B : FreeGroup ι),
      B * (φ ^ j) x.left * ((φ ^ toAdd x.right) B)⁻¹ = y.left by
    obtain ⟨j, B, hB⟩ := this
    refine isConj_iff.mpr ⟨⟨B, ofAdd j⟩, SemidirectProduct.ext ?_ ?_⟩
    · rw [conj_left_eq]
      exact hB
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right, hxy]
      exact mul_inv_cancel_comm _ _
  by_cases hk : toAdd x.right = 0
  · obtain ⟨j, hj⟩ := FreeGroup.exists_isConj_zpow_apply φ (u := x.left) (v := y.left)
      fun N hn hf => by
        obtain ⟨g, hg⟩ := exists_conj_left_any N h
        rw [conj_left_eq, zpowersHom_apply, zpowersHom_apply, hk, zpow_zero,
          MulAut.one_apply] at hg
        exact ⟨toAdd g.right, g.left, hg⟩
    obtain ⟨B, hB⟩ := isConj_iff.mp hj
    exact ⟨j, B, by rw [hk, zpow_zero, MulAut.one_apply, hB]⟩
  · obtain ⟨r, hr⟩ := exists_residue hk h
    exact ⟨r, hφ _ hk _ _ hr⟩
