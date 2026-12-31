/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.LineTowerForms
/-!
# The matrix of a ported form

A matrix whose rows form a basis of a lagrangian in a hyperbolic module over a Euclidean space of
even dimension can be completed to an invertible matrix: there are an index set `D`, a matrix `π`
and a skew matrix `Λ` such that a block matrix is invertible.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

open MathlibExt.LinearAlgebra.BoundedMatrix

-- Reachable isometries under bi-Lipschitz bijections.
private theorem IsosReach.of_equiv {X Y : Type} [PseudoMetricSpace X] [PseudoMetricSpace Y] {ε : ℤ}
    (h : IsosReach X ε) (e : X ≃ Y) {K : ℝ}
    (hK : 0 ≤ K) (he : ∀ x x', dist (e x) (e x') ≤ K * dist x x')
    (he' : ∀ y y', dist (e.symm y) (e.symm y') ≤ K * dist y y') : IsosReach Y ε := by
  intro M N _ _ A B U
  have hlf' : ∀ {ι : Type} {p : ι → Y}, LocallyFiniteFamily p → LocallyFiniteFamily fun i =>
      e.symm (p i) := fun {ι p} hp x r =>
    (hp (e x) (K * r)).subset fun i hi => by
      have h3 := he (e.symm (p i)) x
      rw [e.apply_symm_apply] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left hi hK)
  have hlf : ∀ {ι : Type} {p : ι → X}, LocallyFiniteFamily p → LocallyFiniteFamily fun i =>
      e (p i) :=
    fun {ι p} hp y r => (hp (e.symm y) (K * r)).subset fun i hi => by
      have h3 := he' (e (p i)) y
      rw [e.symm_apply_apply] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left hi hK)
  have hc : ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N] (A : Geo Y M) (B : Geo Y N),
      CoarseCompat (A := A) (B := B) (fun i => e.symm (A.pos i)) fun i => e.symm (B.pos i) :=
        fun A B d =>
    ⟨K * d, fun i k hik => (he' _ _).trans (mul_le_mul_of_nonneg_left hik hK)⟩
  obtain ⟨P, _, D, T, π, h1, Φ, h2⟩ := h M N _ _ (U.transport (hlf' A.lf) (hlf' B.lf) (hc A A)
    (hc A B))
  let D' : Geo Y P := D.withPos _ (hlf D.lf)
  have hback :
    ∀ {M N : Type} [AddCommGroup M] [AddCommGroup N] {A : Geo X M} {B : Geo X N} {pA : A.ι → Y}
      {pB : B.ι → Y}, (∀ i, e.symm (pA i) = A.pos i) →
      (∀ i, e.symm (pB i) = B.pos i) → CoarseCompat (A := A) (B := B) pA pB :=
        fun {M N _ _ A B pA pB} hA hB d => ⟨K * d, fun i k hik => by
    have h3 := he (A.pos i) (B.pos k)
    rw [← hA, ← hB, e.apply_symm_apply, e.apply_symm_apply, hA, hB] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left hik hK)⟩
  let A₁ := A.withPos _ (hlf' A.lf)
  let B₁ := B.withPos _ (hlf' B.lf)
  have e1 : ∀ i : D.ι, e.symm (D'.pos i) = D.pos i := fun i => e.symm_apply_apply _
  refine ⟨P, _, D', T.transport (B := D) (hlf D.lf) (hlf D.lf) (hback e1 e1),
    π.transport (A := D) (B := B₁) (pB := B.pos) (hlf D.lf) B.lf (hback e1 fun i => rfl), h1,
      Φ.transport (A := D.prod A₁) (B := D.prod B₁) (pA := Sum.elim D'.pos A.pos)
        (pB := Sum.elim D'.pos B.pos) (D'.lf.sumElim A.lf) (D'.lf.sumElim B.lf)
        (hback (fun i => ?_) fun i => ?_), h2⟩
  · rcases i with i | i
    · exact e1 i
    · rfl
  · rcases i with i | i
    · exact e1 i
    · rfl

-- Isometries over a Euclidean space of even dimension are reachable.
private theorem isosReach_euc (m : ℕ) {ε : ℤ} (hε : ε * ε = 1) : IsosReach (Amb (2 * m)) ε := by
  let _ := (LineTower (2 * m)).2
  obtain ⟨e, K, hK, h1, h2⟩ := exists_lineTower_equiv (2 * m)
  exact IsosReach.of_equiv ((tower_forms m).1 ε hε) e hK h1 h2

section Rectangular

variable {X : Type} [PseudoMetricSpace X] {M N : Type} [AddCommGroup M] [AddCommGroup N]
  {A : Geo X M} {B : Geo X N}

private theorem BHom.repr_ofMat {U : Matrix B.ι A.ι ℤ} (hU : IsBoundedMatrix B.pos A.pos U)
    (k : A.ι) (i : B.ι) :
    B.basis.repr (BHom.ofMat A B hU (A.basis k)) i = U i k := repr_matLin_basis hU k i

private theorem BHom.repr_star_ofMat {U : Matrix B.ι A.ι ℤ} (hU : IsBoundedMatrix B.pos A.pos U)
    (k : A.ι) (i : B.ι) :
    A.basis.repr ((BHom.ofMat A B hU).star (B.basis i)) k = U i k :=
    repr_matLin_basis (isBoundedMatrix_transpose hU) i k

private theorem BHom.repr_star (f : BHom A B) (i : B.ι) (k : A.ι) : A.basis.repr
    (f.star (B.basis i)) k = B.basis.repr (f (A.basis k)) i := by
  rw [← Geo.dot_basis_left, ← Geo.dot_basis_left, ← f.dot_left, B.dot_comm]

-- The scalar product in coordinates.
private theorem Geo.dot_eq_finsum (B : Geo X N) (x y : N) : B.dot x y = ∑ᶠ j, B.basis.repr x j *
    B.basis.repr y j := by
  classical
  conv_lhs => rw [← B.basis.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [map_sum, LinearMap.sum_apply]
  rw [finsum_eq_sum_of_support_subset _ (s := (B.basis.repr x).support) fun k hk => ?_]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, Geo.dot_basis_left]
  · rw [Function.mem_support] at hk
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    exact fun h => hk (by rw [h, zero_mul])

/-- The exchange of the two lagrangians. -/
private noncomputable def HIso.exchange (A : Geo X M) : HIso (-(-1)) A A where
  f := BHom.blocks 0 (BHom.id A) (BHom.id A) 0
  g := BHom.blocks 0 (BHom.id A) (BHom.id A) 0
  f_g x := by ext <;> simp
  g_f x := by ext <;> simp
  isom := ⟨-hyp A, fun x => by
    ext <;> simp [pull]⟩

private theorem HIso.exchange_g (A : Geo X M) (x : M × M) : (HIso.exchange A).g x = (x.2, x.1) := by
  change BHom.blocks 0 (BHom.id A) (BHom.id A) 0 x = _
  simp

-- The isometry of a lagrangian that is given by matrices.
private theorem exists_hiso_of_matrices {a b c₁ c₂ : Matrix A.ι B.ι ℤ}
    (ha : IsBoundedMatrix A.pos B.pos a) (hb : IsBoundedMatrix A.pos B.pos b)
    (hc₁ : IsBoundedMatrix A.pos B.pos c₁) (hc₂ : IsBoundedMatrix A.pos B.pos c₂)
    (hiso : ∀ β β', ∑ᶠ j, a β j * b β' j + ∑ᶠ j, a β' j * b β j = 0)
    (hinv : ∀ β, ∑ᶠ j, c₁ β j * a β j + ∑ᶠ j, c₂ β j * b β j = 1)
    (hinv' : ∀ β β', β ≠ β' → ∑ᶠ j, c₁ β' j * a β j + ∑ᶠ j, c₂ β' j * b β j = 0)
    (hlag : ∀ h₁ h₂ : B.ι →₀ ℤ, (∀ β, ∑ᶠ j, a β j * h₂ j + ∑ᶠ j, b β j * h₁ j = 0) → ∀ j,
      h₁ j = ∑ᶠ β, a β j * (∑ᶠ k, c₁ β k * h₁ k + ∑ᶠ k, c₂ β k * h₂ k) ∧ h₂ j = ∑ᶠ β,
      b β j * (∑ᶠ k, c₁ β k * h₁ k + ∑ᶠ k, c₂ β k * h₂ k)) :
    ∃ U : HIso (-(-1)) A B, ∀ x β, A.basis.repr (U.g x).2 β = ∑ᶠ j, a β j * B.basis.repr x.2 j +
    ∑ᶠ j, b β j * B.basis.repr x.1 j := by
  classical
  let α := BHom.ofMat A B (isBoundedMatrix_transpose ha)
  let βm := BHom.ofMat A B (isBoundedMatrix_transpose hb)
  let γ₁ := BHom.ofMat B A hc₁
  let γ₂ := BHom.ofMat B A hc₂
  have hα : ∀ β j, B.basis.repr (α (A.basis β)) j = a β j := fun β j => BHom.repr_ofMat _ β j
  have hβm : ∀ β j, B.basis.repr (βm (A.basis β)) j = b β j := fun β j => BHom.repr_ofMat _ β j
  have hγ₁ : ∀ j β, A.basis.repr (γ₁ (B.basis j)) β = c₁ β j := fun j β => BHom.repr_ofMat _ j β
  have hγ₂ : ∀ j β, A.basis.repr (γ₂ (B.basis j)) β = c₂ β j := fun j β => BHom.repr_ofMat _ j β
  let ι : BHom A (B.prod B) := (BHom.inl B B).comp α + (BHom.inr B B).comp βm
  let ι' : BHom (B.prod B) A := γ₁.comp (BHom.fst B B) + γ₂.comp (BHom.snd B B)
  have hι1 : ∀ x, ι x = (α x, βm x) := fun x => by
    change (α x, (0 : N)) + ((0 : N), βm x) = _
    rw [Prod.mk_add_mk, add_zero, zero_add]
  have hι2 : ∀ x, ι' x = γ₁ x.1 + γ₂ x.2 := fun x => rfl
  have hγ : ∀ x β, A.basis.repr (ι' x) β = ∑ᶠ k, c₁ β k * B.basis.repr x.1 k + ∑ᶠ k,
      c₂ β k * B.basis.repr x.2 k := fun x β => by
    rw [hι2, map_add, Finsupp.add_apply, γ₁.repr_apply, γ₂.repr_apply]
    simp only [hγ₁, hγ₂]
  -- the scalar products with the lagrangian
  have hdot : ∀ β (x y : N), (B.prod B).dot (ι (A.basis β)) (x, y) = ∑ᶠ j,
      a β j * B.basis.repr x j + ∑ᶠ j, b β j * B.basis.repr y j := fun β x y => by
    rw [Geo.dot_prod, hι1, Geo.dot_eq_finsum, Geo.dot_eq_finsum]
    simp only [hα, hβm]
  have hstar : ∀ β (x y : N), A.basis.repr (ι.star (x, y)) β = ∑ᶠ j, a β j * B.basis.repr x j +
      ∑ᶠ j, b β j * B.basis.repr y j := fun β x y => by
    rw [← hdot, ι.dot_left, Geo.dot_basis_left]
  have hlam : ∀ x : N × N, lam (-(-1)) (hyp B) x = (x.2, x.1) := fun x => by ext <;> simp
  have hlamA : ∀ x : M × M, lam (-(-1)) (hyp A) x = (x.2, x.1) := fun x => by ext <;> simp
  have hinv1 : ∀ x, ι' (ι x) = x := fun x => by
    have h1 : ι'.toFun ∘ₗ ι.toFun = LinearMap.id := A.basis.ext fun β =>
        A.basis.ext_elem fun β' => by
      change A.basis.repr (ι' (ι (A.basis β))) β' = A.basis.repr (A.basis β) β'
      rw [hγ, hι1, Basis.repr_self, Finsupp.single_apply]
      simp only [hα, hβm]
      split_ifs with h1
      · subst h1
        exact hinv β
      · exact hinv' β β' h1
    exact DFunLike.congr_fun h1 x
  -- the lagrangian is isotropic
  have hΘ : ∀ β' β, A.basis.repr (pull ι (hyp B) (A.basis β)) β' = ∑ᶠ j, a β' j * b β j :=
      fun β' β => by
    rw [pull_apply, hyp_apply, hstar, hι1]
    simp only [hβm]
    rw [finsum_congr (g := fun _ => (0 : ℤ)) (f := fun j => b β' j * B.basis.repr (0 : N) j)
      (fun j => by rw [map_zero, Finsupp.zero_apply, mul_zero]), finsum_zero, add_zero]
  obtain ⟨U, hU⟩ := exists_hiso_of_lagrangian (ε := -1) (by norm_num) ι ι' hinv1 (by
    let _ := linearOrderOfSTO (WellOrderingRel : A.ι → A.ι → Prop)
    let χ : Matrix A.ι A.ι ℤ := fun β' β => if β' < β then A.basis.repr (pull ι (hyp B) (A.basis β))
      β' else 0
    have hχ : IsBoundedMatrix A.pos A.pos χ := by
      obtain ⟨d, hd⟩ := (pull ι (hyp B)).isBoundedMatrix_rect
      exact ⟨d, fun i k h => hd i k fun h1 => h (by simp only [χ, h1, ite_self])⟩
    refine ⟨BHom.ofMat A A hχ, fun x => ?_⟩
    have h1 : (pull ι (hyp B)).toFun =
        (BHom.ofMat A A hχ).toFun - (BHom.ofMat A A hχ).star.toFun := A.basis.ext fun β =>
          A.basis.ext_elem fun β' => by
      rw [LinearMap.sub_apply, map_sub, Finsupp.sub_apply]
      change A.basis.repr (pull ι (hyp B) (A.basis β)) β' = A.basis.repr
        (BHom.ofMat A A hχ (A.basis β)) β' -
        A.basis.repr ((BHom.ofMat A A hχ).star (A.basis β)) β'
      rw [BHom.repr_ofMat, BHom.repr_star_ofMat]
      simp only [χ, hΘ]
      have h2 := hiso β' β
      rcases lt_trichotomy β' β with h3 | h3 | h3
      · rw [ite_eq_left h3, ite_eq_right h3.not_gt, sub_zero]
      · subst h3
        rw [ite_eq_right (lt_irrefl _)]
        omega
      · rw [ite_eq_right h3.not_gt, ite_eq_left h3]
        omega
    have h2 := DFunLike.congr_fun h1 x
    change _ = 0 + _ - (-(-1) : ℤ) • _
    rw [neg_neg, one_smul, zero_add]
    exact h2) (fun x hx => by
    rw [hlam] at hx
    have h1 := hlag (B.basis.repr x.1) (B.basis.repr x.2) fun β => by
      rw [← hstar, hx, map_zero, Finsupp.zero_apply]
    rw [hι1]
    refine Prod.ext (B.basis.ext_elem fun j => ?_) (B.basis.ext_elem fun j => ?_)
    · rw [(h1 j).1]
      simp only
      rw [α.repr_apply]
      simp only [hα, hγ]
    · rw [(h1 j).2]
      simp only
      rw [βm.repr_apply]
      simp only [hβm, hγ])
  refine ⟨U, fun x β => ?_⟩
  have h1 : U.f.star (lam (-(-1)) (hyp B) x) = lam (-(-1)) (hyp A) (U.g x) := by
    have h2 := QEq.lam_eq (by norm_num) U.isom
    rw [lam_pull] at h2
    have h3 := congrArg (fun F : BHom (A.prod A) (A.prod A) => F (U.g x)) h2
    simp only [pull_apply] at h3
    rw [U.f_g] at h3
    exact h3
  rw [hlam, hlamA] at h1
  have h2 : (A.prod A).dot (A.basis β, 0) ((U.g x).2, (U.g x).1) = A.basis.repr (U.g x).2 β := by
    rw [Geo.dot_prod, Geo.dot_basis_left, map_zero, LinearMap.zero_apply, add_zero]
  rw [← h2, ← h1, ← U.f.dot_left, hU, hdot]

end Rectangular

-- The completed matrix of a lagrangian. Let the rows of `(a, b)` be a basis of a lagrangian in
-- the symmetric hyperbolic module over `J`, with the left inverse `(c₁, c₂)`. Then for some
-- bounded `π` and some bounded skew matrix `Λ` the block matrix with the rows `(a, b π)` and
-- `(-πᵀ, Λ)` has a bounded inverse.
theorem exists_completed_matrix {n : ℕ} {J K : Type} {pJ : J → Amb (2 * n)} {pK : K → Amb (2 * n)}
    (hJ : LocallyFiniteFamily pJ) (hK : LocallyFiniteFamily pK)
    {a b c₁ c₂ : Matrix K J ℤ} (ha : IsBoundedMatrix pK pJ a) (hb : IsBoundedMatrix pK pJ b)
    (hc₁ : IsBoundedMatrix pK pJ c₁) (hc₂ : IsBoundedMatrix pK pJ c₂)
    (hiso : ∀ β β', ∑ᶠ j, a β j * b β' j + ∑ᶠ j, a β' j * b β j = 0)
    (hinv : ∀ β, ∑ᶠ j, c₁ β j * a β j + ∑ᶠ j, c₂ β j * b β j = 1)
    (hinv' : ∀ β β', β ≠ β' → ∑ᶠ j, c₁ β' j * a β j + ∑ᶠ j, c₂ β' j * b β j = 0)
    (hlag : ∀ h₁ h₂ : J →₀ ℤ, (∀ β, ∑ᶠ j, a β j * h₂ j + ∑ᶠ j, b β j * h₁ j = 0) → ∀ j,
      h₁ j = ∑ᶠ β, a β j * (∑ᶠ k, c₁ β k * h₁ k + ∑ᶠ k, c₂ β k * h₂ k) ∧ h₂ j = ∑ᶠ β,
      b β j * (∑ᶠ k, c₁ β k * h₁ k + ∑ᶠ k, c₂ β k * h₂ k)) :
    ∃ (D : Type) (pD : D → Amb (2 * n)) (π : Matrix J D ℤ) (Λ : Matrix D D ℤ),
    LocallyFiniteFamily pD ∧ IsBoundedMatrix pJ pD π ∧ IsBoundedMatrix pD pD Λ ∧
      (∀ d d', Λ d d' = -Λ d' d) ∧ IsBoundedMatrix (Sum.elim pK pD) (Sum.elim pJ pD)
      (Matrix.fromBlocks a (fun β d => ∑ᶠ k, b β k * π k d) (fun d' j => -π j d') Λ) ∧
        ∃ Q : Matrix (J ⊕ D) (K ⊕ D) ℤ, IsBoundedMatrix (Sum.elim pJ pD) (Sum.elim pK pD) Q ∧
          (∀ x z, ∑ᶠ y, Matrix.fromBlocks a (fun β d => ∑ᶠ k, b β k * π k d) (fun d' j => -π j d') Λ
            x y * Q y z = open Classical in if x = z then 1 else 0) ∧
            ∀ y y', ∑ᶠ x, Q y x * Matrix.fromBlocks a (fun β d => ∑ᶠ k, b β k * π k d)
            (fun d' j => -π j d') Λ x y' = open Classical in if y = y' then 1 else 0 := by
  classical
  let A : Geo (Amb (2 * n)) (K →₀ ℤ) := ⟨K, Finsupp.basisSingleOne, pK, hK⟩
  let B : Geo (Amb (2 * n)) (J →₀ ℤ) := ⟨J, Finsupp.basisSingleOne, pJ, hJ⟩
  obtain ⟨U, hU⟩ := exists_hiso_of_matrices (A := A) (B := B) ha hb hc₁ hc₂ hiso hinv hinv' hlag
  obtain ⟨P, _, D, T, π, h1, Φ, h2⟩ := isosReach_euc n (ε := -1) (by norm_num) _ _ A B
    (U.comp (HIso.exchange A))
  have hg : ∀ x, (U.comp (HIso.exchange A)).g x = ((U.g x).2, (U.g x).1) := fun x =>
    HIso.exchange_g A (U.g x)
  simp only [hg] at h1 h2
  let Mb : BHom (D.prod B) (D.prod A) := BHom.blocks (lam (-1) T) (-π.star)
    ((BHom.snd A A).comp (U.g.comp ((BHom.inl B B).comp π)))
    ((BHom.snd A A).comp (U.g.comp (BHom.inr B B)))
  have hMb : ∀ y, Mb y = (lam (-1) T y.1 - π.star y.2, (U.g (π y.1, y.2)).2) := fun y => by
    have h3 : (π y.1, y.2) = ((π y.1, 0) : (J →₀ ℤ) × (J →₀ ℤ)) + (0, y.2) := by
      rw [Prod.mk_add_mk, add_zero, zero_add]
    rw [h3, BHom.map_add]
    refine (BHom.blocks_apply _ _ _ _ _).trans ?_
    rw [sub_eq_add_neg]
    rfl
  have hMΦ : ∀ y, Mb (Φ y) = y := fun y => by rw [hMb, (h2 y.1 y.2).1, (h2 y.1 y.2).2]
  have hinj : ∀ y, Mb y = 0 → y = 0 := fun y hy => by
    rw [hMb, Prod.mk_eq_zero] at hy
    have h3 := h1 y.1 y.2 (sub_eq_zero.1 hy.1)
    have h4 : U.g (π y.1, y.2) = 0 := Prod.ext h3 hy.2
    have h5 : ((π y.1, y.2) : (J →₀ ℤ) × (J →₀ ℤ)) =
      0 := by rw [← U.f_g (π y.1, y.2), h4, BHom.map_zero]
    obtain ⟨h6, h7⟩ := Prod.mk_eq_zero.1 h5
    have h8 : y.1 = 0 := D.ext_dot fun w => by
      rw [map_zero, LinearMap.zero_apply]
      obtain ⟨h9, -⟩ := h2 w 0
      have h10 : (lam (-1) T).star y.1 = 0 := by
        rw [star_lam (by norm_num), BHom.zsmul_apply, sub_eq_zero.1 hy.1, h7, BHom.map_zero,
          smul_zero]
      rw [← h9, map_sub, (lam (-1) T).dot_right, h10, map_zero, LinearMap.zero_apply,
        π.star.dot_right, BHom.star_star, h6, map_zero, LinearMap.zero_apply, sub_zero]
    exact Prod.ext h8 h7
  have hΦM : ∀ y, Φ (Mb y) = y := fun y => by
    have h3 := hinj (Φ (Mb y) - y) (by rw [BHom.map_sub, hMΦ, sub_self])
    exact sub_eq_zero.1 h3
  -- the matrices
  let πm : Matrix J D.ι ℤ := fun j d => B.basis.repr (π (D.basis d)) j
  let Λ : Matrix D.ι D.ι ℤ := fun d' d => D.basis.repr (lam (-1) T (D.basis d)) d'
  let Mm := Matrix.fromBlocks a (fun β d => ∑ᶠ k, b β k * πm k d) (fun d' j => -πm j d') Λ
  have hMm : ∀ x y, Mm x y = (D.prod A).basis.repr (Mb ((D.prod B).basis y.swap)) x.swap :=
      fun x y => by
    have e1 : ∀ (z : P) (h : K →₀ ℤ) (d : D.ι), (D.prod A).basis.repr (z, h) (Sum.inl d) =
      D.basis.repr z d := fun z h d => Basis.prod_repr_inl _ _ _ _
    have e2 : ∀ (z : P) (h : K →₀ ℤ) (β : K), (D.prod A).basis.repr (z, h) (Sum.inr β) =
      A.basis.repr h β := fun z h d => Basis.prod_repr_inr _ _ _ _
    have e3 : ∀ β j, A.basis.repr (U.g (0, B.basis j)).2 β = a β j := fun β j => by
      rw [hU, finsum_congr (g := fun _ => (0 : ℤ)) (f := fun j => b β j * B.basis.repr (0 : J →₀ ℤ)
        j) (fun j => by rw [map_zero, Finsupp.zero_apply, mul_zero]),
        finsum_zero, add_zero, finsum_eq_single _ j fun j' hj' => by
          rw [Basis.repr_self, Finsupp.single_eq_of_ne hj', mul_zero]]
      rw [Basis.repr_self, Finsupp.single_eq_same, mul_one]
    have e4 : ∀ β d, A.basis.repr (U.g (π (D.basis d), 0)).2 β = ∑ᶠ k, b β k * πm k d :=
        fun β d => by
      rw [hU, finsum_congr (g := fun _ => (0 : ℤ)) (f := fun j => a β j * B.basis.repr (0 : J →₀ ℤ)
        j) (fun j => by rw [map_zero, Finsupp.zero_apply, mul_zero]), finsum_zero, zero_add]
    rcases x with β | d' <;> rcases y with j | d
    · change a β j = (D.prod A).basis.repr (Mb ((D.prod B).basis (Sum.inr j))) (Sum.inr β)
      rw [Geo.prod_basis_inr, hMb, e2, BHom.map_zero, e3]
    · change ∑ᶠ k, b β k * πm k d = (D.prod A).basis.repr (Mb ((D.prod B).basis (Sum.inl d)))
        (Sum.inr β)
      rw [Geo.prod_basis_inl, hMb, e2, e4]
    · change -πm j d' = (D.prod A).basis.repr (Mb ((D.prod B).basis (Sum.inr j))) (Sum.inl d')
      rw [Geo.prod_basis_inr, hMb, e1, BHom.map_zero, zero_sub, map_neg, Finsupp.neg_apply,
        π.repr_star]
    · change Λ d' d = (D.prod A).basis.repr (Mb ((D.prod B).basis (Sum.inl d))) (Sum.inl d')
      rw [Geo.prod_basis_inl, hMb, e1, BHom.map_zero, sub_zero]
  let Q : Matrix (J ⊕ D.ι) (K ⊕ D.ι) ℤ := fun y x => (D.prod B).basis.repr
    (Φ ((D.prod A).basis x.swap)) y.swap
  have hpos1 : ∀ x : K ⊕ D.ι, Sum.elim pK D.pos x = (D.prod A).pos x.swap := by
    rintro (x | x) <;> rfl
  have hpos2 : ∀ x : J ⊕ D.ι, Sum.elim pJ D.pos x = (D.prod B).pos x.swap := by
    rintro (x | x) <;> rfl
  refine ⟨D.ι, D.pos, πm, Λ, D.lf, π.isBoundedMatrix_rect, (lam (-1) T).isBoundedMatrix_rect,
    fun d d' => ?_, ?_, Q, ?_, fun x z => ?_, fun y y' => ?_⟩
  · have h3 := (lam (-1) T).repr_star d d'
    rw [star_lam (by norm_num), BHom.zsmul_apply, neg_one_smul, map_neg, Finsupp.neg_apply] at h3
    exact h3.symm
  · obtain ⟨d, hd⟩ := Mb.isBoundedMatrix_rect
    refine ⟨d, fun x y h => ?_⟩
    rw [hpos1, hpos2]
    refine hd _ _ fun h3 => h ?_
    exact (hMm x y).trans h3
  · obtain ⟨d, hd⟩ := Φ.isBoundedMatrix_rect
    refine ⟨d, fun x y h => ?_⟩
    rw [hpos1, hpos2]
    exact hd _ _ h
  · have h3 := Mb.repr_apply (Φ ((D.prod A).basis z.swap)) x.swap
    rw [hMΦ, ← finsum_comp_equiv (Equiv.sumComm J D.ι)] at h3
    rw [show (∑ᶠ y, Mm x y * Q y z) = _ from finsum_congr fun y => by rw [hMm]]
    refine h3.symm.trans ?_
    rw [Basis.repr_self, Finsupp.single_apply]
    exact if_congr ⟨fun h => (Sum.swap_leftInverse.injective h).symm, fun h => by rw [h]⟩ rfl rfl
  · have h3 := Φ.repr_apply (Mb ((D.prod B).basis y'.swap)) y.swap
    rw [hΦM, ← finsum_comp_equiv (Equiv.sumComm K D.ι)] at h3
    rw [show (∑ᶠ x, Q y x * Mm x y') = _ from finsum_congr fun x => by rw [hMm]]
    refine h3.symm.trans ?_
    rw [Basis.repr_self, Finsupp.single_apply]
    exact if_congr ⟨fun h => (Sum.swap_leftInverse.injective h).symm, fun h => by rw [h]⟩ rfl rfl

end MathlibExt.Topology.Annulus.Internal
