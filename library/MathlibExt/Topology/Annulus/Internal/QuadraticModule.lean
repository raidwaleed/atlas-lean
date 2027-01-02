/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.GeometricModule
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
/-!
# Quadratic modules over a metric space

An `ε`-quadratic form on a geometric module is a bounded map `θ` up to the maps `χ - ε χ*`. Its
symmetrisation is `θ + ε θ*`. We show that a form with a lagrangian is hyperbolic.
-/

@[expose] public section

open Set Function Module

namespace MathlibExt.Topology.Annulus.Internal

variable {X : Type} [PseudoMetricSpace X] {M N L K : Type} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup L] [AddCommGroup K]
  {A : Geo X M} {B : Geo X N} {C : Geo X L} {k : Geo X K} {ε : ℤ}

-- The symmetrisation of a form.
@[nolint docBlame]
def lam (ε : ℤ) (θ : BHom A A) : BHom A A := θ + ε • θ.star

-- The value of the symmetrisation of a form.
@[simp] theorem lam_apply (θ : BHom A A) (x : M) : lam ε θ x = θ x + ε • θ.star x := rfl

-- The adjoint of the symmetrisation of a form.
theorem star_lam (hε : ε * ε = 1) (θ : BHom A A) : (lam ε θ).star = ε • lam ε θ := by
  ext x
  simp only [lam, BHom.star_add, BHom.star_zsmul, BHom.star_star, BHom.add_apply, BHom.zsmul_apply,
    smul_add, smul_smul, hε, one_smul]
  abel

-- The form `θ` is nonsingular.
@[nolint docBlame]
def IsNonsing (ε : ℤ) (θ : BHom A A) : Prop := ∃ ν : BHom A A, (∀ x, lam ε θ (ν x) = x) ∧ ∀ x,
    ν (lam ε θ x) = x

-- Two bounded maps define the same quadratic form.
@[nolint docBlame]
def QEq (ε : ℤ) (θ θ' : BHom A A) : Prop := ∃ χ : BHom A A, ∀ x, θ' x = θ x + χ x - ε • χ.star x

-- Equality of quadratic forms is reflexive.
theorem QEq.refl (θ : BHom A A) : QEq ε θ θ := ⟨0, fun x => by simp⟩

-- Equality of quadratic forms is symmetric.
theorem QEq.symm {θ θ' : BHom A A} (h : QEq ε θ θ') : QEq ε θ' θ := by
  obtain ⟨χ, h⟩ := h
  exact ⟨-χ, fun x => by
    rw [h]
    simp only [BHom.neg_apply, BHom.star_neg]
    module⟩

-- Equality of quadratic forms is transitive.
theorem QEq.trans {θ θ' θ'' : BHom A A} (h : QEq ε θ θ') (h' : QEq ε θ' θ'') : QEq ε θ θ'' := by
  obtain ⟨χ, h⟩ := h
  obtain ⟨χ', h'⟩ := h'
  exact ⟨χ + χ', fun x => by
    rw [h', h]
    simp only [BHom.add_apply, BHom.star_add]
    module⟩

-- The adjoints of two forms that define the same quadratic form.
private theorem QEq.star_apply {θ θ' : BHom A A} {χ : BHom A A}
    (h : ∀ x, θ' x = θ x + χ x - ε • χ.star x) (x : M) :
    θ'.star x = θ.star x + χ.star x - ε • χ x := by
  have h1 : θ' = θ + χ + (-ε) • χ.star := by
    ext x
    rw [h]
    simp only [BHom.add_apply, BHom.zsmul_apply]
    module
  rw [h1]
  simp only [BHom.star_add, BHom.star_zsmul, BHom.star_star, BHom.add_apply, BHom.zsmul_apply]
  module

-- Equal quadratic forms have the same symmetrisation.
theorem QEq.lam_eq (hε : ε * ε = 1) {θ θ' : BHom A A} (h : QEq ε θ θ') : lam ε θ' = lam ε θ := by
  obtain ⟨χ, h⟩ := h
  ext x
  rw [lam_apply, lam_apply, h, QEq.star_apply h]
  have h2 : ε • (ε • χ x) = χ x := by rw [smul_smul, hε, one_smul]
  rw [smul_sub, smul_add, h2]
  abel

-- The pull-back of a form.
@[nolint docBlame]
def pull (U : BHom A B) (θ : BHom B B) : BHom A A := U.star.comp (θ.comp U)

-- The value of the pull-back of a form.
@[simp] theorem pull_apply (U : BHom A B) (θ : BHom B B) (x : M) : pull U θ x = U.star (θ (U x)) :=
    rfl

-- The symmetrisation commutes with pull-backs.
theorem lam_pull (U : BHom A B) (θ : BHom B B) : lam ε (pull U θ) = pull U (lam ε θ) := by
  ext x
  simp [pull]

-- The pull-backs of equal quadratic forms are equal.
theorem QEq.pull (U : BHom A B) {θ θ' : BHom B B} (h : QEq ε θ θ') : QEq ε (pull U θ)
    (pull U θ') := by
  obtain ⟨χ, h⟩ := h
  exact ⟨Internal.pull U χ, fun x => by simp [Internal.pull, h]⟩

-- Two quadratic modules are isometric.
@[nolint docBlame]
def QIso (ε : ℤ) (θ : BHom A A) (θ' : BHom B B) : Prop :=
  ∃ (U : BHom A B) (V : BHom B A), (∀ x, U (V x) = x) ∧ (∀ x, V (U x) = x) ∧ QEq ε θ (pull U θ')

private theorem QIso.of_qeq {θ θ' : BHom A A} (h : QEq ε θ θ') : QIso ε θ θ' :=
  ⟨BHom.id A, BHom.id A, fun _ => rfl, fun _ => rfl, h⟩

-- Every quadratic form is isometric to itself.
theorem QIso.refl (θ : BHom A A) : QIso ε θ θ := .of_qeq (.refl θ)

-- Isometry of quadratic forms is transitive.
theorem QIso.trans {θ : BHom A A} {θ' : BHom B B} {θ'' : BHom C C} (h : QIso ε θ θ')
    (h' : QIso ε θ' θ'') :
    QIso ε θ θ'' := by
  obtain ⟨U, V, h1, h2, h3⟩ := h
  obtain ⟨U', V', h1', h2', h3'⟩ := h'
  exact ⟨U'.comp U, V.comp V', fun x => by simp [h1, h1'], fun x => by simp [h2, h2'],
    h3.trans (h3'.pull U)⟩

-- Isometry of quadratic forms is symmetric.
theorem QIso.symm {θ : BHom A A} {θ' : BHom B B} (h : QIso ε θ θ') : QIso ε θ' θ := by
  obtain ⟨U, V, h1, h2, h3⟩ := h
  refine ⟨V, U, h2, h1, ?_⟩
  have h4 := (h3.symm).pull V
  have h5 : pull V (pull U θ') = θ' := by
    ext x
    have h6 : ∀ y, V.star (U.star y) = y := fun y => B.ext_dot fun z => by
      rw [V.star.dot_left, BHom.star_star, U.star.dot_left, BHom.star_star, h1]
    simp [h1, h6]
  rwa [h5] at h4

-- A quadratic form that is isometric to a nonsingular one is nonsingular.
theorem QIso.isNonsing (hε : ε * ε = 1) {θ : BHom A A} {θ' : BHom B B} (h : QIso ε θ θ')
    (h' : IsNonsing ε θ') :
    IsNonsing ε θ := by
  obtain ⟨U, V, h1, h2, h3⟩ := h
  obtain ⟨ν, h4, h5⟩ := h'
  have h6 : ∀ y, V.star (U.star y) = y := fun y => B.ext_dot fun z => by
    rw [V.star.dot_left, BHom.star_star, U.star.dot_left, BHom.star_star, h1]
  have h7 : ∀ y, U.star (V.star y) = y := fun y => A.ext_dot fun z => by
    rw [U.star.dot_left, BHom.star_star, V.star.dot_left, BHom.star_star, h2]
  have h8 : ∀ x, lam ε θ x = U.star (lam ε θ' (U x)) := fun x => by
    rw [← h3.lam_eq hε, lam_pull]
    rfl
  exact ⟨V.comp (ν.comp V.star), fun x => by rw [h8, BHom.comp_apply, BHom.comp_apply, h1, h4, h7],
      fun x => by
    rw [h8, BHom.comp_apply, BHom.comp_apply, h6, h5, h2]⟩

-- The orthogonal sum of two forms.
@[nolint docBlame]
noncomputable def osum (θ : BHom A A) (θ' : BHom B B) : BHom (A.prod B) (A.prod B) :=
    BHom.blocks θ 0 0 θ'

-- The value of the orthogonal sum of two forms.
@[simp] theorem osum_apply (θ : BHom A A) (θ' : BHom B B) (x : M × N) : osum θ θ' x =
    (θ x.1, θ' x.2) := by simp [osum]

-- The adjoint of an orthogonal sum.
@[simp] theorem star_osum (θ : BHom A A) (θ' : BHom B B) : (osum θ θ').star =
    osum θ.star θ'.star := by simp [osum]

-- The symmetrisation of an orthogonal sum.
theorem lam_osum (θ : BHom A A) (θ' : BHom B B) : lam ε (osum θ θ') = osum (lam ε θ)
    (lam ε θ') := by
  ext x <;> simp

-- The hyperbolic form.
@[nolint docBlame]
noncomputable def hyp (A : Geo X M) : BHom (A.prod A) (A.prod A) := BHom.blocks 0 (BHom.id A) 0 0

-- The value of the hyperbolic form.
@[simp] theorem hyp_apply (x : M × M) : hyp A x = (x.2, 0) := by simp [hyp]

-- The value of the adjoint of the hyperbolic form.
@[simp] theorem star_hyp_apply (x : M × M) : (hyp A).star x = (0, x.1) := by simp [hyp]

-- Hyperbolic forms are nonsingular.
theorem isNonsing_hyp (hε : ε * ε = 1) (A : Geo X M) : IsNonsing ε (hyp A) :=
  ⟨BHom.blocks 0 (ε • BHom.id A) (BHom.id A) 0, fun x => by ext <;> simp [smul_smul, hε],
      fun x => by
    ext <;> simp [smul_smul, hε]⟩

-- The orthogonal sum of two nonsingular forms is nonsingular.
theorem IsNonsing.osum {θ : BHom A A} {θ' : BHom B B} (h : IsNonsing ε θ) (h' : IsNonsing ε θ') :
    IsNonsing ε (osum θ θ') := by
  obtain ⟨ν, h1, h2⟩ := h
  obtain ⟨ν', h1', h2'⟩ := h'
  exact ⟨Internal.osum ν ν', fun x => by rw [lam_osum]; ext <;> simp only [osum_apply, h1, h1'],
      fun x => by
    rw [lam_osum]
    ext <;> simp only [osum_apply, h2, h2']⟩

-- Orthogonal sums of isometric forms are isometric.
theorem QIso.osum {M' N' : Type} [AddCommGroup M'] [AddCommGroup N'] {A' : Geo X M'} {B' : Geo X N'}
    {θ₁ : BHom A A}
    {θ₁' : BHom A' A'} {θ₂ : BHom B B} {θ₂' : BHom B' B'} (h₁ : QIso ε θ₁ θ₁')
    (h₂ : QIso ε θ₂ θ₂') :
    QIso ε (osum θ₁ θ₂) (osum θ₁' θ₂') := by
  obtain ⟨U, V, h1, h2, χ, h3⟩ := h₁
  obtain ⟨U', V', h1', h2', χ', h3'⟩ := h₂
  refine ⟨BHom.blocks U 0 0 U', BHom.blocks V 0 0 V', fun x => by simp [h1, h1'], fun x => by
    simp [h2, h2'],
    Internal.osum χ χ', fun x => ?_⟩
  have h4 := h3 x.1
  have h5 := h3' x.2
  rw [pull_apply] at h4 h5
  ext <;> simp [h4, h5]

-- The orthogonal sum is commutative up to isometry.
theorem QIso.osum_comm (θ : BHom A A) (θ' : BHom B B) : QIso ε (Internal.osum θ θ')
    (Internal.osum θ' θ) :=
  ⟨BHom.blocks 0 (BHom.id B) (BHom.id A) 0, BHom.blocks 0 (BHom.id A) (BHom.id B) 0, fun x => by
    simp, fun x => by simp,
    0, fun x => by ext <;> simp⟩

-- The orthogonal sum is associative up to isometry.
theorem QIso.osum_assoc (θ : BHom A A) (θ' : BHom B B) (θ'' : BHom C C) :
    QIso ε (Internal.osum (Internal.osum θ θ') θ'') (Internal.osum θ (Internal.osum θ' θ'')) := by
  refine ⟨BHom.blocks (BHom.fst A B) 0 ((BHom.inl B C).comp (BHom.snd A B)) (BHom.inr B C),
    BHom.blocks (BHom.inl A B) ((BHom.inr A B).comp (BHom.fst B C)) 0 (BHom.snd B C),
    fun x => by simp, fun x => by simp,
      0, fun x => by ext <;> simp⟩

-- The sum of two hyperbolic forms.
theorem QIso.hyp_prod (A : Geo X M) (B : Geo X N) : QIso ε (Internal.osum (hyp A) (hyp B))
    (hyp (A.prod B)) := by
  refine ⟨BHom.blocks ((BHom.inl A B).comp (BHom.fst A A)) ((BHom.inr A B).comp (BHom.fst B B))
    ((BHom.inl A B).comp (BHom.snd A A)) ((BHom.inr A B).comp (BHom.snd B B)),
    BHom.blocks ((BHom.inl A A).comp (BHom.fst A B)) ((BHom.inr A A).comp (BHom.fst A B))
      ((BHom.inl B B).comp (BHom.snd A B)) ((BHom.inr B B).comp (BHom.snd A B)), fun x => by simp,
        fun x => by simp,
        0, fun x => by ext <;> simp⟩

-- Reduction by a sublagrangian.
theorem QIso.of_sublagrangian (hε : ε * ε = 1) {θ : BHom A A} {J : BHom k A} {S : BHom k A}
    {R : BHom C A} {T : BHom A k}
    {Q : BHom A C} (hJ : QEq ε 0 (pull J θ)) (hS : ∀ x, J.star (lam ε θ (S x)) = x)
    (hR : ∀ x, J.star (lam ε θ (R x)) = 0)
    (hT : ∀ x, J (T x) + S (J.star (lam ε θ x)) + R (Q x) = x) (hQJ : ∀ x, Q (J x) = 0)
    (hQS : ∀ x, Q (S x) = 0)
    (hQR : ∀ x, Q (R x) = x) :
    QIso ε (Internal.osum (hyp k) (pull R θ)) θ := by
  have hε' : ∀ {P : Type} [AddCommGroup P] (y : P), ε • ε • y = y :=
    fun y => by rw [smul_smul, hε, one_smul]
  obtain ⟨χ₀, h0⟩ := hJ
  replace h0 : ∀ x, J.star (θ (J x)) = χ₀ x - ε • χ₀.star x := fun x => by simpa using h0 x
  have h0' : ∀ x, J.star (θ.star (J x)) = χ₀.star x - ε • χ₀ x := fun x => by
    have h1 := QEq.star_apply (θ := (0 : BHom k k)) (θ' := pull J θ) (χ := χ₀)
      (fun x => by simpa using h0 x) x
    simpa [pull] using h1
  have hflip :
    ∀ {P P' : Type} [AddCommGroup P] [AddCommGroup P'] {D : Geo X P} {D' : Geo X P'} {f : BHom D A}
      {g : BHom D' A}
      {q : BHom D D'}, (∀ x, g.star (θ (f x)) + ε • g.star (θ.star (f x)) = q x) →
        ∀ x, f.star (θ.star (g x)) + ε • f.star (θ (g x)) = q.star x :=
          fun {P P' _ _ D D' f g q} h x =>
    D.ext_dot fun z => by
      have h1 := congrArg (D'.dot x) (h z)
      rw [_root_.map_add, _root_.map_zsmul] at h1
      rw [_root_.map_add, _root_.map_zsmul, LinearMap.add_apply, LinearMap.smul_apply]
      simp only [BHom.dot_left, BHom.star_star] at h1 ⊢
      simp only [BHom.dot_right, BHom.star_star] at h1 ⊢
      exact h1
  have hS1 : ∀ x, J.star (θ (S x)) + ε • J.star (θ.star (S x)) = x := fun x => by simpa using hS x
  have hR1 : ∀ x, J.star (θ (R x)) + ε • J.star (θ.star (R x)) = 0 := fun x => by simpa using hR x
  let m : BHom k k := -(pull S θ).star
  have hm' : ∀ x, m.star x = -S.star (θ (S x)) := fun x => rfl
  let S' : BHom k A := S + J.comp m
  have hS' : ∀ x, S' x = S x + J (m x) := fun x => rfl
  have hS'' : ∀ x, S'.star x = S.star x + m.star (J.star x) := fun x => rfl
  -- the relations between `J` and `S'`
  have h1 : ∀ x, J.star (θ (S' x)) + ε • J.star (θ.star (S' x)) = x := fun x => by
    simp only [hS', BHom.map_add, h0, h0']
    have h2 := hS1 x
    have h3 := hε' (χ₀ (m x))
    linear_combination (norm := module) h2 - h3
  have h2 : ∀ x, S'.star (θ.star (J x)) + ε • S'.star (θ (J x)) = x := fun x =>
    hflip (f := S') (g := J) (q := BHom.id k) h1 x
  let χ₁ : BHom k k := (S.star.comp (θ.comp J)).comp m + pull m χ₀
  have hχ₁ : ∀ x, χ₁ x = S.star (θ (J (m x))) + m.star (χ₀ (m x)) := fun x => rfl
  have hχ₁' : ∀ x, χ₁.star x = m.star (J.star (θ.star (S x))) + m.star (χ₀.star (m x)) := fun x =>
    rfl
  have h3 : ∀ x, S'.star (θ (S' x)) = χ₁ x - ε • χ₁.star x := fun x => by
    rw [hχ₁, hχ₁']
    simp only [hS', hS'', BHom.map_add, h0, BHom.map_sub, BHom.map_zsmul]
    have h4 := congrArg m.star (hS1 x)
    rw [BHom.map_add, BHom.map_zsmul] at h4
    have h5 := hm' x
    linear_combination (norm := module) h4 + h5
  have h3' : ∀ x, S'.star (θ.star (S' x)) = χ₁.star x - ε • χ₁ x := fun x => by
    have h4 := QEq.star_apply (θ := (0 : BHom k k)) (θ' := pull S' θ) (χ := χ₁)
      (fun x => by simpa using h3 x) x
    simpa [pull] using h4
  -- the third part
  let n : BHom C k := -(ε • S'.star.comp ((lam ε θ).comp R))
  have hn : ∀ x, n x = -(ε • (S'.star (θ (R x)) + ε • S'.star (θ.star (R x)))) := fun x => by
    change -(ε • S'.star (lam ε θ (R x))) = _
    simp
  let R' : BHom C A := R + J.comp n
  have hR' : ∀ x, R' x = R x + J (n x) := fun x => rfl
  have hR'' : ∀ x, R'.star x = R.star x + n.star (J.star x) := fun x => rfl
  have h4 : ∀ x, J.star (θ (R' x)) + ε • J.star (θ.star (R' x)) = 0 := fun x => by
    simp only [hR', BHom.map_add, h0, h0']
    have h5 := hR1 x
    have h6 := hε' (χ₀ (n x))
    linear_combination (norm := module) h5 - h6
  have h5 : ∀ x, S'.star (θ (R' x)) + ε • S'.star (θ.star (R' x)) = 0 := fun x => by
    simp only [hR', BHom.map_add]
    have h6 := congrArg (ε • ·) (h2 (n x))
    have h7 := hn x
    have h8 := hε' (S'.star (θ (J (n x))))
    have h9 := hε' (S'.star (θ (R x)) + ε • S'.star (θ.star (R x)))
    simp only [smul_add] at h6 h7 h8 h9 ⊢
    linear_combination (norm := module) h6 - h8 + ε • h7 - h9
  let χ₂ : BHom C C := (R.star.comp (θ.comp J)).comp n + pull n χ₀
  have hχ₂ : ∀ x, χ₂ x = R.star (θ (J (n x))) + n.star (χ₀ (n x)) := fun x => rfl
  have hχ₂' : ∀ x, χ₂.star x = n.star (J.star (θ.star (R x))) + n.star (χ₀.star (n x)) := fun x =>
    rfl
  have h6 : ∀ x, R'.star (θ (R' x)) = R.star (θ (R x)) + χ₂ x - ε • χ₂.star x := fun x => by
    rw [hχ₂, hχ₂']
    simp only [hR', hR'', BHom.map_add, h0, BHom.map_sub, BHom.map_zsmul]
    have h7 := congrArg n.star (hR1 x)
    rw [BHom.map_add, BHom.map_zsmul, BHom.map_zero] at h7
    linear_combination (norm := module) h7
  -- the isometry and its inverse
  let U : BHom ((k.prod k).prod C) A := (J.comp (BHom.fst k k) + S'.comp (BHom.snd k k)).comp
    (BHom.fst (k.prod k) C) +
    R'.comp (BHom.snd (k.prod k) C)
  let V : BHom A ((k.prod k).prod C) := (BHom.inl (k.prod k) C).comp
    ((BHom.inl k k).comp (ε • S'.star.comp (lam ε θ)) +
    (BHom.inr k k).comp (J.star.comp (lam ε θ))) + (BHom.inr (k.prod k) C).comp Q
  have hU : ∀ x, U x = J x.1.1 + S' x.1.2 + R' x.2 := fun x => rfl
  have hU' : ∀ a, U.star a = ((J.star a, S'.star a), R'.star a) := fun a => by
    change (((J.star a, 0) + (0, S'.star a), 0) + (0, R'.star a) : (K × K) × L) = _
    simp
  have hV : ∀ a, V a = ((ε • S'.star (lam ε θ a), J.star (lam ε θ a)), Q a) := fun a => by
    change (((ε • S'.star (lam ε θ a), 0) + (0, J.star (lam ε θ a)), 0) + (0, Q a) : (K × K) × L) =
      _
    simp
  have hQS' : ∀ x, Q (S' x) = 0 := fun x => by rw [hS', BHom.map_add, hQS, hQJ, add_zero]
  have hQR' : ∀ x, Q (R' x) = x := fun x => by rw [hR', BHom.map_add, hQR, hQJ, add_zero]
  have hVU : ∀ x, V (U x) = x := fun x => by
    rw [hV, hU]
    simp only [lam_apply, BHom.map_add, BHom.map_zsmul, h0, h0', h3, h3', hQJ, hQS', hQR', zero_add]
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · have h10 := hε' (χ₁ x.1.2)
      have h6 := hε' (S'.star (θ.star (J x.1.1)))
      have h7 := h2 x.1.1
      have h8 := congrArg (ε • ·) (h5 x.2)
      simp only [smul_add, smul_sub, smul_zero] at h8 ⊢
      linear_combination (norm := module) h7 + h6 - ε • h10 + h8
    · have h5 := h1 x.1.2
      have h6 := hε' (χ₀ x.1.1)
      have h7 := h4 x.2
      simp only [smul_sub]
      linear_combination (norm := module) h5 - h6 + h7
  refine ⟨U, V, fun a => ?_, hVU, BHom.blocks (BHom.blocks χ₀ 0 (S'.star.comp (θ.comp J)) χ₁) 0
    ((R'.star.comp (θ.comp J)).comp (BHom.fst k k) + (R'.star.comp (θ.comp S')).comp (BHom.snd k k))
      χ₂, fun x => ?_⟩
  · have h7 : a = U ((T a - m (J.star (lam ε θ a)) - n (Q a), J.star (lam ε θ a)), Q a) := by
      rw [hU, hS', hR', BHom.map_sub, BHom.map_sub]
      have h8 := hT a
      linear_combination (norm := module) -h8
    have h8 := hVU ((T a - m (J.star (lam ε θ a)) - n (Q a), J.star (lam ε θ a)), Q a)
    rw [← h7] at h8
    rw [h8, ← h7]
  · rw [pull_apply, hU, hU']
    have h7 := h1 x.1.2
    have h8 := h4 x.2
    have h9 := h5 x.2
    simp only [osum_apply, pull_apply, hyp_apply, BHom.blocks_apply, BHom.star_blocks,
      BHom.zero_apply, BHom.comp_apply, BHom.star_zero, zero_add, add_zero, BHom.map_add, h0, h3,
      h6, BHom.star_comp, BHom.star_star, BHom.star_add,
      BHom.add_apply, BHom.star_fst, BHom.star_snd, BHom.inl_apply, BHom.inr_apply, BHom.fst_apply,
      BHom.snd_apply]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst]
      linear_combination (norm := module) h7 + h8
    · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, Prod.snd_add, Prod.snd_sub,
        Prod.smul_snd]
      linear_combination (norm := module) h9
    · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd]
      module

-- A form with a lagrangian is hyperbolic.
theorem QIso.of_lagrangian (hε : ε * ε = 1) {θ : BHom A A} {J : BHom k A} {S : BHom k A}
    {T : BHom A k}
    (hJ : QEq ε 0 (pull J θ)) (hS : ∀ x, J.star (lam ε θ (S x)) = x)
    (hT : ∀ x, J (T x) + S (J.star (lam ε θ x)) = x) :
    QIso ε (hyp k) θ := by
  let C : Geo X PUnit := ⟨Empty, Module.Basis.empty PUnit, Empty.elim, fun _ _ => Set.toFinite _⟩
  refine QIso.trans ⟨BHom.inl (k.prod k) C, BHom.fst (k.prod k) C,
    fun x => Prod.ext rfl (Subsingleton.elim _ _), fun x => rfl, 0, fun x => ?_⟩
    (QIso.of_sublagrangian hε (R := (0 : BHom C A)) (Q := 0) hJ hS (fun x => by simp)
      (fun x => by simpa using hT x) (fun x => rfl) (fun x => rfl) fun x => Subsingleton.elim _ _)
  ext <;> simp

end MathlibExt.Topology.Annulus.Internal
