/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentDifferential

/-!
# Actual localized negative stages and their periodic colimit

The stage with lower bound -k contains the genuine full product of all
remaining exponents. The original mixed differential preserves that
bound. Increasing k is actual lower-bound zero extension, which is a
chain map. The bounded Laurent complex is its native cochain colimit,
proved degreewise from the coefficient universal property.

These maps extend the allowed finite negative tail. They are distinct
from zero extension at an upper negative-column cut, which can fail to
commute with the mixed differential.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentDifferential

universe u

namespace MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LocalizedStages

variable {R : Type u} [CommRing R] {G : GradedMixed R}
    (M : ∀ q : ℤ, NegativeCyclicModel G q) (p : ℤ)

/-- The fixed-bound stage differential is the Laurent row on every retained exponent. -/
def differential (n : ℤ) (k : ℕ) :
    LaurentProduct.stage (factors G p n) k ⟶ LaurentProduct.stage (factors G p (n + 1)) k :=
  let f : LaurentProduct.stage (factors G p n) k ⟶
      LaurentProduct.laurent (factors G p (n + 1)) :=
    LaurentProduct.embed (factors G p n) k ≫ LaurentDifferential.differential G p n
  ModuleCat.ofHom
    { toFun x j := ambient G p n (LaurentProduct.embed (factors G p n) k x).val j.val
      map_add' := by
        intro x y
        funext j
        change (f.hom (x + y)).val j.val = (f.hom x + f.hom y).val j.val
        exact congrArg (fun v : LaurentProduct.laurent (factors G p (n + 1)) => v.val j.val)
          (f.hom.map_add x y)
      map_smul' := by
        intro r x
        funext j
        change (f.hom (r • x)).val j.val = ((RingHom.id R) r • f.hom x).val j.val
        exact congrArg (fun v : LaurentProduct.laurent (factors G p (n + 1)) => v.val j.val)
          (f.hom.map_smul' r x) }

/-- The actual lower-bound inclusion commutes with the original periodic differential. -/
@[reassoc]
theorem differential_embed (n : ℤ) (k : ℕ) :
    differential p n k ≫ LaurentProduct.embed (factors G p (n + 1)) k =
      LaurentProduct.embed (factors G p n) k ≫ LaurentDifferential.differential G p n := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  let u : LaurentProduct.laurent (factors G p (n + 1)) :=
    (LaurentDifferential.differential G p n).hom
      ((LaurentProduct.embed (factors G p n) k).hom x)
  have hu : LaurentProduct.Supported (factors G p (n + 1)) u.val k :=
    ambient_supported G p n (LaurentProduct.embed_supported (factors G p n) k x)
  change (LaurentProduct.embed (factors G p (n + 1)) k).hom
    (LaurentProduct.representative (factors G p (n + 1)) u k) = u
  exact LaurentProduct.embed_representative (factors G p (n + 1)) u k hu

include M in
/-- Every fixed-bound localized stage has an earned differential square. -/
theorem differential_square (n : ℤ) (k : ℕ) :
    differential (G := G) p n k ≫ differential p (n + 1) k = 0 := by
  apply (cancel_mono (LaurentProduct.embed (factors G p (n + 1 + 1)) k)).1
  rw [Category.assoc, differential_embed, ← Category.assoc, differential_embed,
    Category.assoc, LaurentDifferential.differential_square M p n, comp_zero, zero_comp]

include M in
/-- The cochain stage allows the fixed negative tail and the complete positive tail. -/
def stage (k : ℕ) : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.of (fun n => LaurentProduct.stage (factors G p n) k)
    (fun n => differential p n k) (fun n => differential_square M p n k)

/-- A localized stage has its actual original inclusion into the periodic complex. -/
def embedding (k : ℕ) : stage M p k ⟶ LaurentDifferential.complex M p :=
  CochainComplex.ofHom (fun n => LaurentProduct.embed (factors G p n) k) (fun n => by
    simp only [stage, LaurentDifferential.complex, CochainComplex.of_d]
    exact differential_embed p n k)

/-- Every localized negative-stage inclusion is degreewise monic. -/
instance embedding_f_mono (k : ℕ) (n : ℤ) : Mono ((embedding M p k).f n) :=
  LaurentProduct.embed_mono (factors G p n) k

/-- Increasing the allowed finite negative tail gives its actual cochain extension map. -/
def extend {k l : ℕ} (h : k ≤ l) : stage M p k ⟶ stage M p l :=
  CochainComplex.ofHom (fun n => LaurentProduct.extend (factors G p n) h) (fun n => by
    symm
    apply (cancel_mono (LaurentProduct.embed (factors G p (n + 1)) l)).1
    simp only [stage, CochainComplex.of_d]
    rw [Category.assoc, differential_embed, ← Category.assoc, LaurentProduct.extend_embed,
      ← differential_embed, Category.assoc, LaurentProduct.extend_embed])

/-- The original lower-bound extension maps retain the actual periodic embeddings. -/
@[reassoc]
theorem extend_embedding {k l : ℕ} (h : k ≤ l) :
    extend M p h ≫ embedding M p l = embedding M p k := by
  apply HomologicalComplex.hom_ext
  intro n
  exact LaurentProduct.extend_embed (factors G p n) h

/-- The actual cochain stages form the direct system of localized negative tails. -/
def system : ℕ ⥤ CochainComplex (ModuleCat.{u} R) ℤ where
  obj k := stage M p k
  map f := extend M p (leOfHom f)
  map_id k := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (LaurentProduct.system (factors G p n)).map_id k
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (LaurentProduct.system (factors G p n)).map_comp f g

/-- The actual localized negative inclusions give a periodic cocone. -/
def cocone : Cocone (system M p) where
  pt := LaurentDifferential.complex M p
  ι :=
    { app k := embedding M p k
      naturality k l f := by
        change extend M p (leOfHom f) ≫ embedding M p l = embedding M p k ≫ 𝟙 _
        rw [extend_embedding, Category.comp_id] }

/-- An actual cochain cocone supplies its original coefficient cocone in each degree. -/
def degreeCocone (s : Cocone (system M p)) (n : ℤ) :
    Cocone (LaurentProduct.system (factors G p n)) where
  pt := s.pt.X n
  ι :=
    { app k := (s.ι.app k).f n
      naturality k l f := by
        let qk : stage M p k ⟶ s.pt := s.ι.app k
        let ql : stage M p l ⟶ s.pt := s.ι.app l
        let e : stage M p k ⟶ stage M p l := extend M p (leOfHom f)
        have h : e ≫ ql = qk ≫ 𝟙 s.pt := s.ι.naturality f
        have h' : e ≫ ql = qk := h.trans (Category.comp_id qk)
        change e.f n ≫ ql.f n = qk.f n ≫ 𝟙 (s.pt.X n)
        exact (HomologicalComplex.comp_f e ql n).symm.trans
          ((congrArg (fun a : stage M p k ⟶ s.pt => a.f n) h').trans
            (Category.comp_id (qk.f n)).symm) }

/-- The actual Laurent coefficient lifts assemble into a genuine periodic cochain cocone lift. -/
def desc (s : Cocone (system M p)) : LaurentDifferential.complex M p ⟶ s.pt :=
  CochainComplex.ofHom (fun n => LaurentProduct.desc (factors G p n) (degreeCocone M p s n)) (fun n => by
    simp only [LaurentDifferential.complex, CochainComplex.of_d]
    let a₀ : LaurentProduct.laurent (factors G p n) ⟶ s.pt.X n :=
      LaurentProduct.desc (factors G p n) (degreeCocone M p s n)
    let a₁ : LaurentProduct.laurent (factors G p (n + 1)) ⟶ s.pt.X (n + 1) :=
      LaurentProduct.desc (factors G p (n + 1)) (degreeCocone M p s (n + 1))
    let d := LaurentDifferential.differential G p n
    let dS := s.pt.d n (n + 1)
    symm
    change a₀ ≫ dS = d ≫ a₁
    apply (LaurentProduct.isColimit (factors G p n)).hom_ext
    intro k
    let e₀ := LaurentProduct.embed (factors G p n) k
    let e₁ := LaurentProduct.embed (factors G p (n + 1)) k
    let dK := differential (G := G) p n k
    let q : stage M p k ⟶ s.pt := s.ι.app k
    let q₀ : LaurentProduct.stage (factors G p n) k ⟶ s.pt.X n := q.f n
    let q₁ : LaurentProduct.stage (factors G p (n + 1)) k ⟶ s.pt.X (n + 1) :=
      q.f (n + 1)
    have h₀ : e₀ ≫ a₀ = q₀ := LaurentProduct.embed_desc (factors G p n) (degreeCocone M p s n) k
    have h₁ : e₁ ≫ a₁ = q₁ :=
      LaurentProduct.embed_desc (factors G p (n + 1)) (degreeCocone M p s (n + 1)) k
    have hd : (stage M p k).d n (n + 1) = dK := by
      simp only [dK, stage, CochainComplex.of_d]
    have hComm : q₀ ≫ dS = dK ≫ q₁ :=
      (q.comm n (n + 1)).trans
        (congrArg (fun g : (stage M p k).X n ⟶ (stage M p k).X (n + 1) => g ≫ q₁) hd)
    have hEmbed : dK ≫ e₁ = e₀ ≫ d := differential_embed p n k
    have hLeft : e₀ ≫ (a₀ ≫ dS) = q₀ ≫ dS :=
      (Category.assoc e₀ a₀ dS).symm.trans
        (congrArg (fun g : LaurentProduct.stage (factors G p n) k ⟶ s.pt.X n => g ≫ dS) h₀)
    have hRight : e₀ ≫ (d ≫ a₁) = dK ≫ q₁ :=
      (Category.assoc e₀ d a₁).symm.trans
        ((congrArg (fun g : LaurentProduct.stage (factors G p n) k ⟶
            LaurentProduct.laurent (factors G p (n + 1)) => g ≫ a₁) hEmbed.symm).trans
          ((Category.assoc dK e₁ a₁).trans
            (congrArg (fun g : LaurentProduct.stage (factors G p (n + 1)) k ⟶ s.pt.X (n + 1) =>
              dK ≫ g) h₁)))
    change e₀ ≫ (a₀ ≫ dS) = e₀ ≫ (d ≫ a₁)
    exact (hLeft.trans hComm).trans hRight.symm)

/-- The constructed periodic cochain lift retains every original localized negative-stage map. -/
@[reassoc]
theorem embedding_desc (s : Cocone (system M p)) (k : ℕ) :
    embedding M p k ≫ desc M p s = s.ι.app k := by
  apply HomologicalComplex.hom_ext
  intro n
  refine (HomologicalComplex.comp_f (embedding M p k) (desc M p s) n).trans ?_
  let a : LaurentProduct.laurent (factors G p n) ⟶ s.pt.X n :=
    LaurentProduct.desc (factors G p n) (degreeCocone M p s n)
  let q : LaurentProduct.stage (factors G p n) k ⟶ s.pt.X n := (s.ι.app k).f n
  change LaurentProduct.embed (factors G p n) k ≫ a = q
  exact LaurentProduct.embed_desc (factors G p n) (degreeCocone M p s n) k

/-- The genuine bounded-Laurent periodic complex is the native cochain colimit of localized stages. -/
def isColimit : IsColimit (cocone M p) where
  desc s := desc M p s
  fac s k := embedding_desc M p s k
  uniq s m hm := by
    apply HomologicalComplex.hom_ext
    intro n
    apply (LaurentProduct.isColimit (factors G p n)).hom_ext
    intro k
    let e := LaurentProduct.embed (factors G p n) k
    let a : LaurentProduct.laurent (factors G p n) ⟶ s.pt.X n :=
      LaurentProduct.desc (factors G p n) (degreeCocone M p s n)
    let b : LaurentProduct.laurent (factors G p n) ⟶ s.pt.X n := m.f n
    let q : LaurentProduct.stage (factors G p n) k ⟶ s.pt.X n := (s.ι.app k).f n
    have h : embedding M p k ≫ m = s.ι.app k := hm k
    have hcomp : e ≫ b = q :=
      (HomologicalComplex.comp_f (embedding M p k) m n).symm.trans
        (congrArg (fun f : stage M p k ⟶ s.pt => f.f n) h)
    have hfac : e ≫ a = q := LaurentProduct.embed_desc (factors G p n) (degreeCocone M p s n) k
    change e ≫ b = e ≫ a
    exact hcomp.trans hfac.symm

end MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LocalizedStages
