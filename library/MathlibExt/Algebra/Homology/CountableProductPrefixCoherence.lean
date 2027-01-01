/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CountableProductTail
public import Mathlib.CategoryTheory.Functor.Const

/-!
# Depth coherence of the original countable-product prefix complexes

For L ≤ M ≤ N, restriction from N to M and then L is the same original
restriction from N to L. The corresponding native tail inclusions and
coimage maps have the same composition law. The actual coimage charts
identify those maps with the computed finite-prefix restrictions.

The integer-stage prefix and quotient diagrams use their actual nonnegative
prefix lengths. They retain the original cochain projections, with no upper
support bound or comparison of a functor image with a countable product.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uI

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {I : Type uI} {c : ComplexShape I}
  (K : HomologicalComplex C c) (X : I → ℕ → C)
  [∀ i, HasProduct (X i)] (χ : ∀ i, K.X i ≅ ∏ᶜ X i)
  (b : ∀ i j n, X i n ⟶ X j n)
  (a : ∀ i j n, (k : Fin n) → X i k.val ⟶ X j n)
  (hrow : ∀ i j n, K.d i j ≫ (χ j).hom ≫ Pi.π (X j) n =
    (χ i).hom ≫ (Pi.π (X i) n ≫ b i j n +
      ∑ k : Fin n, Pi.π (X i) k.val ≫ a i j n k))

local notation "P" => countableProductPrefix K X χ b a hrow
local notation "p" => countableProductPrefixProjection K X χ b a hrow
local notation "ρ" => countableProductPrefixRestriction K X χ b a hrow
local notation "t" => countableProductTailMap K X χ b a hrow
local notation "q" => countableProductPrefixQuotientIso K X χ b a hrow

/-- Restriction retains each original finite product projection. -/
@[reassoc (attr := simp)]
theorem productPrefixRestrictionComponent_π (M N : ℕ) (hMN : M ≤ N) (i : I) (k : Fin M) :
    productPrefixRestrictionComponent X M N hMN i ≫
        Pi.π (fun j : Fin M => X i j.val) k =
      Pi.π (fun j : Fin N => X i j.val) ⟨k.val, lt_of_lt_of_le k.isLt hMN⟩ := by
  simp only [productPrefixRestrictionComponent, Pi.map'_comp_π, Category.comp_id]

/-- The finite product components compose along the actual depth inclusions. -/
theorem productPrefixRestrictionComponent_comp (L M N : ℕ)
    (hLM : L ≤ M) (hMN : M ≤ N) (i : I) :
    productPrefixRestrictionComponent X M N hMN i ≫
        productPrefixRestrictionComponent X L M hLM i =
      productPrefixRestrictionComponent X L N (le_trans hLM hMN) i := by
  unfold productPrefixRestrictionComponent
  simpa only [Category.comp_id, Function.comp_def] using
    (Pi.map'_comp_map' (f := fun k : Fin N => X i k.val) (g := fun k : Fin M => X i k.val)
      (h := fun k : Fin L => X i k.val)
      (fun k => ⟨k.val, lt_of_lt_of_le k.isLt hMN⟩)
      (fun k => ⟨k.val, lt_of_lt_of_le k.isLt hLM⟩)
      (fun k => 𝟙 (X i k.val)) (fun k => 𝟙 (X i k.val)))

/-- Restriction at the same depth is the identity of the actual prefix complex. -/
@[simp]
theorem countableProductPrefixRestriction_self (N : ℕ) :
    ρ N N (le_refl N) = 𝟙 (P N) := by
  apply (cancel_epi (p N)).mp
  simp only [countableProductPrefixProjection_restriction, Category.comp_id]

/-- The actual cochain restrictions compose for L ≤ M ≤ N. -/
@[reassoc]
theorem countableProductPrefixRestriction_comp (L M N : ℕ)
    (hLM : L ≤ M) (hMN : M ≤ N) :
    ρ M N hMN ≫ ρ L M hLM = ρ L N (le_trans hLM hMN) := by
  apply (cancel_epi (p N)).mp
  simp only [countableProductPrefixProjection_restriction,
    countableProductPrefixProjection_restriction_assoc]

/-- Each depth restriction is epic because the original smaller projection is epic. -/
instance countableProductPrefixRestriction_epi (M N : ℕ) (hMN : M ≤ N) :
    Epi (ρ M N hMN) :=
  epi_of_epi_fac (countableProductPrefixProjection_restriction K X χ b a hrow M N hMN)

/-- The same native kernel inclusion identifies the tail map at equal depths. -/
@[simp]
theorem countableProductTailMap_self (N : ℕ) :
    t N N (le_refl N) = 𝟙 (kernel (p N)) := by
  have h : p N ≫ ρ N N (le_refl N) = 𝟙 K ≫ p N := by
    simpa only [Category.id_comp] using
      countableProductPrefixProjection_restriction K X χ b a hrow N N (le_refl N)
  change kernel.map (p N) (p N) (𝟙 K) (ρ N N (le_refl N)) h = 𝟙 _
  exact kernel.map_id (p N) (ρ N N (le_refl N)) h

/-- Native tail inclusions compose along the same actual depth restrictions. -/
@[reassoc]
theorem countableProductTailMap_comp (L M N : ℕ) (hLM : L ≤ M) (hMN : M ≤ N) :
    t M N hMN ≫ t L M hLM = t L N (le_trans hLM hMN) := by
  apply (cancel_mono (kernel.ι (p L))).mp
  simp only [Category.assoc, countableProductTailMap_ι]

/-- The original commuting projection square induces the native coimage restriction. -/
def countableProductPrefixQuotientRestriction (M N : ℕ) (hMN : M ≤ N) :
    cokernel (kernel.ι (p N)) ⟶ cokernel (kernel.ι (p M)) :=
  (Abelian.coim (C := HomologicalComplex C c)).map
    (Arrow.homMk' (f := p N) (g := p M) (𝟙 K) (ρ M N hMN) (by
      simpa only [Category.id_comp] using
        (countableProductPrefixProjection_restriction K X χ b a hrow M N hMN).symm))

local notation "Qρ" => countableProductPrefixQuotientRestriction K X χ b a hrow

/-- The native quotient map retains the original ambient identity before quotienting. -/
@[reassoc (attr := simp)]
theorem countableProductPrefixQuotientRestriction_π (M N : ℕ) (hMN : M ≤ N) :
    cokernel.π (kernel.ι (p N)) ≫ Qρ M N hMN = cokernel.π (kernel.ι (p M)) := by
  simp only [countableProductPrefixQuotientRestriction, Abelian.coim_map,
    Arrow.homMk'_left, Arrow.mk_hom, cokernel.π_desc]
  change (𝟙 K) ≫ Abelian.coimage.π (p M) = Abelian.coimage.π (p M)
  exact Category.id_comp (Abelian.coimage.π (p M))

/-- The computed coimage charts give the original finite-prefix restriction square. -/
@[reassoc]
theorem countableProductPrefixQuotientRestriction_comm (M N : ℕ) (hMN : M ≤ N) :
    Qρ M N hMN ≫ (q M).hom = (q N).hom ≫ ρ M N hMN := by
  apply (cancel_epi (cokernel.π (kernel.ι (p N)))).mp
  simp only [countableProductPrefixQuotientRestriction_π_assoc,
    countableProductPrefixQuotientIso_π_hom, countableProductPrefixQuotientIso_π_hom_assoc,
    countableProductPrefixProjection_restriction]

/-- The quotient restriction is the actual restriction in the earned quotient charts. -/
theorem countableProductPrefixQuotientRestriction_eq_chart (M N : ℕ) (hMN : M ≤ N) :
    Qρ M N hMN = (q N).hom ≫ ρ M N hMN ≫ (q M).inv := by
  apply (cancel_mono (q M).hom).mp
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    countableProductPrefixQuotientRestriction_comm K X χ b a hrow M N hMN

/-- The actual native quotient restriction at equal depth is the identity. -/
@[simp]
theorem countableProductPrefixQuotientRestriction_self (N : ℕ) :
    Qρ N N (le_refl N) = 𝟙 _ := by
  let f := kernel.ι (p N)
  have h : f ≫ 𝟙 K = 𝟙 (kernel (p N)) ≫ f := by
    rw [Category.comp_id, Category.id_comp]
  simp only [countableProductPrefixQuotientRestriction, Abelian.coim_map,
    Arrow.homMk'_left, Arrow.mk_hom]
  change cokernel.map f f (𝟙 (kernel (p N))) (𝟙 K) h.symm = 𝟙 _
  exact cokernel.map_id f (𝟙 (kernel (p N))) h.symm

/-- The native coimage maps compose for L ≤ M ≤ N before using any quotient chart. -/
@[reassoc]
theorem countableProductPrefixQuotientRestriction_comp (L M N : ℕ)
    (hLM : L ≤ M) (hMN : M ≤ N) :
    Qρ M N hMN ≫ Qρ L M hLM = Qρ L N (le_trans hLM hMN) := by
  apply (cancel_epi (cokernel.π (kernel.ι (p N)))).mp
  simp only [countableProductPrefixQuotientRestriction_π,
    countableProductPrefixQuotientRestriction_π_assoc]

/-- Every actual quotient restriction is epic, through its computed finite-prefix charts. -/
instance countableProductPrefixQuotientRestriction_epi (M N : ℕ) (hMN : M ≤ N) :
    Epi (Qρ M N hMN) := by
  rw [countableProductPrefixQuotientRestriction_eq_chart]
  infer_instance

private theorem prefixDepth_le_of_hom {i j : OrderDual ℤ} (f : i ⟶ j) :
    (j : ℤ).toNat ≤ (i : ℤ).toNat := by
  change (OrderDual.ofDual j).toNat ≤ (OrderDual.ofDual i).toNat
  have h : OrderDual.ofDual j ≤ OrderDual.ofDual i :=
    (OrderDual.ofDual_le_ofDual (α := ℤ) (a := j) (b := i)).mpr
      (leOfHom (X := OrderDual ℤ) (x := i) (y := j) f)
  exact Int.toNat_le_toNat h

/-- All integer stages of the actual prefix complex form the depth restriction diagram. -/
def countableProductPrefixFunctor : OrderDual ℤ ⥤ HomologicalComplex C c where
  obj i := P (i : ℤ).toNat
  map {i j} f := ρ (j : ℤ).toNat (i : ℤ).toNat
    (by exact prefixDepth_le_of_hom f)
  map_id i := countableProductPrefixRestriction_self K X χ b a hrow (i : ℤ).toNat
  map_comp {i j k} f g := by
    exact (countableProductPrefixRestriction_comp K X χ b a hrow
      (k : ℤ).toNat (j : ℤ).toNat (i : ℤ).toNat
      (prefixDepth_le_of_hom g) (prefixDepth_le_of_hom f)).symm

/-- The original ambient projections are natural in the actual integer depth diagram. -/
def countableProductPrefixProjectionNatTrans :
    (Functor.const (OrderDual ℤ)).obj K ⟶ countableProductPrefixFunctor K X χ b a hrow where
  app i := p (i : ℤ).toNat
  naturality i j f := by
    change (𝟙 K) ≫ p (j : ℤ).toNat =
      p (i : ℤ).toNat ≫ ρ (j : ℤ).toNat (i : ℤ).toNat (prefixDepth_le_of_hom f)
    exact (Category.id_comp _).trans
      (countableProductPrefixProjection_restriction K X χ b a hrow
        (j : ℤ).toNat (i : ℤ).toNat (prefixDepth_le_of_hom f)).symm

/-- The same native coimage quotients form the integer-stage quotient diagram. -/
def countableProductPrefixQuotientFunctor : OrderDual ℤ ⥤ HomologicalComplex C c where
  obj i := cokernel (kernel.ι (p (i : ℤ).toNat))
  map {i j} f := Qρ (j : ℤ).toNat (i : ℤ).toNat
    (by exact prefixDepth_le_of_hom f)
  map_id i := countableProductPrefixQuotientRestriction_self K X χ b a hrow (i : ℤ).toNat
  map_comp {i j k} f g := by
    exact (countableProductPrefixQuotientRestriction_comp K X χ b a hrow
      (k : ℤ).toNat (j : ℤ).toNat (i : ℤ).toNat
      (prefixDepth_le_of_hom g) (prefixDepth_le_of_hom f)).symm

/-- The earned original coimage charts identify the actual integer-stage diagrams. -/
def countableProductPrefixQuotientNatIso :
    countableProductPrefixQuotientFunctor K X χ b a hrow ≅
      countableProductPrefixFunctor K X χ b a hrow :=
  NatIso.ofComponents (fun i => q (i : ℤ).toNat) (by
    intro i j f
    exact countableProductPrefixQuotientRestriction_comm K X χ b a hrow
      (j : ℤ).toNat (i : ℤ).toNat
      (prefixDepth_le_of_hom f))

/-- Before the actual quotient charts, the literal quotient projections are natural in depth. -/
def countableProductPrefixQuotientProjectionNatTrans :
    (Functor.const (OrderDual ℤ)).obj K ⟶
      countableProductPrefixQuotientFunctor K X χ b a hrow where
  app i := cokernel.π (kernel.ι (p (i : ℤ).toNat))
  naturality i j f := by
    change (𝟙 K) ≫ cokernel.π (kernel.ι (p (j : ℤ).toNat)) =
      cokernel.π (kernel.ι (p (i : ℤ).toNat)) ≫
        Qρ (j : ℤ).toNat (i : ℤ).toNat (prefixDepth_le_of_hom f)
    exact (Category.id_comp _).trans
      (countableProductPrefixQuotientRestriction_π K X χ b a hrow
        (j : ℤ).toNat (i : ℤ).toNat (prefixDepth_le_of_hom f)).symm

/-- The native quotient projections followed by the earned charts
are the same original ambient projections. -/
theorem countableProductPrefixQuotientProjectionNatTrans_comp :
    countableProductPrefixQuotientProjectionNatTrans K X χ b a hrow ≫
        (countableProductPrefixQuotientNatIso K X χ b a hrow).hom =
      countableProductPrefixProjectionNatTrans K X χ b a hrow := by
  apply NatTrans.ext
  funext i
  change cokernel.π (kernel.ι (p (i : ℤ).toNat)) ≫ (q (i : ℤ).toNat).hom =
    p (i : ℤ).toNat
  exact countableProductPrefixQuotientIso_π_hom K X χ b a hrow (i : ℤ).toNat

end HomologicalComplex
