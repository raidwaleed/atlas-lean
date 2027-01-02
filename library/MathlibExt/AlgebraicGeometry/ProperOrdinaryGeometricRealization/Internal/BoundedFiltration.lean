/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Single
public import Mathlib.CategoryTheory.Retract
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Induction on bounded cochain complexes using graded splittings

Projection onto the lowest term of a bounded complex has a kernel supported in a shorter
interval. Iterating this construction reduces a property closed under degreewise split
extensions and retracts to the corresponding property on complexes in one degree.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.BoundedFiltration

open _root_.CategoryTheory _root_.CategoryTheory.Limits HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
    (X : CochainComplex C ℤ) (n : ℤ) [X.IsStrictlyGE n]

/- The term `X.X n`, as a complex in degree `n`. -/
private abbrev term := (single C (.up ℤ) n).obj (X.X n)

/- The projection of a complex that is zero below degree `n` to its term of degree `n`. -/
private def project : X ⟶ term X n :=
  mkHomToSingle (𝟙 (X.X n)) (by
    intro i hi
    exact (X.isZero_of_isStrictlyGE n i (by change i + 1 = n at hi; omega)).eq_of_src _ _)

/- The projection `project X n` is an isomorphism in degree `n`. -/
private theorem project_iso : IsIso ((project X n).f n) := by
  rw [project, mkHomToSingle_f, Category.id_comp]
  infer_instance

/- The projection to the term of degree `n` and its kernel, as a short complex. -/
private def sequence : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (kernel.ι (project X n)) (project X n) (kernel.condition _)

/- The short complex `sequence X n` is exact in every degree. -/
private theorem evaluation_exact (i : ℤ) : ((sequence X n).map (eval _ _ i)).Exact := by
  have h : (sequence X n).Exact := ShortComplex.exact_of_f_is_kernel _
    (kernelIsKernel (project X n))
  exact h.map_of_preservesLeftHomologyOf _

/- The sequence `sequence X n` splits in every degree. -/
private def splitAt (i : ℤ) : ((sequence X n).map (eval _ _ i)).Splitting := by
  let S := (sequence X n).map (eval _ _ i)
  have hm : Mono S.f := (eval C (.up ℤ) i).map_mono (kernel.ι (project X n))
  by_cases e : i = n
  · subst i
    have hi : IsIso S.g := project_iso X n
    exact ShortComplex.Splitting.ofExactOfSection S (evaluation_exact X n n)
      (inv S.g) (IsIso.inv_hom_id _) hm
  · have h : IsZero S.X₃ := isZero_single_obj_X (.up ℤ) n (X.X n) i e
    exact ShortComplex.Splitting.ofExactOfSection S (evaluation_exact X n i) 0 (h.eq_of_src _ _) hm

/- The kernel of `project X n` is zero in degree `n`. -/
private theorem kernel_zero : IsZero ((kernel (project X n)).X n) :=
  (splitAt X n n).shortExact.isIso_g_iff.mp (project_iso X n)

/- The kernel of `project X n` is all of `X` in degrees other than `n`. -/
private theorem kernel_iso (i : ℤ) (hi : i ≠ n) : IsIso ((kernel.ι (project X n)).f i) :=
  (splitAt X n i).shortExact.isIso_f_iff.mpr (isZero_single_obj_X (.up ℤ) n (X.X n) i hi)

/- The kernel of `project X n` is zero below degree `n + 1`. -/
private theorem kernel_lower : CochainComplex.IsStrictlyGE (kernel (project X n)) (n + 1) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  by_cases e : i = n
  · subst i
    exact kernel_zero X n
  have := kernel_iso X n i e
  exact (X.isZero_of_isStrictlyGE n i (by omega)).of_iso (asIso ((kernel.ι (project X n)).f i))

/- The kernel of `project X n` is zero above degree `m` if `X` is. -/
private theorem kernel_upper (m : ℤ) [X.IsStrictlyLE m] :
    CochainComplex.IsStrictlyLE (kernel (project X n)) m := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  by_cases e : i = n
  · subst i
    exact kernel_zero X n
  have := kernel_iso X n i e
  exact (X.isZero_of_isStrictlyLE m i hi).of_iso (asIso ((kernel.ι (project X n)).f i))

/- A class of complexes closed under zero objects, retracts and degreewise split extensions. -/
structure Closed (P : ObjectProperty (CochainComplex C ℤ)) : Prop where
  /- The class contains the zero objects. -/
  zero : ∀ X, IsZero X → P X
  /- The class contains the retracts of its members. -/
  retract : ∀ {X Y}, Retract X Y → P Y → P X
  /- The class contains the degreewise split extensions of its members. -/
  extension : ∀ S : ShortComplex (CochainComplex C ℤ),
    (∀ i, (S.map (eval C (.up ℤ) i)).Splitting) → P S.X₁ → P S.X₃ → P S.X₂

variable {P : ObjectProperty (CochainComplex C ℤ)} (h : Closed P)

include h in
/- A bounded complex lies in the closed class `P` if each term, as a single complex, does. -/
theorem bounded (X : CochainComplex C ℤ) (n m : ℤ) [X.IsStrictlyGE n] [X.IsStrictlyLE m]
    (ht : ∀ i, n ≤ i → i ≤ m → P ((single C (.up ℤ) i).obj (X.X i))) : P X := by
  by_cases e : n ≤ m
  · refine h.extension (sequence X n) (splitAt X n) ?_ (ht n le_rfl e)
    have hl := kernel_lower X n
    have hu := kernel_upper X n m
    refine bounded (kernel (project X n)) (n + 1) m ?_
    intro i hi hi'
    have := kernel_iso X n i (by omega)
    let t := (single C (.up ℤ) i).mapIso (asIso ((kernel.ι (project X n)).f i))
    exact h.retract (Retract.ofIso t) (ht i (by omega) hi')
  · apply h.zero
    rw [IsZero.iff_id_eq_zero]
    apply HomologicalComplex.hom_ext
    intro i
    by_cases a : i < n
    · exact (X.isZero_of_isStrictlyGE n i a).eq_of_src _ _
    · exact (X.isZero_of_isStrictlyLE m i (by omega)).eq_of_src _ _
termination_by (m + 1 - n).toNat
decreasing_by omega

section Sums

open scoped ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts

include h in
/- Finite coproducts of objects whose single complexes lie in `P` have this property too. -/
theorem single_sum {I : Type} [Finite I] (V : I → C) (i : ℤ)
    (hv : ∀ j, P ((single C (.up ℤ) i).obj (V j))) : P ((single C (.up ℤ) i).obj (∐ V)) := by
  let F := single C (.up ℤ) i
  let Q : ObjectProperty C := fun Y => P (F.obj Y)
  have hi : Q.IsClosedUnderIsomorphisms :=
    ⟨fun e hx => h.retract (Retract.ofIso (F.mapIso e.symm)) hx⟩
  have hz : Q.ContainsZero := ⟨0, Limits.isZero_zero _, h.zero _ (F.map_isZero
    (Limits.isZero_zero _))⟩
  have hb : Q.IsClosedUnderBinaryCoproducts := by
    apply ObjectProperty.IsClosedUnderColimitsOfShape.mk'
    rintro _ ⟨D, hD⟩
    let A := D.obj ⟨WalkingPair.left⟩
    let B := D.obj ⟨WalkingPair.right⟩
    let e : colimit D ≅ A ⊞ B := HasColimit.isoOfNatIso (diagramIsoPair D) ≪≫
      (biprod.isoCoprod A B).symm
    let S := ShortComplex.mk (biprod.inl : A ⟶ A ⊞ B) (biprod.snd : A ⊞ B ⟶ B) (by simp)
    let σ : S.Splitting := ShortComplex.Splitting.ofHasBinaryBiproduct A B
    exact h.retract (Retract.ofIso (F.mapIso e)) (h.extension (S.map F)
      (fun j => (σ.map F).map (eval _ _ j)) (hD ⟨WalkingPair.left⟩) (hD ⟨WalkingPair.right⟩))
  have := ObjectProperty.IsClosedUnderFiniteCoproducts.mk' (P := Q)
  exact Q.prop_coproduct hv

end Sums

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.BoundedFiltration
