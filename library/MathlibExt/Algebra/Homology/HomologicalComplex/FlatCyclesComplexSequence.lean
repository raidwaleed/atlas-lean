/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.FlatCoefficientHomology
public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesComplex

/-!
# The pure cycles-complex exact sequence

The canonical cycles complex and outgoing-image complex both have zero
differentials. For a nonnegative complex with flat terms and flat homology,
their actual terms are flat. The native cycles--complex--outgoing-image
short exact sequence consequently remains short exact under every fixed
coefficient tensor. Its degree-zero outgoing image is the image of the
zero differential, rather than an extra boundary hypothesis.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace ModuleCat

variable {R : Type u} [CommRing R]

/-- The actual image of a zero module map is a flat zero module. -/
theorem flat_image_zero (M N : ModuleCat.{v} R) :
    Module.Flat R (Abelian.image (0 : M ⟶ N) : ModuleCat.{v} R) := by
  let f : M ⟶ Abelian.image (0 : M ⟶ N) := Abelian.factorThruImage (0 : M ⟶ N)
  have hf : f = 0 := by
    apply (cancel_mono (Abelian.image.ι (0 : M ⟶ N))).mp
    simp only [f, Abelian.image.fac, zero_comp]
  have hs : Function.Surjective f.hom :=
    (ModuleCat.epi_iff_surjective f).mp
      (inferInstanceAs (Epi (Abelian.factorThruImage (0 : M ⟶ N))))
  let : Subsingleton (Abelian.image (0 : M ⟶ N) : ModuleCat.{v} R) := ⟨fun x y => by
    obtain ⟨a, ha⟩ := hs x
    obtain ⟨b, hb⟩ := hs y
    rw [← ha, ← hb, hf] <;> rfl⟩
  infer_instance

end ModuleCat

namespace HomologicalComplex

variable {R : Type u} [CommRing R]
  (K : ChainComplex (ModuleCat.{v} R) ℕ)

/-- The canonical zero-differential cycles complex has flat actual terms. -/
theorem cyclesZeroComplex_terms_flat
    (hX : ∀ n : ℕ, Module.Flat R (K.X n))
    (hH : ∀ n : ℕ, Module.Flat R (K.homology n)) (n : ℕ) :
    Module.Flat R ((cyclesZeroComplex K).X n) := cycles_flat K hX hH n

/-- The canonical outgoing-image complex has flat actual terms, including degree zero. -/
theorem outgoingImageZeroComplex_terms_flat
    (hX : ∀ n : ℕ, Module.Flat R (K.X n))
    (hH : ∀ n : ℕ, Module.Flat R (K.homology n)) (n : ℕ) :
    Module.Flat R ((outgoingImageZeroComplex K).X n) := by
  rw [outgoingImageZeroComplex_X]
  cases n with
  | zero =>
      have hnext : (ComplexShape.down ℕ).next 0 = 0 :=
        (ComplexShape.down ℕ).next_eq_self' 0 (by simp [ComplexShape.down_Rel])
      rw [hnext, K.shape 0 0 (by simp [ComplexShape.down_Rel])]
      exact ModuleCat.flat_image_zero (K.X 0) (K.X 0)
  | succ n =>
      have hnext : (ComplexShape.down ℕ).next (n + 1) = n :=
        (ComplexShape.down ℕ).next_eq' (by simp [ComplexShape.down_Rel])
      rw [hnext]
      exact boundaries_flat K hX hH n

/-- The actual canonical complex sequence is pure under an arbitrary fixed coefficient tensor. -/
theorem cyclesComplexSequence_map_coefficient_shortExact
    (hX : ∀ n : ℕ, Module.Flat R (K.X n))
    (hH : ∀ n : ℕ, Module.Flat R (K.homology n))
    (M : ModuleCat.{w} R) :
    ((cyclesComplexSequence K).map
      ((ModuleCat.originalCoefficientTensorFunctor.{u, v, w} R M).mapHomologicalComplex
        (ComplexShape.down ℕ))).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  change ((cyclesImageSequence K n ((ComplexShape.down ℕ).next n)).map
    ((ModuleCat.tensorBifunctorAt R).obj M)).ShortExact
  have hSeq := cyclesImageSequence_shortExact K n ((ComplexShape.down ℕ).next n) rfl
  exact @ShortComplex.ShortExact.moduleCat_map_tensor R _ _ hSeq
    (outgoingImageZeroComplex_terms_flat K hX hH n) M

end HomologicalComplex
