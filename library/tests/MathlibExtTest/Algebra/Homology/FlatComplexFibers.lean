/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FlatComplexFibers
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Tests for the fibres of bounded complexes of flat modules

Let `C` be a bounded complex of flat modules over a Noetherian ring whose homology modules are
finitely generated. The primes at which the homology of the fibre of `C` in a given degree is zero
form an open set. Over an integral domain, the Euler characteristic of the fibre is the same at all
primes. A finitely generated flat module in degree zero is an example of such a complex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace MathlibExt.Algebra.Homology.FlatComplex

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

section Complex

variable (C : CochainComplex (ModuleCat.{u} A) ℕ) [∀ n, Module.Flat A (C.X n)] {N : ℕ}
  (hN : ∀ n, N < n → IsZero (C.X n)) (hfin : ∀ n, Module.Finite A (C.homology n))
include hN hfin

-- The primes at which the homology of the fibre in degree `n` is zero form an open set.
example (n : ℕ) : IsOpen {y : PrimeSpectrum A | Module.finrank y.asIdeal.ResidueField
    ((((ModuleCat.extendScalars (algebraMap A y.asIdeal.ResidueField)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj C).homology n) = 0} := by
  simpa only [Set.preimage, Set.mem_Iio, Nat.lt_one_iff] using
    upperSemicontinuous_iff_isOpen_preimage.1 (upperSemicontinuous_finrank_homology C hN hfin n) 1

-- Over an integral domain, the Euler characteristic of the fibre is the same at all primes.
example [IsDomain A] (y z : PrimeSpectrum A) :
    ∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i * Module.finrank y.asIdeal.ResidueField
      ((((ModuleCat.extendScalars (algebraMap A y.asIdeal.ResidueField)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj C).homology i) =
    ∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i * Module.finrank z.asIdeal.ResidueField
      ((((ModuleCat.extendScalars (algebraMap A z.asIdeal.ResidueField)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj C).homology i) :=
  (isLocallyConstant_sum_finrank_homology C hN hfin).apply_eq_of_preconnectedSpace y z

end Complex

-- A finitely generated flat module in degree zero satisfies the hypotheses.
example (M : ModuleCat.{u} A) [Module.Finite A M] [Module.Flat A M] (n : ℕ) :
    UpperSemicontinuous fun y : PrimeSpectrum A ↦ Module.finrank y.asIdeal.ResidueField
      ((((ModuleCat.extendScalars (algebraMap A y.asIdeal.ResidueField)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj
          ((CochainComplex.single₀ (ModuleCat.{u} A)).obj M)).homology n) := by
  let C := (CochainComplex.single₀ (ModuleCat.{u} A)).obj M
  have h₀ (n : ℕ) (hn : n ≠ 0) : IsZero (C.X n) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 M n hn
  have h₁ (n : ℕ) : Module.Flat A (C.X n) := by
    obtain rfl | hn := eq_or_ne n 0
    · exact inferInstanceAs (Module.Flat A M)
    · have := ModuleCat.subsingleton_of_isZero (h₀ n hn)
      infer_instance
  refine upperSemicontinuous_finrank_homology C (N := 0) (fun n hn ↦ h₀ n hn.ne') (fun n ↦ ?_) n
  obtain rfl | hn := eq_or_ne n 0
  · have : Module.Finite A ((𝟭 (ModuleCat.{u} A)).obj M) := inferInstanceAs (Module.Finite A M)
    exact Module.Finite.equiv
      (HomologicalComplex.homologyFunctorSingleIso _ _ 0 |>.app M).symm.toLinearEquiv
  · have := ModuleCat.subsingleton_of_isZero
      ((HomologicalComplex.exactAt_single_obj (ComplexShape.up ℕ) 0 M n hn).isZero_homology)
    infer_instance

end MathlibExt.Algebra.Homology.FlatComplex
