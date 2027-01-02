/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffineCriticalKernelModels

/-!
# Critical-function subquotients as kernels

Let `P` be a commutative algebra over a commutative ring `k` and `I` an ideal of `P`. The
critical-function subquotient (elements `f` of `P` with `df ∈ I Ω`, modulo `I²`) is
`k`-linearly isomorphic to the kernel of the derivative `P/I² → Ω/IΩ`, through its literal
map to `P/I²`. Its zero-on-reduction part (such `f` that also lie in the radical of `I`) is
isomorphic, through the inclusion of numerators, to the kernel of the reduction map from the
critical-function subquotient to `P` modulo the radical of `I`.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.CriticalFunctionSheafModelsWanted

open MathlibExt.AlgebraicGeometry.AffineCriticalFunctions
open MathlibExt.AlgebraicGeometry.AffineCriticalKernelModels

/-- For a commutative algebra $P$ over a commutative ring $k$ and an ideal $I$ of $P$: a
$k$-linear isomorphism from the critical-function subquotient (elements $f$ of $P$ with
$df \in I\,\Omega_{P/k}$, modulo $I^2$) onto the kernel of the derivative
$P/I^2 \to \Omega_{P/k}/I\,\Omega_{P/k}$, sending every class to its image in $P/I^2$. -/
public def criticalKernelEquivalence (k P : Type) [CommRing k] [CommRing P]
    [Algebra k P] (I : Ideal P) :
    {e : localCriticalModule k P I ≃ₗ[k] CriticalKernel (k := k) I //
      ∀ a, (e a).val = criticalInclusion I a} :=
  have mem : ∀ a, criticalInclusion I a ∈ CriticalKernel (k := k) I := by
    intro a
    induction a using Submodule.Quotient.induction_on with
    | H f =>
      rw [LinearMap.mem_ker]
      change ((idealDifferentials k P I).restrictScalars k).mkQ
        (KaehlerDifferential.D k P (f : P)) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact f.2
  have inj : Function.Injective (criticalInclusion (k := k) I) := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun a ha => ?_)
    induction a using Submodule.Quotient.induction_on with
    | H f =>
      change ((I ^ 2).restrictScalars k).mkQ (f : P) = 0 at ha
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at ha
      exact (Submodule.Quotient.mk_eq_zero _).mpr ha
  have surj : Function.Surjective
      (LinearMap.codRestrict (CriticalKernel (k := k) I) (criticalInclusion I) mem) := by
    rintro ⟨x, hx⟩
    induction x using Submodule.Quotient.induction_on with
    | H f =>
      rw [LinearMap.mem_ker] at hx
      change ((idealDifferentials k P I).restrictScalars k).mkQ
        (KaehlerDifferential.D k P f) = 0 at hx
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      exact ⟨Submodule.Quotient.mk ⟨f, hx⟩,
        Subtype.ext (by rw [LinearMap.codRestrict_apply]; rfl)⟩
  ⟨LinearEquiv.ofBijective
      (LinearMap.codRestrict (CriticalKernel (k := k) I) (criticalInclusion I) mem)
      ⟨fun a b hab => inj (congrArg Subtype.val hab), surj⟩,
    fun _ => rfl⟩

/-- For a commutative algebra $P$ over a commutative ring $k$ and an ideal $I$ of $P$: a
$k$-linear isomorphism from the zero-on-reduction critical-function subquotient (elements $f$
of the radical of $I$ with $df \in I\,\Omega_{P/k}$, modulo $I^2$) onto the kernel of the
reduction map from the critical-function subquotient to $P$ modulo the radical of $I$, sending
the class of every such $f$ to its class in the critical-function subquotient. -/
public def zeroCriticalKernelEquivalence (k P : Type) [CommRing k] [CommRing P]
    [Algebra k P] (I : Ideal P) :
    {e : localZeroCriticalModule k P I ≃ₗ[k] ZeroCriticalKernel (k := k) I //
      ∀ (f : P) (hd : KaehlerDifferential.D k P f ∈ idealDifferentials k P I)
        (hr : f ∈ I.radical),
        (e (criticalClass I f hd hr)).val = (squareDenominator k P I).mkQ ⟨f, hd⟩} :=
  have le : zeroCriticalFunctions k P I ≤ criticalFunctions k P I :=
    fun _ h => (Submodule.mem_inf.mp h).1
  have hmap : zeroSquareDenominator k P I ≤
      (squareDenominator k P I).comap (Submodule.inclusion le) := fun _ hf => hf
  have mem : ∀ a, Submodule.mapQ (zeroSquareDenominator k P I) (squareDenominator k P I)
      (Submodule.inclusion le) hmap a ∈ ZeroCriticalKernel (k := k) I := by
    intro a
    induction a using Submodule.Quotient.induction_on with
    | H f =>
      rw [LinearMap.mem_ker]
      change (I.radical.restrictScalars k).mkQ (f : P) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact (Submodule.mem_inf.mp f.2).2
  have inj : Function.Injective (Submodule.mapQ (zeroSquareDenominator k P I)
      (squareDenominator k P I) (Submodule.inclusion le) hmap) := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun a ha => ?_)
    induction a using Submodule.Quotient.induction_on with
    | H f =>
      change (Submodule.Quotient.mk (Submodule.inclusion le f) :
        localCriticalModule k P I) = 0 at ha
      rw [Submodule.Quotient.mk_eq_zero] at ha
      exact (Submodule.Quotient.mk_eq_zero _).mpr ha
  have surj : Function.Surjective (LinearMap.codRestrict (ZeroCriticalKernel (k := k) I)
      (Submodule.mapQ (zeroSquareDenominator k P I) (squareDenominator k P I)
        (Submodule.inclusion le) hmap) mem) := by
    rintro ⟨x, hx⟩
    induction x using Submodule.Quotient.induction_on with
    | H g =>
      rw [LinearMap.mem_ker] at hx
      change (I.radical.restrictScalars k).mkQ (g : P) = 0 at hx
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      exact ⟨Submodule.Quotient.mk ⟨(g : P), Submodule.mem_inf.mpr ⟨g.2, hx⟩⟩,
        Subtype.ext (by rw [LinearMap.codRestrict_apply]; rfl)⟩
  ⟨LinearEquiv.ofBijective (LinearMap.codRestrict (ZeroCriticalKernel (k := k) I)
      (Submodule.mapQ (zeroSquareDenominator k P I) (squareDenominator k P I)
        (Submodule.inclusion le) hmap) mem)
      ⟨fun a b hab => inj (congrArg Subtype.val hab), surj⟩,
    fun _ _ _ => rfl⟩

end WantedExt.AlgebraicGeometry.CriticalFunctionSheafModelsWanted
