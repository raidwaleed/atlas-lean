/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

public section

universe u v w

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {ι : Type w} {c : ComplexShape ι}
variable {A B : HomologicalComplex C c}

/-- The cycles of the actual complex kernel map to the kernel of the cycles map. -/
noncomputable def kernelCyclesToCyclesKernel (d : A ⟶ B) (n : ι) :
    (kernel d).cycles n ⟶ kernel (cyclesMap d n) :=
  kernel.lift (cyclesMap d n) (cyclesMap (kernel.ι d) n) (by
    rw [← cyclesMap_comp, kernel.condition, cyclesMap_zero])

/-- The forward kernel lift has the original cycles of the kernel inclusion
as its composite with the target kernel inclusion. -/
theorem kernelCyclesToCyclesKernel_i (d : A ⟶ B) (n : ι) :
    kernelCyclesToCyclesKernel d n ≫ kernel.ι (cyclesMap d n) =
      cyclesMap (kernel.ι d) n := by
  simp [kernelCyclesToCyclesKernel]

/-- Construct the inverse chart through the actual evaluation kernel and then
its cycle kernel, with no preservation assumption on the cycles functor. -/
noncomputable def cyclesKernelToKernelCycles (d : A ⟶ B) (n : ι) :
    kernel (cyclesMap d n) ⟶ (kernel d).cycles n := by
  classical
  let e : (kernel d).X n ≅ kernel (d.f n) := PreservesKernel.iso (eval C c n) d
  let u : kernel (cyclesMap d n) ⟶ A.X n :=
    kernel.ι (cyclesMap d n) ≫ A.iCycles n
  have hu : u ≫ d.f n = 0 := by
    dsimp only [u]
    rw [Category.assoc, ← cyclesMap_i d n, ← Category.assoc,
      kernel.condition, zero_comp]
  let t : kernel (cyclesMap d n) ⟶ (kernel d).X n :=
    kernel.lift (d.f n) u hu ≫ e.inv
  have ht : t ≫ (kernel.ι d).f n = u := by
    have hι : e.inv ≫ (kernel.ι d).f n = kernel.ι (d.f n) :=
      PreservesKernel.iso_inv_ι (eval C c n) d
    dsimp only [t]
    rw [Category.assoc, hι, kernel.lift_ι]
  have hz : t ≫ (kernel d).d n (c.next n) = 0 := by
    apply (cancel_mono ((kernel.ι d).f (c.next n))).1
    rw [zero_comp]
    calc
      (t ≫ (kernel d).d n (c.next n)) ≫ (kernel.ι d).f (c.next n) =
          t ≫ ((kernel d).d n (c.next n) ≫ (kernel.ι d).f (c.next n)) :=
        Category.assoc _ _ _
      _ = t ≫ ((kernel.ι d).f n ≫ A.d n (c.next n)) := by
        rw [← (kernel.ι d).comm n (c.next n)]
      _ = u ≫ A.d n (c.next n) := by rw [← Category.assoc, ht]
      _ = 0 := by
        dsimp only [u]
        rw [Category.assoc, A.iCycles_d n (c.next n), comp_zero]
  exact (kernel d).liftCycles (i := n) t (c.next n) rfl hz

/-- The reverse chart has the original kernel-cycle inclusion as its composite
with the two actual inclusions into the original term. -/
theorem cyclesKernelToKernelCycles_i (d : A ⟶ B) (n : ι) :
    cyclesKernelToKernelCycles d n ≫ (kernel d).iCycles n ≫ (kernel.ι d).f n =
      kernel.ι (cyclesMap d n) ≫ A.iCycles n := by
  have hι : (PreservesKernel.iso (eval C c n) d).inv ≫ (kernel.ι d).f n =
      kernel.ι (d.f n) :=
    PreservesKernel.iso_inv_ι (eval C c n) d
  dsimp only [cyclesKernelToKernelCycles]
  rw [← Category.assoc, liftCycles_i, Category.assoc, hι, kernel.lift_ι]

/-- The actual cycles of a complex kernel are canonically isomorphic to the
kernel of the actual cycles map. Both arrows are constructed kernel lifts. -/
noncomputable def cyclesKernelIso (d : A ⟶ B) (n : ι) :
    (kernel d).cycles n ≅ kernel (cyclesMap d n) where
  hom := kernelCyclesToCyclesKernel d n
  inv := cyclesKernelToKernelCycles d n
  hom_inv_id := by
    apply (cancel_mono ((kernel d).iCycles n ≫ (kernel.ι d).f n)).1
    calc
      (kernelCyclesToCyclesKernel d n ≫ cyclesKernelToKernelCycles d n) ≫
          ((kernel d).iCycles n ≫ (kernel.ι d).f n) =
        kernelCyclesToCyclesKernel d n ≫
          (cyclesKernelToKernelCycles d n ≫ (kernel d).iCycles n ≫
            (kernel.ι d).f n) := by simp only [Category.assoc]
      _ = kernelCyclesToCyclesKernel d n ≫
          (kernel.ι (cyclesMap d n) ≫ A.iCycles n) := by
        rw [cyclesKernelToKernelCycles_i]
      _ = (kernelCyclesToCyclesKernel d n ≫ kernel.ι (cyclesMap d n)) ≫
          A.iCycles n := by rw [Category.assoc]
      _ = cyclesMap (kernel.ι d) n ≫ A.iCycles n := by
        rw [kernelCyclesToCyclesKernel_i]
      _ = (kernel d).iCycles n ≫ (kernel.ι d).f n := cyclesMap_i (kernel.ι d) n
      _ = 𝟙 ((kernel d).cycles n) ≫
          ((kernel d).iCycles n ≫ (kernel.ι d).f n) := by rw [Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (kernel.ι (cyclesMap d n) ≫ A.iCycles n)).1
    calc
      (cyclesKernelToKernelCycles d n ≫ kernelCyclesToCyclesKernel d n) ≫
          (kernel.ι (cyclesMap d n) ≫ A.iCycles n) =
        cyclesKernelToKernelCycles d n ≫
          ((kernelCyclesToCyclesKernel d n ≫ kernel.ι (cyclesMap d n)) ≫
            A.iCycles n) := by simp only [Category.assoc]
      _ = cyclesKernelToKernelCycles d n ≫
          (cyclesMap (kernel.ι d) n ≫ A.iCycles n) := by
        rw [kernelCyclesToCyclesKernel_i]
      _ = cyclesKernelToKernelCycles d n ≫
          ((kernel d).iCycles n ≫ (kernel.ι d).f n) := by
        rw [cyclesMap_i]
      _ = kernel.ι (cyclesMap d n) ≫ A.iCycles n :=
        cyclesKernelToKernelCycles_i d n
      _ = 𝟙 (kernel (cyclesMap d n)) ≫
          (kernel.ι (cyclesMap d n) ≫ A.iCycles n) := by rw [Category.id_comp]

/-- The canonical chart retains the original cycles of the kernel inclusion. -/
theorem cyclesKernelIso_hom_i (d : A ⟶ B) (n : ι) :
    (cyclesKernelIso d n).hom ≫ kernel.ι (cyclesMap d n) =
      cyclesMap (kernel.ι d) n := by
  exact kernelCyclesToCyclesKernel_i d n

/-- The inverse canonical chart retains the original term inclusion. -/
theorem cyclesKernelIso_inv_i (d : A ⟶ B) (n : ι) :
    (cyclesKernelIso d n).inv ≫ (kernel d).iCycles n ≫ (kernel.ι d).f n =
      kernel.ι (cyclesMap d n) ≫ A.iCycles n := by
  exact cyclesKernelToKernelCycles_i d n

end HomologicalComplex
