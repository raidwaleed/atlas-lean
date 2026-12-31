/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# A composition product pushed forward along a map of its first coordinate

Let $\mu$ be an s-finite measure on $X$, let $\kappa$ be an s-finite kernel from $Y$ to $Z$ and let
$f : X \to Y$ be measurable. The following measure identity holds; when $\mu$ is a probability
measure and $\kappa$ is a Markov kernel, it says that drawing $x$ from $\mu$ and then $z$ from
$\kappa(f(x))$, and recording $(f(x),z)$, gives the same law as drawing $y$ from $f_*\mu$ and then
$z$ from $\kappa(y)$:
$$
(f \times \mathrm{id})_*(\mu \otimes (\kappa \circ f)) = f_*\mu \otimes \kappa,
$$
where $\kappa \circ f$ is the kernel $x \mapsto \kappa(f(x))$ from $X$ to $Z$.

* `MeasureTheory.Measure.map_prodMap_compProd_comap`: this identity.
* `MeasureTheory.Measure.map_prodMap_compProd_of_leftInverse`: for a measurable $f$ with a
  measurable left inverse $g$ and an s-finite kernel $\kappa$ from $X$,
  $(f \times \mathrm{id})_*(\mu \otimes \kappa) = f_*\mu \otimes (\kappa \circ g)$; for example
  for $f = g$ the swap of a product.

Mathlib's `MeasureTheory.Measure.compProd_map` treats a map of the second coordinate.
-/

@[expose] public section

open ProbabilityTheory

namespace MeasureTheory.Measure

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- **For an s-finite measure $\mu$ on $X$, an s-finite kernel $\kappa$ from $Y$ to $Z$ and a
measurable map $f : X \to Y$, the image of the composition product $\mu \otimes (\kappa \circ f)$
under $(x, z) \mapsto (f(x), z)$ is $f_*\mu \otimes \kappa$.** Here $\kappa \circ f$ is the kernel
$x \mapsto \kappa(f(x))$ from $X$ to $Z$ and $f_*\mu$ the image of $\mu$ under $f$.

Source: derived here. -/
theorem map_prodMap_compProd_comap (μ : Measure X) [SFinite μ] {f : X → Y} (hf : Measurable f)
    (κ : Kernel Y Z) [IsSFiniteKernel κ] :
    (μ ⊗ₘ κ.comap f hf).map (Prod.map f id) = μ.map f ⊗ₘ κ := by
  rw [compProd_eq_comp_prod, compProd_eq_comp_prod,
    map_comp _ _ (hf.prodMap measurable_id), ← Kernel.map_prod_eq _ _ hf, Kernel.id_map hf,
    ← deterministic_comp_eq_map hf, comp_assoc, Kernel.comp_deterministic_eq_comap,
    Kernel.comap_prod, Kernel.id_comap]

/-- **For an s-finite measure $\mu$ on $X$, an s-finite kernel $\kappa$ from $X$ to $Z$ and
measurable maps $f : X \to Y$ and $g : Y \to X$ with $g(f(x)) = x$ for every $x$, the image of the
composition product $\mu \otimes \kappa$ under $(x, z) \mapsto (f(x), z)$ is
$f_*\mu \otimes (\kappa \circ g)$.** Here $\kappa \circ g$ is the kernel $y \mapsto \kappa(g(y))$
from $Y$ to $Z$ and $f_*\mu$ the image of $\mu$ under $f$.

Source: derived here. -/
theorem map_prodMap_compProd_of_leftInverse (μ : Measure X) [SFinite μ] {f : X → Y} {g : Y → X}
    (hf : Measurable f) (hg : Measurable g) (hgf : Function.LeftInverse g f) (κ : Kernel X Z)
    [IsSFiniteKernel κ] :
    (μ ⊗ₘ κ).map (Prod.map f id) = μ.map f ⊗ₘ κ.comap g hg := by
  have h : (κ.comap g hg).comap f hf = κ := by
    ext x : 1
    simp [Kernel.comap_apply, hgf x]
  conv_lhs => rw [← h]
  exact map_prodMap_compProd_comap μ hf _

end MeasureTheory.Measure
