/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Kernel.Invariance

/-! # Invariant probability measures for a transition with a fresh coordinate -/

namespace MathlibExt

open MeasureTheory ProbabilityTheory Set

/-- Let `π` be a probability measure on `S` and `g : A × S → A` measurable. The Markov
kernel `P` draws `s` from `π` before forming `g (a, s)`. In contrast, `Q` uses the current
pair `x` to form `g x` and then draws the new second coordinate from `π` independently of
`x`. These are one-step laws on all measurable sets, with no hypothesis on a past history.
The Markov assumptions specify the transition kernels, though their normalization also
follows from the two formulas on the whole space. The one-step product law for `Q` follows
by integrating vertical sections of any measurable set, without extending from rectangles.

Taking the product with `π` bijects the probability measures invariant under one application
of `P` with those invariant under one application of `Q`. Every such law for `Q` is the
product of its first marginal, which is invariant for `P`, and `π`. Thus either both kernels
have an invariant probability measure or neither does. -/
public theorem invariant_fresh_coordinate_bij {A S : Type*} [MeasurableSpace A] [MeasurableSpace S]
    (π : Measure S) [IsProbabilityMeasure π] (g : A × S → A)
    (P : Kernel A A) (Q : Kernel (A × S) (A × S)) [_hP : IsMarkovKernel P]
    [_hQ : IsMarkovKernel Q] (hg : Measurable g)
    (hP : ∀ a D, MeasurableSet D → P a D = π {s | g (a, s) ∈ D})
    (hQ : ∀ x B, MeasurableSet B → Q x B = π {j | (g x, j) ∈ B}) :
    let U := {ν : Measure A | IsProbabilityMeasure ν ∧ P.Invariant ν}
    let V := {μ : Measure (A × S) | IsProbabilityMeasure μ ∧ Q.Invariant μ}
    BijOn (fun ν => ν.prod π) U V ∧ ∀ μ ∈ V, μ.map Prod.fst ∈ U ∧ μ = (μ.map Prod.fst).prod π := by
  intro U V
  have refresh (μ : Measure (A × S)) : μ.bind Q = (μ.map g).prod π := by
    ext B hB
    rw [Measure.bind_apply hB Q.aemeasurable, Measure.prod_apply hB,
      lintegral_map (measurable_measure_prodMk_left hB) hg]
    exact lintegral_congr fun x => hQ x B hB
  have update (ν : Measure A) : (ν.prod π).map g = ν.bind P := by
    ext D hD
    rw [Measure.map_apply hg hD, Measure.prod_apply (hg hD), Measure.bind_apply hD P.aemeasurable]
    exact lintegral_congr fun a => (hP a D hD).symm
  have lift : MapsTo (fun ν => ν.prod π) U V := by
    rintro ν ⟨hν, hfix⟩
    refine ⟨inferInstance, ?_⟩
    rw [Kernel.Invariant, refresh, update, hfix.def]
  have recover : ∀ μ ∈ V, μ.map Prod.fst ∈ U ∧ μ = (μ.map Prod.fst).prod π := by
    rintro μ ⟨hμ, hfix⟩
    have h : μ = (μ.map g).prod π := hfix.def.symm.trans (refresh μ)
    have marginal : μ.map Prod.fst = μ.map g :=
      (congrArg (Measure.map Prod.fst) h).trans measurePreserving_fst.map_eq
    have factor : μ = (μ.map Prod.fst).prod π := by rw [marginal, ← h]
    refine ⟨⟨(Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr hμ, ?_⟩, factor⟩
    rw [Kernel.Invariant, ← update, ← factor, ← marginal]
  have inv : InvOn (fun μ => μ.map Prod.fst) (fun ν => ν.prod π) U V :=
    ⟨fun _ _ => measurePreserving_fst.map_eq, fun μ hμ => (recover μ hμ).2.symm⟩
  exact ⟨inv.bijOn lift (fun μ hμ => (recover μ hμ).1), recover⟩

end MathlibExt
