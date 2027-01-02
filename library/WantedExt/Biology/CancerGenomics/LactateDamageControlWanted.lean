/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.LactateDamageControl
public import Domains.Biology.CancerGenomics.LactateDamageControlWeakSolutionEnergyBound
public import Domains.Biology.CancerGenomics.LactateDamageControlExistsUniqueWeakSolution

/-!
# Optimal chemotherapy and lactate-targeting controls for a brain tumour model

Cavalleri and Miranville's results on the lactate–damage tumour model of
`Domains.Biology.CancerGenomics.LactateDamageControl`: the state system is well posed, with an
energy estimate and Lipschitz dependence on the controls on bounded sets of controls
(Theorem 2.6); the damage stays strictly inside `(0, 1)` (Proposition 2.8); and the tracking cost
(1.4) has a minimizer over the admissible controls (Theorem 3.1).

The statements take controls whose lactate-targeting component `χ₂` is nonnegative (for the
optimal control problem, a nonnegative lower threshold `χ̲₂ ≥ 0`), and give the lactate bound
`σ ≤ M` with a constant `M` uniform over each bounded set of such controls; these hypotheses and
this bound are additions to the printed wording of the source, which the docstring of each
statement quotes. The energy estimate assumes a `C³` defining function of the domain.

## References

* G. Cavalleri, A. Miranville, "Optimal control on a brain tumor growth model with lactate
  metabolism, viscoelastic effects, and tissue damage", *Discrete Contin. Dyn. Syst. Ser. B* 32
  (2026), 219–245, <https://doi.org/10.3934/dcdsb.2025129>. Numbering follows the preprint
  arXiv:2503.17049v1: Definition 2.5, Theorem 2.6, Proposition 2.8 and Theorem 3.1.
-/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.LactateDamageControl
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.LactateDamageControlWanted

/-- **Existence of optimal chemotherapy and lactate-targeting controls** (Cavalleri and
Miranville, Theorem 3.1). Let the model `P` satisfy the hypotheses (H1)–(H9)
(`Model.Hypotheses`), the cost data `Cd` the hypotheses (H10)–(H12) (`CostData.Hypotheses`), and
the admissible-set data `Ad` the conditions `C_ad > 0`, thresholds in `L^∞(Q)` and `U_ad`
nonempty (`AdmissibleData.Hypotheses`), with the lower threshold `χ̲₂ ≥ 0` almost everywhere in
`Q`. Then there are an admissible control `χ ∈ U_ad` (`AdmissibleData.admissible`) and a weak
solution `s` for `χ` (`Model.IsWeakSolution`) such that `𝒥(s, χ) ≤ 𝒥(s', χ')` (`Model.cost`) for
every admissible control `χ'` and every weak solution `s'` for `χ'`.

The hypothesis `χ̲₂ ≥ 0` is added to the source's admissible set, where
"`χ̲₁, χ̄₁, χ̲₂, χ̄₂ ∈ L^∞(Q)` are given threshold functions such that `U_ad` is nonempty"
(Section 1).

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), 219–245, arXiv:2503.17049v1,
Theorem 3.1, with the problem (3.3) and the cost (1.4). -/
public theorem_wanted exists_optimal_control {d : ℕ} (P : Model d) (hP : P.Hypotheses)
    (Cd : CostData d) (hCd : Cd.Hypotheses P) (Ad : AdmissibleData d) (hAd : Ad.Hypotheses P)
    (hlo₂ : ∀ᵐ y ∂(volume.restrict (cylinder P.T P.dom.carrier)), 0 ≤ Ad.lo₂ y.1 y.2) :
    ∃ χ ∈ Ad.admissible P, ∃ s : State d, P.IsWeakSolution χ s ∧
      ∀ χ' ∈ Ad.admissible P, ∀ s' : State d, P.IsWeakSolution χ' s' →
        P.cost Cd s χ ≤ P.cost Cd s' χ'

end WantedExt.Biology.CancerGenomics.LactateDamageControlWanted
