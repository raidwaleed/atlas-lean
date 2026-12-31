/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal Interval

namespace WantedExt.Biology.KineticSlabChemotaxisWanted

/-- **Kinetic slab chemotaxis: uniform well-posedness.** Let $X=(0,\ell)$,
$V=(-1,1)$ and $Q=X\times V$, with $\ell>0$. Fix positive cutoffs
$\varepsilon^*,T^*$, nonnegative coefficients $\alpha,\beta,\gamma$, a diffusivity
$D>0$, and a tumbling rate satisfying $0<\sigma_{\min}\le\sigma\le\sigma_{\max}$
almost everywhere. Take velocity-independent initial data in $H^2(X)\times H^4(X)$
and endpoint data in $W^{2,\infty}(0,T^*;\mathbb R^2)$ for each field. Their
initial traces agree, and the initial time derivative of the chemoattractant
boundary data agrees with $D\,\partial_{xx}\bar c_0-\beta\bar c_0+\gamma\bar u_0$
at both endpoints.

There are $0<T\le T^*$ and $C>0$ such that, for every
$0<\varepsilon\le\varepsilon^*$, the kinetic chemotaxis system with the prescribed
inflow and Dirichlet traces has a unique solution with
$u^\varepsilon\in C^1([0,T];L^2(Q))$,
$v\,\partial_xu^\varepsilon\in C([0,T];L^2(Q))$, and
$c^\varepsilon\in H^2(0,T;L^2(X))\cap H^1(0,T;H^2(X))$.
Writing $\bar u^\varepsilon=\frac12\int_V u^\varepsilon\,dv$, the bounds are
$\sup_{0\le t\le T}\|u^\varepsilon(t)\|_{L^2(Q)}\le C$,
$\|u^\varepsilon-\bar u^\varepsilon\|_{L^2(0,T;L^2(Q))}\le C\varepsilon$, and
$\|u^\varepsilon-\bar g_u\|_{L^2(0,T;L^2(\Gamma^{out};|v|\,d\Gamma))}
\le C\sqrt{\varepsilon}$. The kinetic traces are the endpoint values of the
absolutely continuous spatial slices for almost every nonzero velocity.

Herbert Egger, Kathrin Hellmuth, Nora Philippi and Matthias Schlottbom,
“A kinetic chemotaxis model and its diffusion limit in slab geometry”,
arXiv:2408.17243v1 (2024), §2, Assumption 1 and Theorem 2(a)–(c). -/
theorem_wanted exists_uniform_time_unique_solution
    (ℓ α β γ D εStar TStar σmin σmax : ℝ)
    (σ u₀ c₀ : ℝ → ℝ) (gu gc : ℝ → ℝ × ℝ)
    (_hℓ : 0 < ℓ) (_hα : 0 ≤ α) (_hβ : 0 ≤ β) (_hγ : 0 ≤ γ)
    (_hD : 0 < D) (_hεStar : 0 < εStar) (_hTStar : 0 < TStar)
    (_hσmin : 0 < σmin) :
    let J := Icc 0 ℓ
    let JStar := Icc 0 TStar
    let μX : Measure ℝ := volume.restrict (Ioo 0 ℓ)
    let μV : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
    let μQ := μX.prod μV
    let μOut := μV.withDensity (fun v => ENNReal.ofReal |v|)
    let EX := Lp ℝ 2 μX
    let EQ := Lp ℝ 2 μQ
    let EOut := Lp ℝ 2 μOut
    let mean (f : EQ) (x : ℝ) : ℝ := (∫ v, f (x, v) ∂μV) / 2
    let affineValue (p : ℝ × ℝ) (x : ℝ) : ℝ := p.1 + (x / ℓ) * (p.2 - p.1)
    -- For nonzero v the opposite wall is the inflow wall for -v.
    let inflowWall (v : ℝ) : ℝ := if 0 < v then 0 else ℓ
    -- Successive one-dimensional Sobolev derivatives, with their trace representatives.
    let spaceData (k : ℕ) (f : ℝ → ℝ) : Prop :=
      ∃ z : ℕ → ℝ → ℝ, EqOn f (z 0) J ∧
        (∀ j ≤ k, MemLp (z j) 2 μX) ∧
        ∀ j < k, ∀ x ∈ J,
          z j x = z j 0 + (∫ y in (0 : ℝ)..x, z (j + 1) y)
    let boundaryData (g : ℝ → ℝ × ℝ) : Prop :=
      ContDiffOn ℝ 1 g JStar ∧
        ∃ L : ℝ≥0, LipschitzOnWith L (derivWithin g JStar) JStar
    let c₀xx := derivWithin (derivWithin c₀ J) J
    MemLp σ ∞ μX →
    (∀ᵐ x ∂μX, σmin ≤ σ x ∧ σ x ≤ σmax) →
    spaceData 2 u₀ → spaceData 4 c₀ →
    boundaryData gu → boundaryData gc →
    gu 0 = (u₀ 0, u₀ ℓ) →
    gc 0 = (c₀ 0, c₀ ℓ) →
    derivWithin gc JStar 0 =
      (D * c₀xx 0 - β * c₀ 0 + γ * u₀ 0,
       D * c₀xx ℓ - β * c₀ ℓ + γ * u₀ ℓ) →
    ∃ T ∈ Ioc 0 TStar, ∃ C : ℝ, 0 < C ∧ ∀ ε ∈ Ioc 0 εStar,
      let I := Icc 0 T
      let μt : Measure ℝ := volume.restrict (Ioo 0 T)
      -- The Bochner primitive fixes the continuous time representative.
      let timeH1 (f d : ℝ → EX) : Prop :=
        MemLp f 2 μt ∧ MemLp d 2 μt ∧
          ∀ t ∈ I, f t = f 0 + (∫ s in (0 : ℝ)..t, d s)
      -- Recover a spatial slice from its inflow trace and its weighted derivative.
      let slice (a : ℝ → EQ) (t v x : ℝ) : ℝ :=
        affineValue (gu t) (inflowWall v) +
          (∫ y in (inflowWall v)..x, (a t) (y, v) / v)
      let solution (u : ℝ → EQ) (c : ℝ → EX) (r : ℝ → EOut) : Prop :=
        ∃ ut a : ℝ → EQ, ∃ cx cxx ct cxt cxxt ctt : ℝ → EX,
          (∀ t ∈ I, HasDerivWithinAt u (ut t) I t) ∧
          ContinuousOn ut I ∧ ContinuousOn a I ∧
          timeH1 c ct ∧ timeH1 cx cxt ∧ timeH1 cxx cxxt ∧ timeH1 ct ctt ∧
          (∀ t ∈ I,
            (∀ᵐ q ∂μQ, (u t) q = slice a t q.2 q.1) ∧
            (∀ᵐ v ∂μOut, (r t) v =
              slice a t v (inflowWall (-v)) - affineValue (gu t) (inflowWall (-v)))) ∧
          (∀ t ∈ I,
            (∃ b : ℝ, ∀ᵐ x ∂μX,
              (cx t) x = b + (∫ y in (0 : ℝ)..x, (cxx t) y)) ∧
            (∀ᵐ x ∂μX,
              (c t) x = (gc t).1 + (∫ y in (0 : ℝ)..x, (cx t) y)) ∧
            (gc t).2 = (gc t).1 + (∫ y in (0 : ℝ)..ℓ, (cx t) y)) ∧
          (∀ᵐ q ∂μQ, (u 0) q = u₀ q.1) ∧
          (∀ᵐ x ∂μX, (c 0) x = c₀ x) ∧
          (∀ᵐ t ∂μt, ∀ᵐ q ∂μQ,
            ε ^ 2 * (ut t) q + ε * (a t) q + σ q.1 * ((u t) q - mean (u t) q.1) =
              ε * α * q.2 * (cx t) q.1 * mean (u t) q.1) ∧
          (∀ᵐ t ∂μt, ∀ᵐ x ∂μX,
            (ct t) x - D * (cxx t) x + β * (c t) x = γ * mean (u t) x)
      ∃ (u : ℝ → EQ) (c : ℝ → EX) (r : ℝ → EOut),
        solution u c r ∧
        (∀ (u' : ℝ → EQ) (c' : ℝ → EX) (r' : ℝ → EOut),
          solution u' c' r' → EqOn u' u I ∧ EqOn c' c I) ∧
        (∀ t ∈ I, ‖u t‖ ≤ C) ∧
        (∃ fluct : ℝ → EQ,
          (∀ᵐ t ∂μt, ∀ᵐ q ∂μQ, (fluct t) q = (u t) q - mean (u t) q.1) ∧
          MemLp fluct 2 μt ∧ eLpNorm fluct 2 μt ≤ ENNReal.ofReal (C * ε)) ∧
        MemLp r 2 μt ∧ eLpNorm r 2 μt ≤ ENNReal.ofReal (C * Real.sqrt ε)

end WantedExt.Biology.KineticSlabChemotaxisWanted
