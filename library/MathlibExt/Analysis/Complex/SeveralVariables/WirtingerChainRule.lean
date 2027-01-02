/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Physlib.Mathematics.Calculus.Wirtinger.Coordinate

/-!
# The Wirtinger chain rule in several complex variables

Let `U ⊆ ℂⁿ` and `V ⊆ ℂᵐ` be open and let `f : U → V` and `g : V → ℂ` be real differentiable. Each
Wirtinger derivative of `g ∘ f` in an input coordinate is a sum over the `m` components of `f`. Each
component contributes two terms, one for its value and one for its complex conjugate.

The proof writes the real derivative of `g` at a point, a real-linear map on `ℂᵐ`, as the sum over
`k` of `∂_k g · w_k` and `∂̄_k g · w̄_k`.

## References

* J. Lebl, *Tasty Bits of Several Complex Variables*, version 4.5, §1.3, Proposition 1.3.1 (not
  read; unverified).
-/

public section

namespace Physlib.Wirtinger

-- A real-linear map `L` on `ℂᵐ` in terms of its two Wirtinger parts in each coordinate.
private lemma apply_eq_sum_wirtinger {m : ℕ} (L : (Fin m → ℂ) →L[ℝ] ℂ) (w : Fin m → ℂ) :
    L w = ∑ k, ((1 / 2 : ℂ) * (L (Pi.single k 1) - Complex.I * L (Pi.single k Complex.I)) * w k +
      (1 / 2 : ℂ) * (L (Pi.single k 1) + Complex.I * L (Pi.single k Complex.I)) * star (w k)) := by
  conv_lhs => rw [← Finset.univ_sum_single w, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hw : (Pi.single k (w k) : Fin m → ℂ) =
      (w k).re • (Pi.single k 1 : Fin m → ℂ) + (w k).im • (Pi.single k Complex.I : Fin m → ℂ) := by
    rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add, Complex.real_smul, Complex.real_smul,
      mul_one, Complex.re_add_im]
  have hs : star (w k) = (w k).re - (w k).im * Complex.I := by
    apply Complex.ext <;> simp
  rw [hw, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, hs]
  conv_rhs => rw [← Complex.re_add_im (w k)]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  linear_combination ((w k).im * L (Pi.single k Complex.I)) * Complex.I_mul_I

/-- **Wirtinger chain rule.** Let $U \subseteq \mathbb C^n$ and $V \subseteq \mathbb C^m$ be open,
and let $f : U \to V$ and $g : V \to \mathbb C$ be real differentiable. At every $z \in U$ and
for each input coordinate $\ell$, both $D = (\partial_{x_\ell} - i \partial_{y_\ell})/2$ and
$D = (\partial_{x_\ell} + i \partial_{y_\ell})/2$ satisfy
$$D(g \circ f)(z) = \sum_{k=1}^m \left((\partial_{w_k} g)(f(z)) D f_k(z) +
  (\partial_{\bar w_k} g)(f(z)) D \overline{f_k}(z)\right).$$
The outer derivatives use the minus and plus signs, respectively. In the second term $D$
acts on the function $u \mapsto \overline{f_k(u)}$.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (v4.5, §1.3, Proposition 1.3.1,
(1.4) and proof, pp. 28–29)][lebl2026scv] (not read; unverified). -/
theorem dWirtingerCoord_comp_pi {n m : ℕ} {U : Set (Fin n → ℂ)} {V : Set (Fin m → ℂ)}
    {f : (Fin n → ℂ) → Fin m → ℂ} {g : (Fin m → ℂ) → ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hmap : Set.MapsTo f U V)
    (hf : DifferentiableOn ℝ f U) (hg : DifferentiableOn ℝ g V)
    {z : Fin n → ℂ} (hz : z ∈ U) (ℓ : Fin n) :
    dWirtingerCoord (g ∘ f) ℓ z =
      ∑ k : Fin m, (dWirtingerCoord g k (f z) * dWirtingerCoord (fun u => f u k) ℓ z +
        dWirtingerAntiCoord g k (f z) * dWirtingerCoord (fun u => star (f u k)) ℓ z) ∧
    dWirtingerAntiCoord (g ∘ f) ℓ z =
      ∑ k : Fin m, (dWirtingerCoord g k (f z) * dWirtingerAntiCoord (fun u => f u k) ℓ z +
        dWirtingerAntiCoord g k (f z) * dWirtingerAntiCoord (fun u => star (f u k)) ℓ z) := by
  have hfz := hf.differentiableAt (hU.mem_nhds hz)
  have hgz := hg.differentiableAt (hV.mem_nhds (hmap hz))
  have hchain (v : Fin n → ℂ) : fderiv ℝ (g ∘ f) z v =
      ∑ k, (dWirtingerCoord g k (f z) * fderiv ℝ (fun u => f u k) z v +
        dWirtingerAntiCoord g k (f z) * fderiv ℝ (fun u => star (f u k)) z v) := by
    rw [fderiv_comp z hgz hfz, ContinuousLinearMap.comp_apply, apply_eq_sum_wirtinger]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := hasFDerivAt_pi'.1 hfz.hasFDerivAt k
    rw [dWirtingerCoord_apply, dWirtingerAntiCoord_apply, hk.fderiv, hk.star.fderiv]
    rfl
  simp only [dWirtingerCoord_apply (f := g ∘ f), dWirtingerAntiCoord_apply (f := g ∘ f), hchain]
  simp only [dWirtingerCoord_apply (f := fun u => f u _),
    dWirtingerAntiCoord_apply (f := fun u => f u _),
    dWirtingerCoord_apply (f := fun u => star (f u _)),
    dWirtingerAntiCoord_apply (f := fun u => star (f u _))]
  constructor
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

end Physlib.Wirtinger
