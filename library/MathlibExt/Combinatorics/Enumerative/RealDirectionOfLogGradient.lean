/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Span.Defs
public import MathlibExt.AlgebraicGeometry.TangentSpace

/-!
# Real direction of the logarithmic gradient

Let `H` be a polynomial in `n` variables with real coefficients, and let `w` be a vector of nonzero
complex numbers at which the gradient `g` of `H` does not vanish. The complex tangent space `K` to
the level `H = H(w)` at `w` is the kernel of the surjective map `φ z = ∑ j, g j * z j` from `ℂⁿ` to
`ℂ`, and `φ` maps the vector `(i t_j w_j)_j` with real `t` to `i ∑ j, t j * (w j * g j)`. If two of
the numbers `w j * g j` are linearly independent over `ℝ`, then these images fill `ℂ`, and so `K`
and the vectors `(i t_j w_j)_j` span `ℂⁿ` over `ℝ`. If they do not span `ℂⁿ`, then all numbers `w j
* g j` are therefore real multiples of one of them that is not zero.

The theorem assumes `n ≥ 1` and `H(w) = 0`. The first follows from `g ≠ 0`; the second identifies
the level as the zero set, but the argument uses only the differential at `w`.
-/

namespace MvPolynomial

/-- **Real direction of the logarithmic gradient.** Let $H$ have real coefficients in
$n \ge 1$ variables. At a zero $w \in \mathbb C^n$ with all coordinates nonzero, suppose
$\nabla H(w) \ne 0$. Let $K$ be the complex tangent space to $H = 0$ at $w$ and let $L$
consist of the vectors $(i t_j w_j)_j$ for $t \in \mathbb R^n$. If the real span of
$K \cup L$ is a proper subspace of $\mathbb C^n$, there are a nonzero complex number
$\gamma$ and a real vector $v \in \mathbb R^n$ with $w_j \partial_j H(w) = \gamma v_j$
for every $j$.

Source: The linear algebra step in [R. Pemantle, M. C. Wilson and S. Melczer,
*Analytic Combinatorics in Several Variables* (expanded second edition, §6.4, p. 175 and
proof of Theorem 6.44(b), pp. 176–177)][pemantle2024acsv]. The authors use minimality to
obtain the failure of the two tangent spaces to span; here it is a hypothesis. -/
public theorem exists_real_direction_of_log_gradient :
    ∀ n : ℕ, 1 ≤ n → ∀ (H : MvPolynomial (Fin n) ℝ) (w : Fin n → ℂ),
      let F := H.map (algebraMap ℝ ℂ)
      let g := fun j => eval w (pderiv j F)
      let K : Set (Fin n → ℂ) := tangentSpacePoly F w
      let L := Set.range fun (t : Fin n → ℝ) (j : Fin n) => Complex.I * (t j : ℂ) * w j
      (∀ j, w j ≠ 0) → eval w F = 0 → g ≠ 0 → Submodule.span ℝ (K ∪ L) ≠ ⊤ →
        ∃ γ : ℂ, γ ≠ 0 ∧ ∃ v : Fin n → ℝ, ∀ j, w j * g j = γ * (v j : ℂ) := by
  intro n _ H w F g K L hw _ hg hspan
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hg
  have hγ : w k * g k ≠ 0 := mul_ne_zero (hw k) hk
  refine ⟨w k * g k, hγ, fun j => (w j * g j / (w k * g k)).re, fun j => ?_⟩
  suffices h : (w j * g j / (w k * g k)).im = 0 by
    rw [← Complex.ext (z := w j * g j / (w k * g k)) (Complex.ofReal_re _).symm
      (by rw [h, Complex.ofReal_im]), mul_div_cancel₀ _ hγ]
  by_contra him
  refine hspan (eq_top_iff.2 fun z _ => ?_)
  -- `c` is the image of `z`, divided by `i * (w k * g k)`.
  obtain ⟨c, hc⟩ : ∃ c, c = (∑ l, g l * z l) / (Complex.I * (w k * g k)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = w j * g j / (w k * g k) := ⟨_, rfl⟩
  rw [← hq] at him
  let t : Fin n → ℝ := Pi.single k (c.re - c.im / q.im * q.re) + Pi.single j (c.im / q.im)
  have hL : (fun l => Complex.I * (t l : ℂ) * w l) ∈ L := ⟨t, rfl⟩
  have hsum : ∑ l, g l * (Complex.I * (t l : ℂ) * w l) = ∑ l, g l * z l := by
    have h₁ : ∑ l, g l * (Complex.I * (t l : ℂ) * w l) =
        Complex.I * (((c.re - c.im / q.im * q.re : ℝ) : ℂ) * (w k * g k) +
          ((c.im / q.im : ℝ) : ℂ) * (w j * g j)) := by
      have h₂ (a : ℝ) (i : Fin n) :
          ∑ l, g l * (Complex.I * ((Pi.single i a : Fin n → ℝ) l : ℂ) * w l) =
            Complex.I * ((a : ℂ) * (w i * g i)) := by
        rw [Finset.sum_eq_single i]
        · rw [Pi.single_eq_same]
          ring
        · intro l _ hl
          simp [Pi.single_eq_of_ne hl]
        · simp
      rw [mul_add, ← h₂, ← h₂, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [t, Pi.add_apply]
      push_cast
      ring
    have h₃ : ((c.re - c.im / q.im * q.re : ℝ) : ℂ) + ((c.im / q.im : ℝ) : ℂ) * q = c := by
      refine Complex.ext ?_ ?_
      · simp
      · simp [div_mul_cancel₀ _ him]
    have h₄ : w j * g j = q * (w k * g k) := by rw [hq, div_mul_cancel₀ _ hγ]
    rw [h₁, h₄, ← mul_assoc _ q, ← add_mul, h₃, hc, ← mul_assoc, mul_comm Complex.I, mul_assoc,
      div_mul_cancel₀ _ (mul_ne_zero Complex.I_ne_zero hγ)]
  have hK : (fun l => z l - Complex.I * (t l : ℂ) * w l) ∈ K := by
    change ∑ l, g l * (z l - Complex.I * (t l : ℂ) * w l) = 0
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hsum, sub_self]
  have := Submodule.add_mem _ (Submodule.subset_span (R := ℝ) (Set.mem_union_left L hK))
    (Submodule.subset_span (Set.mem_union_right K hL))
  convert this using 1
  funext l
  simp

end MvPolynomial
