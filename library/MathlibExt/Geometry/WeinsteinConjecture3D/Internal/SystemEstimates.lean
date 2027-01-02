/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.PointEstimates

/-!
# Differential inequalities for the second-order system

Lower bounds for the sums of second derivatives of `|u|²`, `|w|²`, `∑ |P j u|²` and `∑ |P' j w|²`
for a system as in `EstSystem`.
-/

@[expose] public section

open Bundle Filter Module Set VectorField
open scoped Manifold ContDiff Topology Bundle ComplexConjugate

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

open MathlibExt.Geometry.WeinsteinConjecture3DWanted.Geometry.WeinsteinConjecture3DProblem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Fin 3 → SmoothVectorField I (M := M)} {r B : ℝ} {V : Set M} {A A' : Fin 3 → Sm I M}
  {u w : Sm I M}

omit [IsManifold I ∞ M] in
/- The real part of `z̄ y` is at least `-|z| |y|`. -/
private theorem re_conj_mul_ge (z y : ℂ) : -(‖z‖ * ‖y‖) ≤ (conj z * y).re := by
  have h := Complex.abs_re_le_norm (conj z * y)
  rw [norm_mul, Complex.norm_conj] at h
  exact (abs_le.1 h).1

/- The real part of the Bochner formula at a point, for real connection coefficients. -/
theorem re_Lap_Nm (hA : ∀ j, Sm.conj (A j) = A j) (f : Sm I M) (x : M) :
    ((Lap X (Nm f)).1 x).re = 2 * n1 X A f x ^ 2 +
      2 * (conj (f.1 x) * (PLap X A f).1 x).re := by
  rw [Lap_Nm hA, n1_sq]
  have h2 : (2 : Sm I M).1 x = 2 := rfl
  simp only [Sm.add_apply, Sm.mul_apply, Sm.sum_apply, Sm.conj_apply, h2, Nm_apply]
  rw [← Complex.ofReal_sum]
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/- For real connection coefficients, the derivative of `|f|²` along `X j` is at most `2 |f|` times
the norm of the first covariant derivatives of `f`, in absolute value. -/
theorem norm_der_Nm_le (hA : ∀ j, Sm.conj (A j) = A j) (j : Fin 3) (f : Sm I M) (x : M) :
    ‖(der (X j) (Nm f)).1 x‖ ≤ 2 * ‖f.1 x‖ * n1 X A f x := by
  rw [der_Nm hA]
  simp only [Sm.add_apply, Sm.mul_apply, Sm.conj_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
  nlinarith [norm_Pd_le (X := X) (A := A) j f x, norm_nonneg (f.1 x)]

namespace EstSystem

/- The rough Laplacian of `u` differs from `-r (1 - |u|² - |w|²) u` by terms of order at most
one. -/
theorem norm_PLap_u (h : EstSystem X r B V A A' u w) {x : M} (hx : x ∈ V) :
    ‖(PLap X A u).1 x + r * (1 - ‖u.1 x‖ ^ 2 - ‖w.1 x‖ ^ 2) * u.1 x‖ ≤
      3 * B * (n1 X A u x + n1 X A' w x) + B * (‖u.1 x‖ + ‖w.1 x‖) := by
  obtain ⟨e₁, e₂, e₃, e₄, h₁, h₂, h₃, h₄, -, -, -, -, heq⟩ := h.eq_u
  have := norm_lower_le (X := X) (A := A) (A' := A') (u := u) (w := w) (x := x)
    (fun k ↦ h₁ k x) (fun k ↦ h₂ k x) (h₃ x) (h₄ x)
  refine le_of_eq_of_le ?_ this
  congr 1
  rw [heq x hx, Sm.add_apply, Sm.mul_apply, Sm.mul_apply, Sm.sub_apply, Sm.sub_apply, Nm_apply,
    Nm_apply, Sm.const_apply, Sm.one_apply]
  push_cast
  ring

/- First-order bound for the difference between the rough Laplacian of `w` and
`r (1 + ‖u‖² + ‖w‖²) w`. -/
private theorem norm_PLap_w (h : EstSystem X r B V A A' u w) {x : M} (hx : x ∈ V) :
    ‖(PLap X A' w).1 x - r * (1 + ‖u.1 x‖ ^ 2 + ‖w.1 x‖ ^ 2) * w.1 x‖ ≤
      3 * B * (n1 X A u x + n1 X A' w x) + B * (‖u.1 x‖ + ‖w.1 x‖) := by
  obtain ⟨e₁, e₂, e₃, e₄, h₁, h₂, h₃, h₄, -, -, -, -, heq⟩ := h.eq_w
  have := norm_lower_le (X := X) (A := A) (A' := A') (u := u) (w := w) (x := x)
    (fun k ↦ h₁ k x) (fun k ↦ h₂ k x) (h₃ x) (h₄ x)
  refine le_of_eq_of_le ?_ this
  congr 1
  rw [heq x hx, Sm.add_apply, Sm.mul_apply, Sm.mul_apply, Sm.add_apply, Sm.add_apply, Nm_apply,
    Nm_apply, Sm.const_apply, Sm.one_apply]
  push_cast
  ring

/- Derivative of the leading cubic term. -/
private theorem norm_Pd_cubic_le (hA : ∀ j, Sm.conj (A j) = A j) (hA' : ∀ j, Sm.conj (A' j) = A' j)
    (hr : 0 ≤ r) (C : Fin 3 → Sm I M) (j : Fin 3) (ε : ℂ) (hε : ‖ε‖ = r) (σ : ℂ) (hσ : ‖σ‖ = 1)
    (f : Sm I M) (x : M) :
    ‖(Pd X C j (Sm.const I M ε * ((1 + Sm.const I M σ * Nm u + Sm.const I M σ * Nm w) * f))).1 x‖ ≤
      r * (1 + ‖u.1 x‖ ^ 2 + ‖w.1 x‖ ^ 2) * n1 X C f x +
        2 * r * (‖u.1 x‖ * n1 X A u x + ‖w.1 x‖ * n1 X A' w x) * ‖f.1 x‖ := by
  rw [Pd_const_mul, Pd_mul]
  have h1 : der (X j) (1 : Sm I M) = 0 := Derivation.map_one_eq_zero _
  have hd : ∀ g : Sm I M, (der (X j) (Sm.const I M σ * g)).1 x = σ * (der (X j) g).1 x := by
    intro g
    rw [der_mul_apply, der_const, Sm.const_apply, Sm.zero_apply, mul_zero, add_zero]
  simp only [map_add, h1, zero_add, Sm.mul_apply, Sm.add_apply, Sm.const_apply, hd, Sm.one_apply,
    Nm_apply]
  rw [norm_mul, hε]
  have a1 : ‖(1 : ℂ) + σ * ((‖u.1 x‖ ^ 2 : ℝ) : ℂ) + σ * ((‖w.1 x‖ ^ 2 : ℝ) : ℂ)‖ ≤
      1 + ‖u.1 x‖ ^ 2 + ‖w.1 x‖ ^ 2 := by
    refine (norm_add₃_le).trans ?_
    rw [norm_mul, norm_mul, hσ, norm_one, Complex.norm_real, Complex.norm_real, one_mul, one_mul,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have a2 : ‖σ * (der (X j) (Nm u)).1 x + σ * (der (X j) (Nm w)).1 x‖ ≤
      2 * ‖u.1 x‖ * n1 X A u x + 2 * ‖w.1 x‖ * n1 X A' w x := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hσ, one_mul, one_mul]
    exact add_le_add (norm_der_Nm_le hA j u x) (norm_der_Nm_le hA' j w x)
  have a3 := mul_le_mul a1 (norm_Pd_le (X := X) (A := C) j f x) (norm_nonneg _) (by positivity)
  have a4 := mul_le_mul_of_nonneg_right a2 (norm_nonneg (f.1 x))
  have a5 : ‖(1 + σ * ((‖u.1 x‖ ^ 2 : ℝ) : ℂ) + σ * ((‖w.1 x‖ ^ 2 : ℝ) : ℂ)) * (Pd X C j f).1 x +
      (σ * (der (X j) (Nm u)).1 x + σ * (der (X j) (Nm w)).1 x) * f.1 x‖ ≤
      (1 + ‖u.1 x‖ ^ 2 + ‖w.1 x‖ ^ 2) * n1 X C f x +
        (2 * ‖u.1 x‖ * n1 X A u x + 2 * ‖w.1 x‖ * n1 X A' w x) * ‖f.1 x‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact add_le_add a3 a4
  refine (mul_le_mul_of_nonneg_left a5 hr).trans (le_of_eq ?_)
  ring

/- Bound for the rough Laplacian of the covariant derivatives of `u`. -/
theorem norm_PLap_Pd_u (h : EstSystem X r B V A A' u w) (hr : 0 ≤ r) (j : Fin 3) {x : M}
    (hx : x ∈ V) :
    ‖(PLap X A (Pd X A j u)).1 x‖ ≤
      r * (1 + ‖u.1 x‖ ^ 2 + ‖w.1 x‖ ^ 2) * n1 X A u x +
        2 * r * (‖u.1 x‖ * n1 X A u x + ‖w.1 x‖ * n1 X A' w x) * ‖u.1 x‖ +
      (3 * B * (n2 X A u x + n2 X A' w x) + 8 * B ^ 2 * (n1 X A u x + n1 X A' w x) +
        2 * B ^ 2 * (‖u.1 x‖ + ‖w.1 x‖)) +
      (9 * B * n1 X A u x + 18 * B * n2 X A u x +
        3 * (2 * r * (‖u.1 x‖ + ‖w.1 x‖) * (n1 X A u x + n1 X A' w x) +
          2 * r * B * ‖u.1 x‖ * ‖w.1 x‖ + B) * ‖u.1 x‖ +
        6 * (r * (1 + ‖u.1 x‖ ^ 2 + ‖w.1 x‖ ^ 2) + B) * n1 X A u x) := by
  obtain ⟨c, hc, hcB, hcB', hF, -, hF', -⟩ := h.curv
  obtain ⟨e₁, e₂, e₃, e₄, h₁, h₂, h₃, h₄, h₁', h₂', h₃', h₄', heq⟩ := h.eq_u
  have hcomm := norm_PLap_Pd_sub_le h.isOpen hc hcB hcB' j u hx (fun k ↦ hF k j x hx)
    (fun k ↦ hF' k k j x hx)
  have hlow := norm_Pd_lower_le (X := X) (A := A) (A' := A') (u := u) (w := w) (x := x) h.one_le
    (fun k ↦ h₁ k x) (fun k ↦ h₂ k x) (h₃ x) (h₄ x) (fun l k ↦ h₁' l k x) (fun l k ↦ h₂' l k x)
    (fun l ↦ h₃' l x) (fun l ↦ h₄' l x) A (fun j ↦ by
      rw [sub_self, norm_zero]; linarith [h.one_le]) (fun j ↦ h.diff j x) j
  have hcub := norm_Pd_cubic_le (X := X) (u := u) (w := w) h.real h.real' hr A j (-r)
    (by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr]) (-1) (by simp) u x
  have e := Pd_congr (X := X) (A := A) j h.isOpen heq x hx
  have e2 : (1 - Nm u - Nm w : Sm I M) =
      1 + Sm.const I M (-1) * Nm u + Sm.const I M (-1) * Nm w := by
    have : (Sm.const I M (-1) : Sm I M) = -1 := rfl
    rw [this]
    ring
  rw [Pd_add, Sm.add_apply, e2] at e
  have t1 : ‖(PLap X A (Pd X A j u)).1 x‖ ≤
      ‖(PLap X A (Pd X A j u)).1 x - (Pd X A j (PLap X A u)).1 x‖ +
        ‖(Pd X A j (PLap X A u)).1 x‖ := by
    simpa using norm_add_le ((PLap X A (Pd X A j u)).1 x - (Pd X A j (PLap X A u)).1 x)
      ((Pd X A j (PLap X A u)).1 x)
  have t2 := (norm_add_le _ _).trans (add_le_add hcub hlow)
  rw [← e] at t2
  linarith

/- Bound for the rough Laplacian of the covariant derivatives of `w`. -/
theorem norm_PLap_Pd_w (h : EstSystem X r B V A A' u w) (hr : 0 ≤ r) (j : Fin 3) {x : M}
    (hx : x ∈ V) :
    ‖(PLap X A' (Pd X A' j w)).1 x‖ ≤
      r * (1 + ‖u.1 x‖ ^ 2 + ‖w.1 x‖ ^ 2) * n1 X A' w x +
        2 * r * (‖u.1 x‖ * n1 X A u x + ‖w.1 x‖ * n1 X A' w x) * ‖w.1 x‖ +
      (3 * B * (n2 X A u x + n2 X A' w x) + 8 * B ^ 2 * (n1 X A u x + n1 X A' w x) +
        2 * B ^ 2 * (‖u.1 x‖ + ‖w.1 x‖)) +
      (9 * B * n1 X A' w x + 18 * B * n2 X A' w x +
        3 * (2 * r * (‖u.1 x‖ + ‖w.1 x‖) * (n1 X A u x + n1 X A' w x) +
          2 * r * B * ‖u.1 x‖ * ‖w.1 x‖ + B) * ‖w.1 x‖ +
        6 * (r * (1 + ‖u.1 x‖ ^ 2 + ‖w.1 x‖ ^ 2) + B) * n1 X A' w x) := by
  obtain ⟨c, hc, hcB, hcB', -, hF, -, hF'⟩ := h.curv
  obtain ⟨e₁, e₂, e₃, e₄, h₁, h₂, h₃, h₄, h₁', h₂', h₃', h₄', heq⟩ := h.eq_w
  have hcomm := norm_PLap_Pd_sub_le h.isOpen hc hcB hcB' j w hx (fun k ↦ hF k j x hx)
    (fun k ↦ hF' k k j x hx)
  have hlow := norm_Pd_lower_le (X := X) (A := A) (A' := A') (u := u) (w := w) (x := x) h.one_le
    (fun k ↦ h₁ k x) (fun k ↦ h₂ k x) (h₃ x) (h₄ x) (fun l k ↦ h₁' l k x) (fun l k ↦ h₂' l k x)
    (fun l ↦ h₃' l x) (fun l ↦ h₄' l x) A' (fun j ↦ by rw [norm_sub_rev]; exact h.diff j x)
    (fun j ↦ by rw [sub_self, norm_zero]; linarith [h.one_le]) j
  have hcub := norm_Pd_cubic_le (X := X) (u := u) (w := w) h.real h.real' hr A' j r
    (by rw [Complex.norm_real, Real.norm_of_nonneg hr]) 1 (by simp) w x
  have e := Pd_congr (X := X) (A := A') j h.isOpen heq x hx
  have e2 : (1 + Nm u + Nm w : Sm I M) =
      1 + Sm.const I M 1 * Nm u + Sm.const I M 1 * Nm w := by
    have : (Sm.const I M 1 : Sm I M) = 1 := rfl
    rw [this]
    ring
  rw [Pd_add, Sm.add_apply, e2] at e
  have t1 : ‖(PLap X A' (Pd X A' j w)).1 x‖ ≤
      ‖(PLap X A' (Pd X A' j w)).1 x - (Pd X A' j (PLap X A' w)).1 x‖ +
        ‖(Pd X A' j (PLap X A' w)).1 x‖ := by
    simpa using norm_add_le ((PLap X A' (Pd X A' j w)).1 x - (Pd X A' j (PLap X A' w)).1 x)
      ((Pd X A' j (PLap X A' w)).1 x)
  have t2 := (norm_add_le _ _).trans (add_le_add hcub hlow)
  rw [← e] at t2
  linarith

/- Lower bound for the sum of the three second derivatives of the squared norm of `u` along the
fields. -/
theorem re_Lap_Nm_u_ge (h : EstSystem X r B V A A' u w) {x : M} (hx : x ∈ V) :
    2 * n1 X A u x ^ 2 - 2 * r * (1 - ‖u.1 x‖ ^ 2 - ‖w.1 x‖ ^ 2) * ‖u.1 x‖ ^ 2 -
      2 * ‖u.1 x‖ * (3 * B * (n1 X A u x + n1 X A' w x) + B * (‖u.1 x‖ + ‖w.1 x‖)) ≤
      ((Lap X (Nm u)).1 x).re := by
  rw [re_Lap_Nm h.real]
  set z := (PLap X A u).1 x + r * (1 - ‖u.1 x‖ ^ 2 - ‖w.1 x‖ ^ 2) * u.1 x with hz
  have h1 : (PLap X A u).1 x = z - ((r * (1 - ‖u.1 x‖ ^ 2 - ‖w.1 x‖ ^ 2) : ℝ) : ℂ) * u.1 x := by
    rw [hz]; push_cast; ring
  have h2 := h.norm_PLap_u hx
  rw [← hz] at h2
  have h3 := re_conj_mul_ge (u.1 x) z
  have h4 : (conj (u.1 x) * (PLap X A u).1 x).re = (conj (u.1 x) * z).re -
      r * (1 - ‖u.1 x‖ ^ 2 - ‖w.1 x‖ ^ 2) * ‖u.1 x‖ ^ 2 := by
    rw [h1, mul_sub, Complex.sub_re]
    congr 1
    rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have h5 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (u.1 x))
  rw [h4]
  linarith

/- Lower bound for the sum of the three second derivatives of the squared norm of `w` along the
fields. -/
theorem re_Lap_Nm_w_ge (h : EstSystem X r B V A A' u w) {x : M} (hx : x ∈ V) :
    2 * n1 X A' w x ^ 2 + 2 * r * (1 + ‖u.1 x‖ ^ 2 + ‖w.1 x‖ ^ 2) * ‖w.1 x‖ ^ 2 -
      2 * ‖w.1 x‖ * (3 * B * (n1 X A u x + n1 X A' w x) + B * (‖u.1 x‖ + ‖w.1 x‖)) ≤
      ((Lap X (Nm w)).1 x).re := by
  rw [re_Lap_Nm h.real']
  set z := (PLap X A' w).1 x - r * (1 + ‖u.1 x‖ ^ 2 + ‖w.1 x‖ ^ 2) * w.1 x with hz
  have h1 : (PLap X A' w).1 x = z + ((r * (1 + ‖u.1 x‖ ^ 2 + ‖w.1 x‖ ^ 2) : ℝ) : ℂ) * w.1 x := by
    rw [hz]; push_cast; ring
  have h2 := h.norm_PLap_w hx
  rw [← hz] at h2
  have h3 := re_conj_mul_ge (w.1 x) z
  have h4 : (conj (w.1 x) * (PLap X A' w).1 x).re = (conj (w.1 x) * z).re +
      r * (1 + ‖u.1 x‖ ^ 2 + ‖w.1 x‖ ^ 2) * ‖w.1 x‖ ^ 2 := by
    rw [h1, mul_add, Complex.add_re]
    congr 1
    rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have h5 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (w.1 x))
  rw [h4]
  linarith

end EstSystem

/- The operator `Lap X` is additive. -/
theorem Lap_add (f g : Sm I M) : Lap X (f + g) = Lap X f + Lap X g := by
  simp only [Lap, map_add, Finset.sum_add_distrib]

private theorem Lap_sum {ι : Type*} (s : Finset ι) (f : ι → Sm I M) :
    Lap X (∑ i ∈ s, f i) = ∑ i ∈ s, Lap X (f i) := by
  simp only [Lap, map_sum]
  exact Finset.sum_comm

/- The operator `Lap X` commutes with the multiplication by a constant. -/
theorem Lap_const_mul (z : ℂ) (f : Sm I M) :
    Lap X (Sm.const I M z * f) = Sm.const I M z * Lap X f := by
  have h : ∀ (Y : SmoothVectorField I (M := M)) (g : Sm I M),
      der Y (Sm.const I M z * g) = Sm.const I M z * der Y g := by
    intro Y g
    rw [Derivation.leibniz, der_const, smul_zero, add_zero, smul_eq_mul]
  simp only [Lap, h, Finset.mul_sum]

/- For real connection coefficients and a common bound on the rough Laplacians of the first
covariant derivatives, a lower bound for the sum of the three second derivatives of `∑ j, ‖P j f‖²`
along the fields. -/
theorem re_Lap_sum_Nm_Pd_ge (hA : ∀ j, Sm.conj (A j) = A j) (f : Sm I M) (x : M) {m : ℝ}
    (hm : ∀ j, ‖(PLap X A (Pd X A j f)).1 x‖ ≤ m) :
    2 * n2 X A f x ^ 2 - 6 * n1 X A f x * m ≤ ((Lap X (∑ j, Nm (Pd X A j f))).1 x).re := by
  rw [Lap_sum, Sm.sum_apply, Complex.re_sum]
  simp only [re_Lap_Nm hA]
  rw [Finset.sum_add_distrib, n2_sq, Finset.mul_sum]
  have h1 : ∀ j, 2 * n1 X A (Pd X A j f) x ^ 2 =
      2 * ∑ k, ‖(Pd X A k (Pd X A j f)).1 x‖ ^ 2 := fun j ↦ by rw [n1_sq]
  simp only [h1]
  have h2 : ∀ j ∈ (Finset.univ : Finset (Fin 3)), -(2 * (n1 X A f x * m)) ≤
      2 * (conj ((Pd X A j f).1 x) * (PLap X A (Pd X A j f)).1 x).re := by
    intro j _
    have h3 := re_conj_mul_ge ((Pd X A j f).1 x) ((PLap X A (Pd X A j f)).1 x)
    have h4 := mul_le_mul (norm_Pd_le (X := X) (A := A) j f x) (hm j) (norm_nonneg _)
      (n1_nonneg f x)
    linarith
  have h5 := Finset.sum_le_sum h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  push_cast at h5
  linarith

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
