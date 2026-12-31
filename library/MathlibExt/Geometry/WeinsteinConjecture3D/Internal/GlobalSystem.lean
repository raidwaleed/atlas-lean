/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.SystemEstimates
public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.Commutator

import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.RealInequalities
import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.RealInequalitiesTwo

/-!
# A priori estimates by the maximum principle

A solution of the Seiberg-Witten equations on a closed manifold gives, in each trivialization of a
finite or infinite cover, a system as in `EstSystem`; the norms of the components and of their
covariant derivatives do not depend on the trivialization. At a maximum point of a combination of
these norms the sum of its second derivatives along the three fields is nonpositive. This bounds,
for a large parameter `r`, the norms `|u|²`, `r |w|²`, `|P u|² / r` and `|P' w|²` by constants.
-/

@[expose] public section

open Bundle Filter Module Set VectorField
open scoped Manifold ContDiff Topology Bundle ComplexConjugate

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

open MathlibExt.Geometry.WeinsteinConjecture3DWanted.Geometry.WeinsteinConjecture3DProblem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Maximum

/- The real part of the derivative of a smooth complex function along a field is the derivative of
its real part. -/
theorem re_der_eq_along (Y : SmoothVectorField I (M := M)) (G : Sm I M) :
    (fun x ↦ ((der Y G).1 x).re) = along Y (fun x ↦ (G.1 x).re) := by
  funext x
  exact (along_clm Complex.reCLM (Sm.mdiff G x)).symm

omit [IsManifold I ∞ M] in
/- The real part of a smooth complex function is smooth. -/
theorem contMDiff_re (G : Sm I M) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ (G.1 x).re) :=
  Complex.reCLM.contDiff.contMDiff.comp G.2

variable [CompleteSpace E] [I.Boundaryless]

/- First and second derivatives at a local maximum of the real part of a smooth function. -/
private theorem re_der_of_isLocalMax {G : Sm I M} {x₀ : M}
    (hmax : IsLocalMax (fun x ↦ (G.1 x).re) x₀) (Y : SmoothVectorField I (M := M)) :
    ((der Y G).1 x₀).re = 0 ∧ ((der Y (der Y G)).1 x₀).re ≤ 0 := by
  have h := along_of_isLocalMax (contMDiff_re G) Y.contMDiff hmax
  have h1 : ((der Y G).1 x₀).re = along Y (fun x ↦ (G.1 x).re) x₀ :=
    congrFun (re_der_eq_along Y G) x₀
  have h2 : ((der Y (der Y G)).1 x₀).re = along Y (along Y (fun x ↦ (G.1 x).re)) x₀ := by
    rw [← re_der_eq_along Y G]
    exact congrFun (re_der_eq_along Y (der Y G)) x₀
  rw [h1, h2]
  exact h

private theorem re_Lap_nonpos_of_isLocalMax {G : Sm I M} {x₀ : M}
    (hmax : IsLocalMax (fun x ↦ (G.1 x).re) x₀) (X : Fin 3 → SmoothVectorField I (M := M)) :
    ((Lap X G).1 x₀).re ≤ 0 := by
  rw [Lap, Sm.sum_apply, Complex.re_sum]
  exact Finset.sum_nonpos fun j _ ↦ (re_der_of_isLocalMax hmax (X j)).2

/- **Maximum principle.** On a nonempty compact manifold, suppose the real parts of smooth complex
functions agree on overlaps of an open cover. Their common real-valued function attains its maximum
in some patch. There the real part of each first derivative of the local representative vanishes,
and the real part of the sum of its second derivatives along any three fields is nonpositive. -/
theorem exists_max_of_cover [CompactSpace M] [Nonempty M] {κ : Type*} {V : κ → Set M}
    (hV : ∀ p, IsOpen (V p)) (hcov : ∀ x, ∃ p, x ∈ V p) (G : κ → Sm I M)
    (hG : ∀ p q, ∀ x ∈ V p ∩ V q, ((G p).1 x).re = ((G q).1 x).re) :
    ∃ p₀, ∃ x₀ ∈ V p₀, (∀ p, ∀ x ∈ V p, ((G p).1 x).re ≤ ((G p₀).1 x₀).re) ∧
      (∀ X : Fin 3 → SmoothVectorField I (M := M), ((Lap X (G p₀)).1 x₀).re ≤ 0) ∧
      ∀ Y : SmoothVectorField I (M := M), ((der Y (G p₀)).1 x₀).re = 0 := by
  choose ix hix using hcov
  let g : M → ℝ := fun x ↦ ((G (ix x)).1 x).re
  have hg : ∀ p, ∀ x ∈ V p, g x = ((G p).1 x).re := fun p x hx ↦ hG _ _ x ⟨hix x, hx⟩
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    have h1 : ContinuousAt (fun y ↦ ((G (ix x)).1 y).re) x :=
      (contMDiff_re _).continuous.continuousAt
    exact h1.congr (eventually_of_mem ((hV _).mem_nhds (hix x)) fun y hy ↦ (hg _ y hy).symm)
  obtain ⟨x₀, -, hx₀'⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hgc.continuousOn
  have hx₀ : ∀ y, g y ≤ g x₀ := fun y ↦ hx₀' (mem_univ y)
  have hloc : IsLocalMax (fun x ↦ ((G (ix x₀)).1 x).re) x₀ := by
    filter_upwards [(hV _).mem_nhds (hix x₀)] with y hy
    rw [← hg _ y hy]
    exact hx₀ y
  refine ⟨ix x₀, x₀, hix x₀, fun p x hx ↦ ?_, fun X ↦ re_Lap_nonpos_of_isLocalMax hloc X,
    fun Y ↦ (re_der_of_isLocalMax hloc Y).1⟩
  rw [← hg p x hx]
  exact hx₀ x

end Maximum

/- Local systems in the sets of an open cover, for which the norms of the components and of their
covariant derivatives agree on overlaps. -/
structure GlobalSystem (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (r B : ℝ) where
  /- The index type of the cover. -/
  κ : Type
  /- The cover. -/
  V : κ → Set M
  /- The sets `V p` cover the manifold. -/
  cover : ∀ x, ∃ p, x ∈ V p
  /- The three fields. -/
  X : κ → Fin 3 → SmoothVectorField I (M := M)
  /- The connection on the first component. -/
  A : κ → Fin 3 → Sm I M
  /- The connection on the second component. -/
  A' : κ → Fin 3 → Sm I M
  /- The first component. -/
  u : κ → Sm I M
  /- The second component. -/
  w : κ → Sm I M
  /- On each set `V p` the data satisfy the assumptions of the a priori estimates. -/
  sys : ∀ p, EstSystem (X p) r B (V p) (A p) (A' p) (u p) (w p)
  /- The absolute values of the first components agree on overlaps. -/
  norm_u : ∀ p q, ∀ x ∈ V p ∩ V q, ‖(u p).1 x‖ = ‖(u q).1 x‖
  /- The absolute values of the second components agree on overlaps. -/
  norm_w : ∀ p q, ∀ x ∈ V p ∩ V q, ‖(w p).1 x‖ = ‖(w q).1 x‖
  /- The norms of the first covariant derivatives of the first components agree on overlaps. -/
  n1_u : ∀ p q, ∀ x ∈ V p ∩ V q, n1 (X p) (A p) (u p) x = n1 (X q) (A q) (u q) x
  /- The norms of the first covariant derivatives of the second components agree on overlaps. -/
  n1_w : ∀ p q, ∀ x ∈ V p ∩ V q, n1 (X p) (A' p) (w p) x = n1 (X q) (A' q) (w q) x

omit [IsManifold I ∞ M] in
/- The real part of `Nm f` is the square of the absolute value of `f`. -/
theorem re_Nm (f : Sm I M) (x : M) : ((Nm f).1 x).re = ‖f.1 x‖ ^ 2 := by
  rw [Nm_apply, Complex.ofReal_re]

private theorem re_sum_Nm_Pd (X : Fin 3 → SmoothVectorField I (M := M)) (A : Fin 3 → Sm I M)
    (f : Sm I M) (x : M) : ((∑ j, Nm (Pd X A j f) : Sm I M).1 x).re = n1 X A f x ^ 2 := by
  rw [Sm.sum_apply, Complex.re_sum, n1_sq]
  exact Finset.sum_congr rfl fun j _ ↦ re_Nm _ x

omit [IsManifold I ∞ M] in
/- The real part of the product of a real constant and a function is the constant times the real
part of the function. -/
theorem re_const_mul (c : ℝ) (f : Sm I M) (x : M) :
    ((Sm.const I M (c : ℂ) * f).1 x).re = c * (f.1 x).re := by
  rw [Sm.mul_apply, Sm.const_apply, Complex.re_ofReal_mul]

namespace GlobalSystem

variable [CompleteSpace E] [I.Boundaryless] [CompactSpace M] {r B : ℝ}

/- **First estimate.** For `r > 0`, the sum of the squared component norms minus one, multiplied by
`r`, is at most `11 B²` on each patch. -/
theorem sq_add_sq_le (S : GlobalSystem I M r B) (hr : 0 < r) (p : S.κ) {x : M} (hx : x ∈ S.V p) :
    r * (‖(S.u p).1 x‖ ^ 2 + ‖(S.w p).1 x‖ ^ 2 - 1) ≤ 11 * B ^ 2 := by
  have : Nonempty M := ⟨x⟩
  obtain ⟨p₀, x₀, hx₀, hmax, hlap, -⟩ := exists_max_of_cover (fun p ↦ (S.sys p).isOpen) S.cover
    (fun p ↦ Nm (S.u p) + Nm (S.w p)) (fun p q x hx ↦ by
      simp only [Sm.add_apply, Complex.add_re, re_Nm]
      rw [S.norm_u p q x hx, S.norm_w p q x hx])
  have h1 := hlap (S.X p₀)
  rw [Lap_add, Sm.add_apply, Complex.add_re] at h1
  have h2 := (S.sys p₀).re_Lap_Nm_u_ge hx₀
  have h3 := (S.sys p₀).re_Lap_Nm_w_ge hx₀
  have h4 := sq_add_sq_le_of_max hr (S.sys p₀).one_le ((add_le_add h2 h3).trans h1)
  have h5 := hmax p x hx
  simp only [Sm.add_apply, Complex.add_re, re_Nm] at h5
  have h6 := mul_le_mul_of_nonneg_left h5 hr.le
  linarith

/- For a large parameter both components have norm at most `2`. -/
theorem norm_le_two (S : GlobalSystem I M r B) (hr : 11 * B ^ 2 ≤ r) (p : S.κ) {x : M}
    (hx : x ∈ S.V p) : ‖(S.u p).1 x‖ ≤ 2 ∧ ‖(S.w p).1 x‖ ≤ 2 := by
  have hB := (S.sys p).one_le
  have hr0 : 0 < r := by nlinarith
  have h1 := S.sq_add_sq_le hr0 p hx
  have h2 : ‖(S.u p).1 x‖ ^ 2 + ‖(S.w p).1 x‖ ^ 2 - 1 ≤ 1 := by
    have : r * (‖(S.u p).1 x‖ ^ 2 + ‖(S.w p).1 x‖ ^ 2 - 1) ≤ r * 1 := by linarith
    exact le_of_mul_le_mul_left this hr0
  constructor <;> nlinarith [norm_nonneg ((S.u p).1 x), norm_nonneg ((S.w p).1 x),
    sq_nonneg ‖(S.u p).1 x‖, sq_nonneg ‖(S.w p).1 x‖]

/- **Second estimate.** For `r ≥ 18 B²`, the squared norm of `w` times `r` is at most `195 B²` on
each patch. -/
theorem mul_sq_w_le (S : GlobalSystem I M r B) (hr : 18 * B ^ 2 ≤ r) (p : S.κ) {x : M}
    (hx : x ∈ S.V p) : r * ‖(S.w p).1 x‖ ^ 2 ≤ 195 * B ^ 2 := by
  have : Nonempty M := ⟨x⟩
  have hB := (S.sys p).one_le
  have hr0 : 0 < r := by nlinarith
  have hr1 : 11 * B ^ 2 ≤ r := by nlinarith
  set k := 9 * B ^ 2 / r with hk
  have hkr : k * r = 9 * B ^ 2 := by rw [hk]; field_simp
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨p₀, x₀, hx₀, hmax, hlap, -⟩ := exists_max_of_cover (fun p ↦ (S.sys p).isOpen) S.cover
    (fun p ↦ Nm (S.w p) + Sm.const I M (k : ℂ) * Nm (S.u p)) (fun p q x hx ↦ by
      simp only [Sm.add_apply, Complex.add_re, re_const_mul, re_Nm]
      rw [S.norm_u p q x hx, S.norm_w p q x hx])
  have h1 := hlap (S.X p₀)
  rw [Lap_add, Lap_const_mul, Sm.add_apply, Complex.add_re, re_const_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left ((S.sys p₀).re_Lap_Nm_u_ge hx₀) hk0
  have h3 := (S.sys p₀).re_Lap_Nm_w_ge hx₀
  obtain ⟨ha2, hb2⟩ := S.norm_le_two hr1 p₀ hx₀
  have h4 := mul_sq_le_of_max hr hB (norm_nonneg _) (norm_nonneg _) ha2 hb2
    ((add_le_add h3 h2).trans h1)
  have h5 := hmax p x hx
  simp only [Sm.add_apply, Complex.add_re, re_const_mul, re_Nm] at h5
  have h6 := mul_le_mul_of_nonneg_left h5 hr0.le
  have h7 : 0 ≤ k * r * ‖(S.u p).1 x‖ ^ 2 := by positivity
  have h8 : k * r * ‖(S.u p₀).1 x₀‖ ^ 2 ≤ 9 * B ^ 2 * 4 := by
    rw [hkr]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [norm_nonneg ((S.u p₀).1 x₀)]
  linarith

/- The constant in the bound for the rough Laplacian of the first covariant derivatives. -/
def cD (B : ℝ) : ℝ := 150 * B ^ 2

/- The weight of `r (|u|² + |w|²)` in the function whose maximum gives the third estimate. -/
def cK (B : ℝ) : ℝ := 18 * cD B ^ 2 + 18 * cD B + 2

/- The coefficient of `r` in the third estimate for the sum of squared covariant derivative norms
when `r ≥ 18 B²`. -/
def cG (B : ℝ) : ℝ := cK B * (320 * B ^ 2 + 8) + 3 * cD B + 8 * cK B

/- The constant `cD B` is at least one for `B ≥ 1`. -/
theorem one_le_cD (hB : 1 ≤ B) : 1 ≤ cD B := by unfold cD; nlinarith

/- The constant `cK B` is at least one for `B ≥ 1`. -/
theorem one_le_cK (hB : 1 ≤ B) : 1 ≤ cK B := by
  have := one_le_cD hB
  unfold cK
  nlinarith [sq_nonneg (cD B)]

/- The constant `cG B` is at least one for `B ≥ 1`. -/
theorem one_le_cG (hB : 1 ≤ B) : 1 ≤ cG B := by
  have h1 := one_le_cD hB
  have h2 := one_le_cK hB
  have h3 : 0 ≤ cK B * (320 * B ^ 2 + 8) := by positivity
  unfold cG
  linarith

/- **The first covariant derivatives.** If `r ≥ 18 B²`, `δ ≥ 0` and the squared norm of the first
component is at least `1 - δ` throughout the cover, the sum of the squared first derivative norms is
`O(δ r + 1)` with constants depending only on `B`. -/
theorem n1_sq_add_le_of_le (S : GlobalSystem I M r B) (hr : 18 * B ^ 2 ≤ r) {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ∀ p, ∀ x ∈ S.V p, 1 - δ ≤ ‖(S.u p).1 x‖ ^ 2) (p : S.κ) {x : M} (hx : x ∈ S.V p) :
    n1 (S.X p) (S.A p) (S.u p) x ^ 2 + n1 (S.X p) (S.A' p) (S.w p) x ^ 2 ≤
      cK B * (331 * B ^ 2 + 9 * (δ * r)) + 3 * cD B := by
  have : Nonempty M := ⟨x⟩
  have hB := (S.sys p).one_le
  have hr0 : 0 < r := by nlinarith
  have hr1 : 11 * B ^ 2 ≤ r := by nlinarith
  have hr2 : 1 ≤ r := by nlinarith
  have hK := one_le_cK hB
  have hKr : 0 ≤ cK B * r := by positivity
  obtain ⟨p₀, x₀, hx₀, hmax, hlap, -⟩ := exists_max_of_cover (fun p ↦ (S.sys p).isOpen) S.cover
    (fun p ↦ (∑ j, Nm (Pd (S.X p) (S.A p) j (S.u p)) + ∑ j, Nm (Pd (S.X p) (S.A' p) j (S.w p))) +
      Sm.const I M ((cK B * r : ℝ) : ℂ) * (Nm (S.u p) + Nm (S.w p))) (fun p q x hx ↦ by
      simp only [Sm.add_apply, Complex.add_re, re_const_mul, re_Nm, re_sum_Nm_Pd]
      rw [S.norm_u p q x hx, S.norm_w p q x hx, S.n1_u p q x hx, S.n1_w p q x hx])
  have h1 := hlap (S.X p₀)
  rw [Lap_add, Lap_add, Lap_const_mul, Lap_add, Sm.add_apply, Sm.add_apply, Complex.add_re,
    Complex.add_re, re_const_mul, Sm.add_apply, Complex.add_re] at h1
  obtain ⟨ha2, hb2⟩ := S.norm_le_two hr1 p₀ hx₀
  have hsys := S.sys p₀
  have h2 := hsys.re_Lap_Nm_u_ge hx₀
  have h3 := hsys.re_Lap_Nm_w_ge hx₀
  have h23 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hKr
  have p0 := n1_nonneg (X := S.X p₀) (A := S.A p₀) (S.u p₀) x₀
  have q0 := n1_nonneg (X := S.X p₀) (A := S.A' p₀) (S.w p₀) x₀
  have s0 := n2_nonneg (X := S.X p₀) (A := S.A p₀) (S.u p₀) x₀
  have t0 := n2_nonneg (X := S.X p₀) (A := S.A' p₀) (S.w p₀) x₀
  have m1 := laplacian_bound_simplify hr2 hB (norm_nonneg ((S.u p₀).1 x₀))
    (norm_nonneg ((S.w p₀).1 x₀)) p0 q0 s0 t0 ha2 hb2
  have m2 := laplacian_bound_simplify hr2 hB (norm_nonneg ((S.w p₀).1 x₀))
    (norm_nonneg ((S.u p₀).1 x₀)) q0 p0 t0 s0 hb2 ha2
  have h4 := re_Lap_sum_Nm_Pd_ge hsys.real (S.u p₀) x₀
    (fun j ↦ (hsys.norm_PLap_Pd_u hr0.le j hx₀).trans m1)
  have h5 := re_Lap_sum_Nm_Pd_ge hsys.real' (S.w p₀) x₀ (m := cD B * (r *
      (n1 (S.X p₀) (S.A p₀) (S.u p₀) x₀ + n1 (S.X p₀) (S.A' p₀) (S.w p₀) x₀) +
      n2 (S.X p₀) (S.A p₀) (S.u p₀) x₀ + n2 (S.X p₀) (S.A' p₀) (S.w p₀) x₀ + r))
    (fun j ↦ (hsys.norm_PLap_Pd_w hr0.le j hx₀).trans (by unfold cD; linarith))
  have h6 := sq_add_sq_le_mul_of_max (D := cD B) hr2 hB (one_le_cD hB) (norm_nonneg _)
    (norm_nonneg _) p0 q0 ha2 hb2 hδ (by linarith [hu p₀ x₀ hx₀])
      ((add_le_add (add_le_add h4 h5) h23).trans h1)
  have h7 := hmax p x hx
  simp only [Sm.add_apply, Complex.add_re, re_const_mul, re_Nm, re_sum_Nm_Pd] at h7
  change _ ≤ cK B * (320 * B ^ 2 + 8 * (δ * r)) + 3 * cD B at h6
  have h8 : cK B * (r * (1 - δ)) ≤
      cK B * (r * (‖(S.u p).1 x‖ ^ 2 + ‖(S.w p).1 x‖ ^ 2)) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hr0.le) (by linarith)
    exact (hu p x hx).trans (le_add_of_nonneg_right (sq_nonneg _))
  have h9 := mul_le_mul_of_nonneg_left (S.sq_add_sq_le hr0 p₀ hx₀) (show 0 ≤ cK B by linarith)
  linarith

/- **Third estimate.** For `r ≥ 18 B²`, the sum of the squared first covariant derivative norms of
both components is at most `cG B` times `r` on each patch. -/
theorem n1_sq_add_le (S : GlobalSystem I M r B) (hr : 18 * B ^ 2 ≤ r) (p : S.κ) {x : M}
    (hx : x ∈ S.V p) :
    n1 (S.X p) (S.A p) (S.u p) x ^ 2 + n1 (S.X p) (S.A' p) (S.w p) x ^ 2 ≤ cG B * r := by
  have hB := (S.sys p).one_le
  have hK := one_le_cK hB
  have hD := one_le_cD hB
  have hr2 : 1 ≤ r := by nlinarith
  refine (S.n1_sq_add_le_of_le hr zero_le_one (fun p x _ ↦ by
    rw [sub_self]
    exact sq_nonneg _) p hx).trans ?_
  have h1 : 3 * cD B ≤ 3 * cD B * r := le_mul_of_one_le_right (by linarith) hr2
  have h2 : cK B * (320 * B ^ 2) ≤ cK B * (320 * B ^ 2) * r :=
    le_mul_of_one_le_right (by positivity) hr2
  have h3 : cK B * (18 * B ^ 2) ≤ cK B * r := mul_le_mul_of_nonneg_left hr (by linarith)
  have h4 : 0 ≤ cK B * B ^ 2 := by positivity
  have h5 : 0 ≤ cK B * r := by positivity
  unfold cG
  linarith

/- The constant that bounds the products of `|w|` and the norms of the first covariant derivatives
in the proof of the fourth estimate. -/
def cL (B : ℝ) : ℝ := 195 * B ^ 2 * cG B

/- The constant in the bound for the rough Laplacian of the first covariant derivatives of `w` in
the proof of the fourth estimate. -/
def cD' (B : ℝ) : ℝ := 150 * (B ^ 2 * cL B)

/- The weight of `r |w|²` in the function whose maximum gives the fourth estimate. -/
def cK' (B : ℝ) : ℝ := 9 * cD' B ^ 2 + 3 * cD' B + 1

/- The bound in the fourth estimate for the squared first covariant derivative norm of `w` when
`r ≥ 18 B²`. -/
def cW (B : ℝ) : ℝ :=
  9 * cD' B ^ 2 + 28 * cK' B * B * cL B + 36 * cD B ^ 2 * cL B + cK' B * (195 * B ^ 2) + cG B

private theorem one_le_cL (hB : 1 ≤ B) : 1 ≤ cL B := by
  have h1 := one_le_cG hB
  have h2 : 1 ≤ 195 * B ^ 2 := by nlinarith
  unfold cL
  nlinarith

private theorem one_le_cD' (hB : 1 ≤ B) : 1 ≤ cD' B := by
  have h1 := one_le_cL hB
  have h2 : 1 ≤ B ^ 2 := by nlinarith
  unfold cD'
  nlinarith

/- **Fourth estimate.** For `r ≥ 18 B²`, the squared norm of the first covariant derivatives of `w`
on each patch is at most `cW B`, independently of `r`. -/
theorem n1_w_sq_le (S : GlobalSystem I M r B) (hr : 18 * B ^ 2 ≤ r) (p : S.κ) {x : M}
    (hx : x ∈ S.V p) : n1 (S.X p) (S.A' p) (S.w p) x ^ 2 ≤ cW B := by
  have : Nonempty M := ⟨x⟩
  have hB := (S.sys p).one_le
  have hB1 : 1 ≤ B ^ 2 := by nlinarith
  have hr0 : 0 < r := by nlinarith
  have hr1 : 11 * B ^ 2 ≤ r := by nlinarith
  have hr2 : 1 ≤ r := by nlinarith
  have hG := one_le_cG hB
  have hL := one_le_cL hB
  have hD' := one_le_cD' hB
  have hK' : 0 < cK' B := by unfold cK'; positivity
  have hKr : 0 ≤ cK' B * r := by positivity
  have hri : 0 ≤ 1 / r := by positivity
  have hGL : cG B ≤ cL B := by unfold cL; nlinarith
  have hcL : 195 * B ^ 2 ≤ cL B := by unfold cL; nlinarith
  obtain ⟨p₀, x₀, hx₀, hmax, hlap, -⟩ := exists_max_of_cover (fun p ↦ (S.sys p).isOpen) S.cover
    (fun p ↦ (∑ j, Nm (Pd (S.X p) (S.A' p) j (S.w p)) +
      Sm.const I M ((cK' B * r : ℝ) : ℂ) * Nm (S.w p)) +
      Sm.const I M ((1 / r : ℝ) : ℂ) * ∑ j, Nm (Pd (S.X p) (S.A p) j (S.u p)))
    (fun p q x hx ↦ by
      simp only [Sm.add_apply, Complex.add_re, re_const_mul, re_Nm, re_sum_Nm_Pd]
      rw [S.norm_w p q x hx, S.n1_u p q x hx, S.n1_w p q x hx])
  have h1 := hlap (S.X p₀)
  rw [Lap_add, Lap_add, Lap_const_mul, Lap_const_mul, Sm.add_apply, Sm.add_apply, Complex.add_re,
    Complex.add_re, re_const_mul, re_const_mul] at h1
  obtain ⟨ha2, hb2⟩ := S.norm_le_two hr1 p₀ hx₀
  have hsys := S.sys p₀
  have hb := S.mul_sq_w_le hr p₀ hx₀
  have hpq := S.n1_sq_add_le hr p₀ hx₀
  have p0 := n1_nonneg (X := S.X p₀) (A := S.A p₀) (S.u p₀) x₀
  have q0 := n1_nonneg (X := S.X p₀) (A := S.A' p₀) (S.w p₀) x₀
  have s0 := n2_nonneg (X := S.X p₀) (A := S.A p₀) (S.u p₀) x₀
  have t0 := n2_nonneg (X := S.X p₀) (A := S.A' p₀) (S.w p₀) x₀
  have a0 := norm_nonneg ((S.u p₀).1 x₀)
  have b0 := norm_nonneg ((S.w p₀).1 x₀)
  have h3 := mul_le_mul_of_nonneg_left (hsys.re_Lap_Nm_w_ge hx₀) hKr
  have b1 := hsys.norm_PLap_Pd_w hr0.le
  have b2 := hsys.norm_PLap_Pd_u hr0.le
  have hp2 : n1 (S.X p₀) (S.A p₀) (S.u p₀) x₀ ^ 2 ≤ cG B * r := by
    linarith [sq_nonneg (n1 (S.X p₀) (S.A' p₀) (S.w p₀) x₀)]
  have hq2 : n1 (S.X p₀) (S.A' p₀) (S.w p₀) x₀ ^ 2 ≤ cG B * r := by
    linarith [sq_nonneg (n1 (S.X p₀) (S.A p₀) (S.u p₀) x₀)]
  have hprod : ∀ z : ℝ, 0 ≤ z → z ^ 2 ≤ cG B * r → z * ‖(S.w p₀).1 x₀‖ ≤ cL B := by
    intro z hz hz2
    have e1 : (z * ‖(S.w p₀).1 x₀‖) ^ 2 ≤ cL B := by
      have e2 : z ^ 2 * ‖(S.w p₀).1 x₀‖ ^ 2 ≤ cG B * r * ‖(S.w p₀).1 x₀‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hz2 (by positivity)
      have e3 : cG B * (r * ‖(S.w p₀).1 x₀‖ ^ 2) ≤ cG B * (195 * B ^ 2) :=
        mul_le_mul_of_nonneg_left hb (by linarith)
      unfold cL
      linarith
    by_contra! e4
    nlinarith
  have hpb := hprod _ p0 hp2
  have hqb := hprod _ q0 hq2
  have hLr : cG B * r ≤ cL B * r := mul_le_mul_of_nonneg_right hGL hr0.le
  have hpr : n1 (S.X p₀) (S.A p₀) (S.u p₀) x₀ ≤ cL B * r := by
    by_contra! e4
    have e5 : 1 ≤ cL B * r := by nlinarith
    nlinarith
  have m1 := laplacian_bound_simplify hr2 hB a0 b0 p0 q0 s0 t0 ha2 hb2
  have m2 := laplacian_bound_simplify' hr2 hB hL a0 b0 p0 q0 s0 t0 ha2 hb2 hpb hqb hpr
    (hb.trans hcL)
  have h4 := mul_le_mul_of_nonneg_left (re_Lap_sum_Nm_Pd_ge hsys.real (S.u p₀) x₀
    (fun j ↦ (b2 j hx₀).trans m1)) hri
  have h5 := re_Lap_sum_Nm_Pd_ge hsys.real' (S.w p₀) x₀ (fun j ↦ (b1 j hx₀).trans m2)
  have h6 := sq_le_const_of_max (D := cD B) (D' := cD' B) (L := cL B) (K := cK' B) hr2 hB
    (one_le_cD hB) hD' hL rfl a0 b0 ha2 hb2 hpb hqb hpr (hp2.trans hLr) (hq2.trans hLr)
    ((add_le_add (add_le_add h5 h3) h4).trans h1)
  have h7 := hmax p x hx
  simp only [Sm.add_apply, Complex.add_re, re_const_mul, re_Nm, re_sum_Nm_Pd] at h7
  have h8 : 0 ≤ cK' B * r * ‖(S.w p).1 x‖ ^ 2 := by positivity
  have h9 : 0 ≤ 1 / r * n1 (S.X p) (S.A p) (S.u p) x ^ 2 := by positivity
  have h10 : cK' B * r * ‖(S.w p₀).1 x₀‖ ^ 2 ≤ cK' B * (195 * B ^ 2) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hb hK'.le
  have h11 : 1 / r * n1 (S.X p₀) (S.A p₀) (S.u p₀) x₀ ^ 2 ≤ cG B := by
    have := mul_le_mul_of_nonneg_left hp2 hri
    have e : 1 / r * (cG B * r) = cG B := by field_simp
    linarith
  unfold cW
  linarith

end GlobalSystem

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
