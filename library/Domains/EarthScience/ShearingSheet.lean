/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Analysis.Calculus.HigherPartials
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import MathlibExt.Analysis.Calculus.IteratedCoordinatePartials

/-!
# The planar incompressible shearing sheet

The shearing sheet describes a small patch of a disk in a local Cartesian frame that rotates at a
constant angular speed: `x` increases radially outward and `y` in the direction of orbital motion.
The fluid is inviscid and incompressible with constant density, and it moves in the plane.

A point of the plane and a time form a vector `z : Fin 3 → ℝ` with `z 0 = x`, `z 1 = y` and
`z 2 = t`, and `MetaMathlibExt.partialDeriv f i` is the derivative of `f` in the coordinate `z i`.

## Main statements

* `EarthScience.ShearingSheet.IsSolution`: the solutions of the sheet equations over an open time
  interval.
* `EarthScience.ShearingSheet.absoluteVorticity`: the absolute vertical vorticity of a planar
  velocity in the rotating frame.
* `EarthScience.ShearingSheet.IsSolution.absoluteVorticity_transport`: the flow of a `C²` solution
  carries its absolute vorticity unchanged.
* `EarthScience.ShearingSheet.shearingWave_swing`: an exact solution with a single wave, its
  absolute vorticity, and the one time at which its amplitude is largest.

## References

* [H. N. Latter and J. Papaloizou, *Local models of astrophysical
  discs*][latterPapaloizou2017localv1]
* [P. J. Armitage, *Lecture notes on accretion disk physics*][armitage2022diskv1]
* [G. I. Ogilvie, *Astrophysical fluid dynamics*][ogilvie2016afdv1]
* [S. A. Balbus and J. F. Hawley, *An exact, three-dimensional, time-dependent wave solution in
  local Keplerian flow*][balbusHawley2006wavev1]
-/

public section

namespace EarthScience.ShearingSheet

open MetaMathlibExt

/-- **Planar incompressible shearing sheet.** Take a local Cartesian frame that rotates at a
constant angular speed $\Omega>0$, with $x$ increasing radially outward and $y$ in the direction of
orbital motion. The real parameter $q$ stands for the negative logarithmic slope of the disk's
angular velocity with radius at the reference orbit; put $S=q\Omega$. The background shear is the
velocity $(0,-Sx)$, and $q=3/2$ is Keplerian shear. The fluid is inviscid and has constant density,
with no vertical motion, no vertical shear and no dependence on height.

`IsSolution Ω q I u v p` says that $\Omega>0$, that $I$ is a nonempty open interval of times, and
that the total velocity $(u,v)$ in this frame and the pressure per unit density $p$ are real $C^1$
fields on the plane over $I$ which satisfy, at every point of the plane and every time in $I$,

$$
\begin{aligned}
D u-2\Omega v&=2\Omega S x-\partial_x p,\\
D v+2\Omega u&=-\partial_y p,\\
\partial_x u+\partial_y v&=0,
\end{aligned}
\qquad D=\partial_t+u\partial_x+v\partial_y .
$$

Here $D$ is the material derivative, and $v$ includes the background shear. The fields are functions
of the vector $(x,y,t)$; their values at times outside $I$ don't matter.

Source: [H. N. Latter and J. Papaloizou, *Local models of astrophysical discs* (§2.3, (16)–(17),
p. 3; (24)–(25), p. 4; §3.3, (34)–(36), p. 5, with $q_R=-q$, $q_Z=0$ and
$p=P/\rho_0$)][latterPapaloizou2017localv1].

Source: [P. J. Armitage, *Lecture notes on accretion disk physics* (§II.C, (17) and (22), p. 4, for
the shear convention)][armitage2022diskv1].

Source: [G. I. Ogilvie, *Astrophysical fluid dynamics* (§2.2, (2.2), p. 5, for the material
derivative)][ogilvie2016afdv1]. -/
structure IsSolution (Ω q : ℝ) (I : Set ℝ) (u v p : (Fin 3 → ℝ) → ℝ) : Prop where
  /-- The angular speed of the frame is positive. -/
  rotation_pos : 0 < Ω
  /-- The set of times is open. -/
  isOpen_time : IsOpen I
  /-- The set of times is an interval. -/
  ordConnected_time : I.OrdConnected
  /-- There is at least one time. -/
  nonempty_time : I.Nonempty
  /-- The radial velocity is `C¹`. -/
  contDiffOn_u : ContDiffOn ℝ 1 u {z | z 2 ∈ I}
  /-- The velocity along the orbit is `C¹`. -/
  contDiffOn_v : ContDiffOn ℝ 1 v {z | z 2 ∈ I}
  /-- The pressure per unit density is `C¹`. -/
  contDiffOn_p : ContDiffOn ℝ 1 p {z | z 2 ∈ I}
  /-- The momentum equation in `x`, with the Coriolis and tidal terms. -/
  momentum_x : ∀ z, z 2 ∈ I →
    partialDeriv u 2 z + u z * partialDeriv u 0 z + v z * partialDeriv u 1 z - 2 * Ω * v z =
      2 * Ω * (q * Ω) * z 0 - partialDeriv p 0 z
  /-- The momentum equation in `y`, with the Coriolis term. -/
  momentum_y : ∀ z, z 2 ∈ I →
    partialDeriv v 2 z + u z * partialDeriv v 0 z + v z * partialDeriv v 1 z + 2 * Ω * u z =
      -partialDeriv p 1 z
  /-- The velocity has zero divergence. -/
  incompressible : ∀ z, z 2 ∈ I → partialDeriv u 0 z + partialDeriv v 1 z = 0

/-- **Absolute vorticity in the sheet.** Let $u$ and $v$ be real functions of $(x,y,t)$, the $x$ and
$y$ components of a planar velocity in a frame that rotates at the constant angular speed $\Omega$.
The absolute vertical vorticity is the function

$$
\zeta=2\Omega+\partial_x v-\partial_y u .
$$

A partial derivative counts as $0$ at a point where it does not exist.

Source: [H. N. Latter and J. Papaloizou, *Local models of astrophysical discs* (§3.4.3, (40)–(41),
pp. 5–6, with $q_Z=0$ and $\zeta=\omega_z$)][latterPapaloizou2017localv1]. -/
@[expose] noncomputable def absoluteVorticity (Ω : ℝ) (u v : (Fin 3 → ℝ) → ℝ)
    (z : Fin 3 → ℝ) : ℝ :=
  2 * Ω + partialDeriv v 0 z - partialDeriv u 1 z

/-- **Transport of absolute vorticity in the sheet.** Let $(u,v,p)$ be a solution of the planar
incompressible shearing sheet with rotation rate $\Omega>0$ on the whole plane and at all times, and
let $u$, $v$ and $p$ be $C^2$. Its absolute vertical vorticity

$$
\zeta=2\Omega+\partial_x v-\partial_y u
$$

is materially conserved: $(\partial_t+u\partial_x+v\partial_y)\zeta=0$ at every point and time.

Source: [H. N. Latter and J. Papaloizou, *Local models of astrophysical discs* (§3.4.3, (40)–(41),
pp. 5–6, with $q_Z=0$ and $\zeta=\omega_z$)][latterPapaloizou2017localv1]. -/
theorem IsSolution.absoluteVorticity_transport {Ω q : ℝ} {u v p : (Fin 3 → ℝ) → ℝ}
    (h : IsSolution Ω q Set.univ u v p) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hp : ContDiff ℝ 2 p) (z : Fin 3 → ℝ) :
    let ζ := absoluteVorticity Ω u v
    partialDeriv ζ 2 z + u z * partialDeriv ζ 0 z + v z * partialDeriv ζ 1 z = 0 := by
  intro ζ
  have first {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin 3) :
      HasDerivAt (fun s : ℝ => f (z + s • Pi.single i 1)) (partialDeriv f i z) 0 :=
    hasDerivAt_coordinatePartials_axis isOpen_univ [] i
      (hf.of_le one_le_two).contDiffOn (Set.mem_univ z)
  have second {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (j i : Fin 3) :
      HasDerivAt (fun s : ℝ => partialDeriv f j (z + s • Pi.single i 1))
        (partialDeriv (partialDeriv f j) i z) 0 :=
    hasDerivAt_coordinatePartials_axis isOpen_univ [j] i hf.contDiffOn (Set.mem_univ z)
  have hζ (i : Fin 3) : partialDeriv ζ i z =
      partialDeriv (partialDeriv v 0) i z - partialDeriv (partialDeriv u 1) i z :=
    (((second hv 0 i).const_add (2 * Ω)).sub (second hu 1 i)).deriv
  -- Differentiate the `x` equation in `y` and the `y` equation in `x`.
  have rx : HasDerivAt (fun s : ℝ => 2 * Ω * (q * Ω) * (z + s • Pi.single 1 1 : Fin 3 → ℝ) 0 -
      partialDeriv p 0 (z + s • Pi.single 1 1)) (0 - partialDeriv (partialDeriv p 0) 1 z) 0 :=
    .sub (by simpa using hasDerivAt_const (0 : ℝ) (2 * Ω * (q * Ω) * z 0)) (second hp 0 1)
  have ex := (((((second hu 2 1).add ((first hu 1).mul (second hu 0 1))).add
    ((first hv 1).mul (second hu 1 1))).sub ((first hv 1).const_mul (2 * Ω))).congr_of_eventuallyEq
      (.of_forall fun s => (h.momentum_x (z + s • Pi.single 1 1) trivial).symm)).unique rx
  have ey := (((((second hv 2 0).add ((first hu 0).mul (second hv 0 0))).add
    ((first hv 0).mul (second hv 1 0))).add ((first hu 0).const_mul (2 * Ω))).congr_of_eventuallyEq
      (.of_forall fun s => (h.momentum_y (z + s • Pi.single 0 1) trivial).symm)).unique
        (second hp 1 0).neg
  simp only [zero_smul, add_zero] at ex ey
  have mixed {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin 3) :=
    iterated_partialDeriv_commute f i j z hf
  rw [hζ, hζ, hζ, mixed hv 0 2, mixed hu 1 2, mixed hu 1 0, mixed hv 0 1]
  linear_combination ey - ex + mixed hp 0 1 -
    (2 * Ω + partialDeriv v 0 z - partialDeriv u 1 z) * h.incompressible z trivial

/-- The partial derivatives of a field `b x + c(t) g(k(t) x + ℓ y)`. -/
private lemma partialDeriv_wave {f : (Fin 3 → ℝ) → ℝ} {b ℓ c' k' : ℝ} {c k g g' : ℝ → ℝ}
    {z : Fin 3 → ℝ} (hf : ∀ y, f y = b * y 0 + c (y 2) * g (k (y 2) * y 0 + ℓ * y 1))
    (hg : ∀ s, HasDerivAt g (g' s) s) (hc : HasDerivAt c c' (z 2)) (hk : HasDerivAt k k' (z 2)) :
    let θ := k (z 2) * z 0 + ℓ * z 1
    partialDeriv f 0 z = b + c (z 2) * (g' θ * k (z 2)) ∧
      partialDeriv f 1 z = c (z 2) * (g' θ * ℓ) ∧
      partialDeriv f 2 z = c' * g θ + c (z 2) * (g' θ * (k' * z 0)) := by
  intro θ
  have along (e : Fin 3 → ℝ) : HasDerivAt (fun s : ℝ => f (z + s • e)) (b * e 0 +
      (c' * e 2 * g θ + c (z 2) * (g' θ * (k' * e 2 * z 0 + k (z 2) * e 0 + ℓ * e 1)))) 0 := by
    have hz (j : Fin 3) : HasDerivAt (fun s : ℝ => (z + s • e) j) (e j) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (e j)).const_add (z j)
    have hz0 (j : Fin 3) : z j = (z + (0 : ℝ) • e) j := by simp
    have h := ((hz 0).const_mul b).add ((hc.comp_of_eq 0 (hz 2) (hz0 2)).mul ((hg _).comp 0
      (((hk.comp_of_eq 0 (hz 2) (hz0 2)).mul (hz 0)).add ((hz 1).const_mul ℓ))))
    exact (h.congr_of_eventuallyEq (.of_forall fun s => hf (z + s • e))).congr_deriv (by simp [θ])
  simp [partialDeriv_spec, (along _).deriv]

/-- **Swing and peak amplitude of a shearing wave.** In the planar incompressible shearing sheet
let the rotation rate $\Omega$ and the shear rate $S=q\Omega$ be positive, and let $k_0,\ell,A$ be
real with $\ell A\ne0$. For all real $t$ put

$$
k=k_0+S\ell t,\qquad K=k^2+\ell^2,\qquad \theta=kx+\ell y .
$$

1. The fields

    $$
    (u,v)=(0,-Sx)+\frac{A}{K}(-\ell,k)\sin\theta,\qquad
    p=\frac{2A}{K}\left(\frac{S\ell^2}{K}-\Omega\right)\cos\theta
    $$

    are a solution of the sheet on the whole plane and at all times.
2. Their absolute vertical vorticity $2\Omega+\partial_x v-\partial_y u$ is
   $2\Omega-S+A\cos\theta$.
3. The squared Euclidean norm of $\frac{A}{K}(-\ell,k)$, the coefficient of $\sin\theta$ in the
   velocity, is $A^2/\ell^2$ at the swing time $-k_0/(S\ell)$ and smaller at every other time.

As $\ell\ne0$, no denominator vanishes.

The planar wave is known. Balbus and Hawley obtain it as the planar limit of a wave in three
dimensions, with the radial velocity proportional to $1/K$. They note that it solves the nonlinear
equations, and they refer to earlier work on it. Latter and Papaloizou are cited for the velocity
and vorticity conventions only.

Source: [S. A. Balbus and J. F. Hawley, *An exact, three-dimensional, time-dependent wave solution
in local Keplerian flow* (§4.1, (27) and (30), pp. 8–9, and §4.2, (57)–(58), pp. 12 and 14; their
$k_R$, $m/R$ and $k^2$ are $k$, $\ell$ and $K$ here)][balbusHawley2006wavev1].

Source: [H. N. Latter and J. Papaloizou, *Local models of astrophysical discs* (§3.3, (34)–(36),
p. 5, and §3.4.3, (41), p. 6, with $q_R=-q$ and $q_Z=0$)][latterPapaloizou2017localv1]. -/
theorem shearingWave_swing {Ω q : ℝ} (hΩ : 0 < Ω) (hS : 0 < q * Ω) (k₀ : ℝ) {ℓ A : ℝ}
    (hℓA : ℓ * A ≠ 0) :
    let S := q * Ω
    let k : ℝ → ℝ := fun t => k₀ + S * ℓ * t
    let K : ℝ → ℝ := fun t => k t ^ 2 + ℓ ^ 2
    let θ : (Fin 3 → ℝ) → ℝ := fun z => k (z 2) * z 0 + ℓ * z 1
    let a : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => (A / K t) • !₂[-ℓ, k t]
    let w : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun z =>
      !₂[0, -S * z 0] + Real.sin (θ z) • a (z 2)
    let u : (Fin 3 → ℝ) → ℝ := fun z => w z 0
    let v : (Fin 3 → ℝ) → ℝ := fun z => w z 1
    let p : (Fin 3 → ℝ) → ℝ := fun z =>
      2 * A / K (z 2) * (S * ℓ ^ 2 / K (z 2) - Ω) * Real.cos (θ z)
    IsSolution Ω q Set.univ u v p ∧
      (∀ z, absoluteVorticity Ω u v z = 2 * Ω - S + A * Real.cos (θ z)) ∧
      ‖a (-k₀ / (S * ℓ))‖ ^ 2 = A ^ 2 / ℓ ^ 2 ∧
      ∀ t, t ≠ -k₀ / (S * ℓ) → ‖a t‖ ^ 2 < A ^ 2 / ℓ ^ 2 := by
  intro S k K θ a w u v p
  have hℓ : ℓ ≠ 0 := left_ne_zero_of_mul hℓA
  have hA : A ≠ 0 := right_ne_zero_of_mul hℓA
  have hSℓ : S * ℓ ≠ 0 := mul_ne_zero hS.ne' hℓ
  have hK (t : ℝ) : 0 < K t := by positivity
  let c : ℝ → ℝ := fun t => A / K t
  let γ : ℝ → ℝ := fun t => 2 * c t * (S * ℓ ^ 2 / K t - Ω)
  have hk (t : ℝ) : HasDerivAt k (S * ℓ) t :=
    (((hasDerivAt_id' t).const_mul (S * ℓ)).const_add k₀).congr_deriv (mul_one _)
  have hc (t : ℝ) : HasDerivAt c (-(A * (2 * k t * (S * ℓ))) / K t ^ 2) t :=
    ((hasDerivAt_const t A).div (((hk t).pow 2).add_const (ℓ ^ 2)) (hK t).ne').congr_deriv
      (by simp [K])
  have hCk : ContDiff ℝ 1 k := by fun_prop
  have hCK (r : ℝ) : ContDiff ℝ 1 fun t => r / K t :=
    contDiff_const.div (by fun_prop) fun t => (hK t).ne'
  have hCc : ContDiff ℝ 1 c := hCK A
  have hCγ : ContDiff ℝ 1 γ := (contDiff_const.mul hCc).mul ((hCK _).sub contDiff_const)
  -- Each field is a linear background plus a wave with the phase `θ`.
  have hu (y : Fin 3 → ℝ) : u y = 0 * y 0 + c (y 2) * -ℓ * Real.sin (θ y) := by
    simp [u, w, a, c]
    ring
  have hv (y : Fin 3 → ℝ) : v y = -S * y 0 + c (y 2) * k (y 2) * Real.sin (θ y) := by
    simp [v, w, a, c]
    ring
  have hp (y : Fin 3 → ℝ) : p y = 0 * y 0 + γ (y 2) * Real.cos (θ y) := by
    simp only [p, γ, c]
    ring
  have du (z : Fin 3 → ℝ) := partialDeriv_wave hu Real.hasDerivAt_sin
    ((hc (z 2)).mul_const (-ℓ)) (hk (z 2))
  have dv (z : Fin 3 → ℝ) := partialDeriv_wave hv Real.hasDerivAt_sin
    ((hc (z 2)).mul (hk (z 2))) (hk (z 2))
  have dp (z : Fin 3 → ℝ) := partialDeriv_wave hp Real.hasDerivAt_cos
    (hCγ.differentiable one_ne_zero (z 2)).hasDerivAt (hk (z 2))
  have amplitude (t : ℝ) : ‖a t‖ ^ 2 = A ^ 2 / K t := by
    have := (hK t).ne'
    simp only [a, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  refine ⟨⟨hΩ, isOpen_univ, Set.ordConnected_univ, Set.univ_nonempty, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · exact ContDiff.contDiffOn (by rw [funext hu]; fun_prop)
  · exact ContDiff.contDiffOn (by rw [funext hv]; fun_prop)
  · exact ContDiff.contDiffOn (by rw [funext hp]; fun_prop)
  · intro z _
    obtain ⟨ux, uy, ut⟩ := du z
    have := (hK (z 2)).ne'
    rw [ux, uy, ut, (dp z).1, hu, hv]
    simp only [γ, c, θ]
    field_simp
    simp only [K, S]
    ring
  · intro z _
    obtain ⟨vx, vy, vt⟩ := dv z
    have := (hK (z 2)).ne'
    rw [vx, vy, vt, (dp z).2.1, hu, hv]
    simp only [γ, c, θ, Pi.mul_apply]
    field_simp
    simp only [K]
    ring
  · intro z _
    rw [(du z).1, (dv z).2.1, Pi.mul_apply]
    ring
  · intro z
    have := (hK (z 2)).ne'
    rw [absoluteVorticity, (du z).2.1, (dv z).1]
    simp only [c, θ, Pi.mul_apply]
    field_simp
    simp only [K]
    ring
  · have h0 : k (-k₀ / (S * ℓ)) = 0 := by
      change k₀ + S * ℓ * (-k₀ / (S * ℓ)) = 0
      rw [mul_div_cancel₀ _ hSℓ, add_neg_cancel]
    simp [amplitude, K, h0]
  · intro t ht
    have hkt : k t ≠ 0 := fun h0 => ht ((eq_div_iff hSℓ).mpr (by linear_combination h0))
    rw [amplitude]
    exact div_lt_div_of_pos_left (by positivity) (by positivity)
      (lt_add_of_pos_left _ (by positivity))

end EarthScience.ShearingSheet
