/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.DiracSquare
public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.SystemEstimates

/-!
# From a solution of the Seiberg-Witten equations to the system used in the estimates

The second component of the spinor is differentiated with the connection `A + K`, where `K` is a
fixed connection on the contact plane. All coefficients of the resulting system are fixed smooth
functions.
-/

@[expose] public section

open Bundle Filter Module Set VectorField
open scoped Manifold ContDiff Topology Bundle ComplexConjugate

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

open MathlibExt.Geometry.WeinsteinConjecture3DWanted.Geometry.WeinsteinConjecture3DProblem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Fin 3 → SmoothVectorField I (M := M)} {c : Fin 3 → Fin 3 → Fin 3 → Sm I M}
  {c₁ c₂ h₁₂ h₀₁ h₀₂ : Sm I M} {r : ℝ} {V : Set M} {A K : Fin 3 → Sm I M} {u w : Sm I M}

/- The imaginary unit as a smooth function. -/
local notation "𝐢" => Sm.const I M Complex.I

private theorem Pd_add_left (A K : Fin 3 → Sm I M) (j : Fin 3) (f : Sm I M) :
    Pd X (fun j ↦ A j + K j) j f = Pd X A j f + 𝐢 * K j * f := by
  simp only [Pd]
  ring

private theorem Fc_add (A K : Fin 3 → Sm I M) (i j : Fin 3) :
    Fc X (fun j ↦ A j + K j) c i j = Fc X A c i j + Fc X K c i j := by
  simp only [Fc, map_add, Fin.sum_univ_three]
  ring

private theorem Fc_swap (hanti : ∀ i j k, c i j k = -c j i k) (A : Fin 3 → Sm I M) (i j : Fin 3) :
    Fc X A c i j = -Fc X A c j i := by
  simp only [Fc, Fin.sum_univ_three, hanti i j]
  ring

private theorem Fc_self (hanti : ∀ i j k, c i j k = -c j i k) (A : Fin 3 → Sm I M) (i : Fin 3) :
    Fc X A c i i = 0 := by
  have h := Fc_swap (X := X) hanti A i i
  apply Subtype.ext
  funext x
  have h1 : (Fc X A c i i).1 x = -(Fc X A c i i).1 x := congrFun (congrArg Subtype.val h) x
  exact self_eq_neg.1 h1

/- Coefficient of `w` in the equation for `u`, with the connection `A + K` on `w`. -/
noncomputable def coefUw' (X : Fin 3 → SmoothVectorField I (M := M))
    (c : Fin 3 → Fin 3 → Fin 3 → Sm I M) (c₁ c₂ h₀₁ h₀₂ : Sm I M) (K : Fin 3 → Sm I M) : Sm I M :=
  coefUw X c₁ c₂ h₀₁ h₀₂ - 𝐢 * ∑ k, coefUW c c₁ c₂ k * K k

/- Coefficients of the covariant derivatives of `w` in the equation for `w`, with the connection
`A + K` on `w`. -/
noncomputable def coefWW' (c : Fin 3 → Fin 3 → Fin 3 → Sm I M) (c₁ c₂ : Sm I M)
    (K : Fin 3 → Sm I M) (k : Fin 3) : Sm I M :=
  coefWW c c₁ c₂ k + 2 * 𝐢 * K k

/- Coefficient of `w` in the equation for `w`, with the connection `A + K` on `w`. -/
noncomputable def coefWw' (X : Fin 3 → SmoothVectorField I (M := M))
    (c : Fin 3 → Fin 3 → Fin 3 → Sm I M) (c₁ c₂ h₁₂ : Sm I M) (K : Fin 3 → Sm I M) : Sm I M :=
  coefWw X c₁ c₂ h₁₂ - 𝐢 * ∑ k, coefWW c c₁ c₂ k * K k + ∑ k, (𝐢 * der (X k) (K k) + K k * K k)

private theorem IsSWOn.eq_u' (h : IsSWOn X c c₁ c₂ h₁₂ h₀₁ h₀₂ r V A u w) : ∀ x ∈ V,
    (PLap X A u).1 x = (Sm.const I M (-r) * ((1 - Nm u - Nm w) * u) +
      (∑ k, (coefUU c k * Pd X A k u + coefUW c c₁ c₂ k * Pd X (fun j ↦ A j + K j) k w) +
        h₁₂ * u + coefUw' X c c₁ c₂ h₀₁ h₀₂ K * w)).1 x := by
  intro x hx
  rw [h.PLap_u x hx]
  simp only [Pd_add_left, coefUw', Fin.sum_univ_three, Sm.add_apply, Sm.mul_apply, Sm.sub_apply,
    Sm.const_apply, Sm.one_apply]
  ring

private theorem PLap_add_left (A K : Fin 3 → Sm I M) (f : Sm I M) :
    PLap X (fun j ↦ A j + K j) f = PLap X A f + ∑ j, (2 * 𝐢 * K j * Pd X A j f +
      (𝐢 * der (X j) (K j) + 𝐢 * 𝐢 * (K j * K j)) * f) := by
  have h : ∀ j, Pd X (fun j ↦ A j + K j) j (Pd X (fun j ↦ A j + K j) j f) =
      Pd X A j (Pd X A j f) + (2 * 𝐢 * K j * Pd X A j f +
        (𝐢 * der (X j) (K j) + 𝐢 * 𝐢 * (K j * K j)) * f) := by
    intro j
    rw [Pd_add_left, Pd_add_left, Pd_add]
    have h1 : Pd X A j (𝐢 * K j * f) = 𝐢 * K j * Pd X A j f + 𝐢 * der (X j) (K j) * f := by
      rw [Pd_mul, Derivation.leibniz, der_const, smul_zero, add_zero, smul_eq_mul]
    rw [h1]
    ring
  simp only [PLap, h, Finset.sum_add_distrib]

private theorem IsSWOn.eq_w' (h : IsSWOn X c c₁ c₂ h₁₂ h₀₁ h₀₂ r V A u w) : ∀ x ∈ V,
    (PLap X (fun j ↦ A j + K j) w).1 x = (Sm.const I M r * ((1 + Nm u + Nm w) * w) +
      (∑ k, (coefWU c k * Pd X A k u + coefWW' c c₁ c₂ K k * Pd X (fun j ↦ A j + K j) k w) +
        coefWu h₀₁ h₀₂ * u + coefWw' X c c₁ c₂ h₁₂ K * w)).1 x := by
  intro x hx
  rw [PLap_add_left, Sm.add_apply, h.PLap_w x hx]
  have h2 : (2 : Sm I M).1 x = 2 := rfl
  simp only [Pd_add_left, coefWw', coefWW', Fin.sum_univ_three, Sm.add_apply, Sm.mul_apply,
    Sm.sub_apply, Sm.const_apply, Sm.one_apply, h2]
  ring_nf
  simp only [Complex.I_sq]
  ring_nf

/- Bounds by `B` for the listed structure, connection, curvature and equation coefficients and for
the specified derivatives along the fields. -/
structure CoefBounds (X : Fin 3 → SmoothVectorField I (M := M))
    (c : Fin 3 → Fin 3 → Fin 3 → Sm I M) (c₁ c₂ h₁₂ h₀₁ h₀₂ : Sm I M) (K : Fin 3 → Sm I M)
    (B : ℝ) : Prop where
  /- The structure functions are bounded. -/
  bc : ∀ i j k x, ‖(c i j k).1 x‖ ≤ B
  /- The first derivatives of the structure functions are bounded. -/
  bc' : ∀ l i j k x, ‖(der (X l) (c i j k)).1 x‖ ≤ B
  /- The coefficient `c₁` is bounded. -/
  bc₁ : ∀ x, ‖c₁.1 x‖ ≤ B
  /- The coefficient `c₂` is bounded. -/
  bc₂ : ∀ x, ‖c₂.1 x‖ ≤ B
  /- The coefficient `h₁₂` is bounded. -/
  bh₁₂ : ∀ x, ‖h₁₂.1 x‖ ≤ B
  /- The coefficient `h₀₁` is bounded. -/
  bh₀₁ : ∀ x, ‖h₀₁.1 x‖ ≤ B
  /- The coefficient `h₀₂` is bounded. -/
  bh₀₂ : ∀ x, ‖h₀₂.1 x‖ ≤ B
  /- The first derivatives of `h₁₂` are bounded. -/
  bh₁₂' : ∀ l x, ‖(der (X l) h₁₂).1 x‖ ≤ B
  /- The first derivatives of `h₀₁` are bounded. -/
  bh₀₁' : ∀ l x, ‖(der (X l) h₀₁).1 x‖ ≤ B
  /- The first derivatives of `h₀₂` are bounded. -/
  bh₀₂' : ∀ l x, ‖(der (X l) h₀₂).1 x‖ ≤ B
  /- The connection coefficients `K` are bounded. -/
  bK : ∀ j x, ‖(K j).1 x‖ ≤ B
  /- The curvature of the connection `K` is bounded. -/
  bF : ∀ i j x, ‖(Fc X K c i j).1 x‖ ≤ B
  /- The first derivatives of the curvature of the connection `K` are bounded. -/
  bF' : ∀ l i j x, ‖(der (X l) (Fc X K c i j)).1 x‖ ≤ B
  /- The coefficients `coefUU` are bounded. -/
  buu : ∀ k x, ‖(coefUU c k).1 x‖ ≤ B
  /- The first derivatives of the coefficients `coefUU` are bounded. -/
  buu' : ∀ l k x, ‖(der (X l) (coefUU c k)).1 x‖ ≤ B
  /- The coefficients `coefUW` are bounded. -/
  buW : ∀ k x, ‖(coefUW c c₁ c₂ k).1 x‖ ≤ B
  /- The first derivatives of the coefficients `coefUW` are bounded. -/
  buW' : ∀ l k x, ‖(der (X l) (coefUW c c₁ c₂ k)).1 x‖ ≤ B
  /- The coefficient `coefUw'` is bounded. -/
  buw : ∀ x, ‖(coefUw' X c c₁ c₂ h₀₁ h₀₂ K).1 x‖ ≤ B
  /- The first derivatives of the coefficient `coefUw'` are bounded. -/
  buw' : ∀ l x, ‖(der (X l) (coefUw' X c c₁ c₂ h₀₁ h₀₂ K)).1 x‖ ≤ B
  /- The coefficients `coefWU` are bounded. -/
  bwU : ∀ k x, ‖(coefWU c k).1 x‖ ≤ B
  /- The first derivatives of the coefficients `coefWU` are bounded. -/
  bwU' : ∀ l k x, ‖(der (X l) (coefWU c k)).1 x‖ ≤ B
  /- The coefficients `coefWW'` are bounded. -/
  bwW : ∀ k x, ‖(coefWW' c c₁ c₂ K k).1 x‖ ≤ B
  /- The first derivatives of the coefficients `coefWW'` are bounded. -/
  bwW' : ∀ l k x, ‖(der (X l) (coefWW' c c₁ c₂ K k)).1 x‖ ≤ B
  /- The coefficient `coefWu` is bounded. -/
  bwu : ∀ x, ‖(coefWu h₀₁ h₀₂).1 x‖ ≤ B
  /- The first derivatives of the coefficient `coefWu` are bounded. -/
  bwu' : ∀ l x, ‖(der (X l) (coefWu h₀₁ h₀₂)).1 x‖ ≤ B
  /- The coefficient `coefWw'` is bounded. -/
  bww : ∀ x, ‖(coefWw' X c c₁ c₂ h₁₂ K).1 x‖ ≤ B
  /- The first derivatives of the coefficient `coefWw'` are bounded. -/
  bww' : ∀ l x, ‖(der (X l) (coefWw' X c c₁ c₂ h₁₂ K)).1 x‖ ≤ B

omit [IsManifold I ∞ M] in
private theorem norm_conj_apply (f : Sm I M) (x : M) : ‖(Sm.conj f).1 x‖ = ‖f.1 x‖ := by
  rw [Sm.conj_apply, Complex.norm_conj]

section Curvature

variable (h : IsSWOn X c c₁ c₂ h₁₂ h₀₁ h₀₂ r V A u w) (hanti : ∀ i j k, c i j k = -c j i k)
  (hr : 0 ≤ r) (hK : ∀ j, Sm.conj (K j) = K j) {B : ℝ}
  (hB : CoefBounds X c c₁ c₂ h₁₂ h₀₁ h₀₂ K B)

include h hanti hr hB

/- Bound for the curvature. -/
private theorem norm_Fc_le (i j : Fin 3) : ∀ x ∈ V,
    ‖(Fc X A c i j).1 x‖ ≤ r * (1 + ‖u.1 x‖ ^ 2 + ‖w.1 x‖ ^ 2) + B := by
  intro x hx
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB.bh₁₂ x)
  have hrr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr]
  have hS : 0 ≤ r * (1 + ‖u.1 x‖ ^ 2 + ‖w.1 x‖ ^ 2) := by positivity
  have hneg : ∀ i j, ‖(Fc X A c i j).1 x‖ = ‖(Fc X A c j i).1 x‖ := by
    intro i j
    rw [Fc_swap hanti A i j, Sm.neg_apply, norm_neg]
  have h0 : ∀ i, ‖(Fc X A c i i).1 x‖ ≤ r * (1 + ‖u.1 x‖ ^ 2 + ‖w.1 x‖ ^ 2) + B := by
    intro i
    rw [Fc_self hanti A i, Sm.zero_apply, norm_zero]
    linarith
  have h12 : ‖(Fc X A c 1 2).1 x‖ ≤ r * (1 + ‖u.1 x‖ ^ 2 + ‖w.1 x‖ ^ 2) + B := by
    rw [h.curv₁₂ x hx, Nm_apply, Nm_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hB.bh₁₂ x))
    rw [norm_mul, norm_neg, hrr]
    refine mul_le_mul_of_nonneg_left ?_ hr
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg ‖u.1 x‖, sq_nonneg ‖w.1 x‖]
  have hmix : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖(Sm.conj u).1 x * w.1 x + z * ((Sm.conj w).1 x * u.1 x)‖ ≤
      1 + ‖u.1 x‖ ^ 2 + ‖w.1 x‖ ^ 2 := by
    intro z hz
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_conj_apply, norm_conj_apply]
    have h1 : ‖z‖ * (‖w.1 x‖ * ‖u.1 x‖) ≤ 1 * (‖w.1 x‖ * ‖u.1 x‖) :=
      mul_le_mul_of_nonneg_right hz (by positivity)
    nlinarith [sq_nonneg (‖u.1 x‖ - ‖w.1 x‖)]
  have h01 : ‖(Fc X A c 0 1).1 x‖ ≤ r * (1 + ‖u.1 x‖ ^ 2 + ‖w.1 x‖ ^ 2) + B := by
    rw [h.curv₀₁ x hx]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hB.bh₀₁ x))
    rw [norm_mul, hrr]
    refine mul_le_mul_of_nonneg_left ?_ hr
    simpa using hmix 1 (by simp)
  have h02 : ‖(Fc X A c 0 2).1 x‖ ≤ r * (1 + ‖u.1 x‖ ^ 2 + ‖w.1 x‖ ^ 2) + B := by
    rw [h.curv₀₂ x hx]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hB.bh₀₂ x))
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, hrr]
    refine mul_le_mul_of_nonneg_left ?_ hr
    simpa [sub_eq_add_neg] using hmix (-1) (by simp)
  have h10 := hneg 1 0
  have h20 := hneg 2 0
  have h21 := hneg 2 1
  fin_cases i <;> fin_cases j
  · exact h0 0
  · exact h01
  · exact h02
  · exact h10 ▸ h01
  · exact h0 1
  · exact h12
  · exact h20 ▸ h02
  · exact h21 ▸ h12
  · exact h0 2

include hK

/- Bound for the derivatives of the curvature. -/
private theorem norm_der_Fc_le (l i j : Fin 3) : ∀ x ∈ V,
    ‖(der (X l) (Fc X A c i j)).1 x‖ ≤
      2 * r * (‖u.1 x‖ + ‖w.1 x‖) * (n1 X A u x + n1 X (fun j ↦ A j + K j) w x) +
        2 * r * B * ‖u.1 x‖ * ‖w.1 x‖ + B := by
  intro x hx
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB.bh₁₂ x)
  have hrr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr]
  set p := n1 X A u x with hp
  set q := n1 X (fun j ↦ A j + K j) w x with hq
  have p0 : 0 ≤ p := n1_nonneg u x
  have q0 : 0 ≤ q := n1_nonneg w x
  have a0 := norm_nonneg (u.1 x)
  have b0 := norm_nonneg (w.1 x)
  have hA' : ∀ j, Sm.conj (A j + K j) = A j + K j := by
    intro j
    have e : Sm.conj (A j + K j) = Sm.conj (A j) + Sm.conj (K j) := by
      apply Subtype.ext
      funext y
      simp only [Sm.conj_apply, Sm.add_apply, map_add]
    rw [e, h.real, hK]
  have hT : 0 ≤ 2 * r * (‖u.1 x‖ + ‖w.1 x‖) * (p + q) + 2 * r * B * ‖u.1 x‖ * ‖w.1 x‖ := by
    positivity
  have hneg : ∀ i j, ‖(der (X l) (Fc X A c i j)).1 x‖ = ‖(der (X l) (Fc X A c j i)).1 x‖ := by
    intro i j
    rw [Fc_swap hanti A i j, map_neg, Sm.neg_apply, norm_neg]
  have h0 : ∀ i, ‖(der (X l) (Fc X A c i i)).1 x‖ ≤
      2 * r * (‖u.1 x‖ + ‖w.1 x‖) * (p + q) + 2 * r * B * ‖u.1 x‖ * ‖w.1 x‖ + B := by
    intro i
    rw [Fc_self hanti A i, map_zero, Sm.zero_apply, norm_zero]
    linarith
  have hconst : ∀ (z : ℂ) (f : Sm I M), (der (X l) (Sm.const I M z * f)).1 x =
      z * (der (X l) f).1 x := by
    intro z f
    rw [der_mul_apply, der_const, Sm.const_apply, Sm.zero_apply, mul_zero, add_zero]
  have h12 : ‖(der (X l) (Fc X A c 1 2)).1 x‖ ≤
      2 * r * (‖u.1 x‖ + ‖w.1 x‖) * (p + q) + 2 * r * B * ‖u.1 x‖ * ‖w.1 x‖ + B := by
    have e := der_congr (X l) h.isOpen (f := Fc X A c 1 2)
      (g := Sm.const I M (-r) * (1 + Sm.const I M (-1) * Nm u + Nm w) + h₁₂) (fun y hy ↦ by
        rw [h.curv₁₂ y hy]
        simp only [Sm.add_apply, Sm.mul_apply, Sm.const_apply, Sm.one_apply]
        ring) x hx
    rw [e, map_add, Sm.add_apply, hconst, map_add, map_add, Derivation.map_one_eq_zero, zero_add,
      Sm.add_apply, hconst]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hB.bh₁₂' l x))
    rw [norm_mul, norm_neg, hrr]
    have e1 := norm_der_Nm_le (X := X) h.real l u x
    have e2 := norm_der_Nm_le (X := X) (A := fun j ↦ A j + K j) hA' l w x
    have e3 : ‖-1 * (der (X l) (Nm u)).1 x + (der (X l) (Nm w)).1 x‖ ≤
        2 * ‖u.1 x‖ * p + 2 * ‖w.1 x‖ * q := by
      refine (norm_add_le _ _).trans (add_le_add ?_ e2)
      rw [norm_mul, norm_neg, norm_one, one_mul]
      exact e1
    have e4 := mul_le_mul_of_nonneg_left e3 hr
    have e5 : 0 ≤ 2 * r * B * ‖u.1 x‖ * ‖w.1 x‖ := by positivity
    have e6 : 0 ≤ r * (‖u.1 x‖ * q) := by positivity
    have e7 : 0 ≤ r * (‖w.1 x‖ * p) := by positivity
    linarith
  -- the derivative of `ū w`
  have hmix : ‖(der (X l) (Sm.conj u * w)).1 x‖ ≤
      ‖w.1 x‖ * p + ‖u.1 x‖ * q + B * ‖u.1 x‖ * ‖w.1 x‖ := by
    rw [der_conj_mul h.real, Sm.add_apply, Sm.mul_apply, Sm.mul_apply]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_conj_apply, norm_conj_apply]
    have e1 := norm_Pd_le (X := X) (A := A) l u x
    have e2 : ‖(Pd X A l w).1 x‖ ≤ q + B * ‖w.1 x‖ := by
      have e3 := norm_Pd_le_of_diff (X := X) (A := A) (A' := fun j ↦ A j + K j) (B := B) (x := x)
        l w (by simpa using hB.bK l x)
      exact e3.trans (add_le_add (norm_Pd_le (X := X) (A := fun j ↦ A j + K j) l w x) le_rfl)
    have e4 := mul_le_mul_of_nonneg_right e1 b0
    have e5 := mul_le_mul_of_nonneg_left e2 a0
    linarith
  have hmix' : ‖(der (X l) (Sm.conj w * u)).1 x‖ ≤
      ‖w.1 x‖ * p + ‖u.1 x‖ * q + B * ‖u.1 x‖ * ‖w.1 x‖ := by
    have e : Sm.conj w * u = Sm.conj (Sm.conj u * w) := by
      apply Subtype.ext
      funext y
      simp only [Sm.conj_apply, Sm.mul_apply, map_mul, Complex.conj_conj]
      ring
    rw [e, der_conj, norm_conj_apply]
    exact hmix
  have hfin : r * ((‖w.1 x‖ * p + ‖u.1 x‖ * q + B * ‖u.1 x‖ * ‖w.1 x‖) +
      (‖w.1 x‖ * p + ‖u.1 x‖ * q + B * ‖u.1 x‖ * ‖w.1 x‖)) ≤
      2 * r * (‖u.1 x‖ + ‖w.1 x‖) * (p + q) + 2 * r * B * ‖u.1 x‖ * ‖w.1 x‖ := by
    have e6 : 0 ≤ r * (‖u.1 x‖ * p) := by positivity
    have e7 : 0 ≤ r * (‖w.1 x‖ * q) := by positivity
    linarith
  have h01 : ‖(der (X l) (Fc X A c 0 1)).1 x‖ ≤
      2 * r * (‖u.1 x‖ + ‖w.1 x‖) * (p + q) + 2 * r * B * ‖u.1 x‖ * ‖w.1 x‖ + B := by
    have e := der_congr (X l) h.isOpen (f := Fc X A c 0 1)
      (g := Sm.const I M r * (Sm.conj u * w + Sm.conj w * u) + h₀₁) (fun y hy ↦ by
        rw [h.curv₀₁ y hy]
        simp only [Sm.add_apply, Sm.mul_apply, Sm.const_apply]) x hx
    rw [e, map_add, Sm.add_apply, hconst, map_add, Sm.add_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hB.bh₀₁' l x))
    rw [norm_mul, hrr]
    exact (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add hmix hmix')) hr).trans hfin
  have h02 : ‖(der (X l) (Fc X A c 0 2)).1 x‖ ≤
      2 * r * (‖u.1 x‖ + ‖w.1 x‖) * (p + q) + 2 * r * B * ‖u.1 x‖ * ‖w.1 x‖ + B := by
    have e := der_congr (X l) h.isOpen (f := Fc X A c 0 2)
      (g := Sm.const I M (-Complex.I * r) * (Sm.conj u * w + Sm.const I M (-1) * (Sm.conj w * u)) +
        h₀₂) (fun y hy ↦ by
        rw [h.curv₀₂ y hy]
        simp only [Sm.add_apply, Sm.mul_apply, Sm.const_apply]
        ring) x hx
    rw [e, map_add, Sm.add_apply, hconst, map_add, Sm.add_apply, hconst]
    refine (norm_add_le _ _).trans (add_le_add ?_ (hB.bh₀₂' l x))
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, hrr]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hmix ?_)) hr).trans hfin
    rw [norm_mul, norm_neg, norm_one, one_mul]
    exact hmix'
  have h10 := hneg 1 0
  have h20 := hneg 2 0
  have h21 := hneg 2 1
  fin_cases i <;> fin_cases j
  · exact h0 0
  · exact h01
  · exact h02
  · exact h10 ▸ h01
  · exact h0 1
  · exact h12
  · exact h20 ▸ h02
  · exact h21 ▸ h12
  · exact h0 2

end Curvature

/- **Local solutions satisfy the assumptions of the a priori estimates.** For `r ≥ 0`, real `K`,
antisymmetric structure functions and coefficient bounds `CoefBounds` with `B ≥ 1`, a solution on
`V` gives an `EstSystem` with bound `3 B`, connection `A` on `u` and connection `A + K` on `w`. -/
theorem IsSWOn.estSystem (h : IsSWOn X c c₁ c₂ h₁₂ h₀₁ h₀₂ r V A u w)
    (hanti : ∀ i j k, c i j k = -c j i k) (hr : 0 ≤ r) (hK : ∀ j, Sm.conj (K j) = K j) {B : ℝ}
    (hB1 : 1 ≤ B) (hB : CoefBounds X c c₁ c₂ h₁₂ h₀₁ h₀₂ K B) :
    EstSystem X r (3 * B) V A (fun j ↦ A j + K j) u w := by
  have hB0 : 0 ≤ B := by linarith
  have hle : B ≤ 3 * B := by linarith
  have hle2 : B + B ≤ 3 * B := by linarith
  refine ⟨h.isOpen, by linarith, h.real, fun j ↦ ?_, fun j x ↦ ?_, ⟨c, h.structure_eq,
    fun i j k x ↦ (hB.bc i j k x).trans hle, fun l i j k x ↦ (hB.bc' l i j k x).trans hle,
    fun i j x hx ↦ (norm_Fc_le h hanti hr hB i j x hx).trans (by linarith),
    fun i j x hx ↦ ?_, fun l i j x hx ↦ ?_, fun l i j x hx ↦ ?_⟩, ?_, ?_, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · apply Subtype.ext
    funext y
    have e1 : conj ((A j).1 y) = (A j).1 y := congrFun (congrArg Subtype.val (h.real j)) y
    have e2 : conj ((K j).1 y) = (K j).1 y := congrFun (congrArg Subtype.val (hK j)) y
    simp only [Sm.conj_apply, Sm.add_apply, map_add, e1, e2]
  · rw [Sm.add_apply, add_sub_cancel_left]
    exact (hB.bK j x).trans hle
  · rw [Fc_add, Sm.add_apply]
    refine (norm_add_le _ _).trans ((add_le_add (norm_Fc_le h hanti hr hB i j x hx)
      (hB.bF i j x)).trans ?_)
    linarith
  · refine (norm_der_Fc_le h hanti hr hK hB l i j x hx).trans ?_
    have : 0 ≤ r * B * ‖u.1 x‖ * ‖w.1 x‖ := by positivity
    linarith
  · rw [Fc_add, map_add, Sm.add_apply]
    refine (norm_add_le _ _).trans ((add_le_add (norm_der_Fc_le h hanti hr hK hB l i j x hx)
      (hB.bF' l i j x)).trans ?_)
    have : 0 ≤ r * B * ‖u.1 x‖ * ‖w.1 x‖ := by positivity
    linarith
  · exact ⟨coefUU c, coefUW c c₁ c₂, h₁₂, coefUw' X c c₁ c₂ h₀₁ h₀₂ K,
      fun k x ↦ (hB.buu k x).trans hle, fun k x ↦ (hB.buW k x).trans hle,
      fun x ↦ (hB.bh₁₂ x).trans hle, fun x ↦ (hB.buw x).trans hle,
      fun l k x ↦ (hB.buu' l k x).trans hle, fun l k x ↦ (hB.buW' l k x).trans hle,
      fun l x ↦ (hB.bh₁₂' l x).trans hle, fun l x ↦ (hB.buw' l x).trans hle, h.eq_u'⟩
  · exact ⟨coefWU c, coefWW' c c₁ c₂ K, coefWu h₀₁ h₀₂, coefWw' X c c₁ c₂ h₁₂ K,
      fun k x ↦ (hB.bwU k x).trans hle, fun k x ↦ (hB.bwW k x).trans hle,
      fun x ↦ (hB.bwu x).trans hle, fun x ↦ (hB.bww x).trans hle,
      fun l k x ↦ (hB.bwU' l k x).trans hle, fun l k x ↦ (hB.bwW' l k x).trans hle,
      fun l x ↦ (hB.bwu' l x).trans hle, fun l x ↦ (hB.bww' l x).trans hle, h.eq_w'⟩
  · have hP : ∀ j, ‖(Pd X A j w).1 x‖ ≤ n1 X (fun j ↦ A j + K j) w x + B * ‖w.1 x‖ := fun j ↦
      (norm_Pd_le_of_diff (X := X) (A := A) (A' := fun j ↦ A j + K j) (B := B) (x := x) j w
        (by simpa using hB.bK j x)).trans
        (add_le_add (norm_Pd_le (X := X) (A := fun j ↦ A j + K j) j w x) le_rfl)
    have e : ‖(Pd X A 0 u).1 x‖ = ‖Complex.I * (Pd X A 0 u).1 x‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
    rw [e, h.dirac₁ x hx]
    have e1 : ‖(Pd X A 1 w).1 x - Complex.I * (Pd X A 2 w).1 x‖ ≤
        ‖(Pd X A 1 w).1 x‖ + ‖(Pd X A 2 w).1 x‖ := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_I, one_mul]
    have e2 : ‖c₁.1 x * w.1 x‖ ≤ B * ‖w.1 x‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB.bc₁ x) (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    linarith [hP 1, hP 2]
  · have hP := (norm_Pd_le_of_diff (X := X) (A := A) (A' := fun j ↦ A j + K j) (B := B) (x := x) 0 w
        (by simpa using hB.bK 0 x)).trans
        (add_le_add (norm_Pd_le (X := X) (A := fun j ↦ A j + K j) 0 w x) le_rfl)
    rw [h.dirac₂ x hx]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    have e := mul_le_mul_of_nonneg_right (hB.bc₂ x) (norm_nonneg (w.1 x))
    have e2 : 0 ≤ B * ‖w.1 x‖ := by positivity
    linarith

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
