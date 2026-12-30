/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.ODE.PlanarHopf
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import MathlibExt.Analysis.Calculus.TaylorLittleoRemainder
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Operator.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# From a real planar vector field to the Hopf normal form

The eigenchart is normalized so that its first coordinate is the real part of the complex
amplitude. The Taylor tensors are taken *before* changing coordinates. Thus the third-order
terms retain two parameter derivatives even though the eigenchart is only four times
differentiable. Splitting each real-linear slot into its complex-linear and conjugate-linear
parts turns the real Taylor polynomial into the complex Taylor field.
-/

public noncomputable section

open Asymptotics Complex Filter
open scoped ComplexConjugate ContDiff Topology

namespace PlanarHopf

private abbrev Plane := ℝ × ℝ
private abbrev Space := Plane × ℝ
private abbrev Field := Space → Plane
private abbrev Tensor (n : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin n => ℂ) ℂ

private def diagonal {n : ℕ} (D : Tensor n) (z : ℂ) := D fun _ => z

private def slot {n : ℕ} (D : Tensor (n + 1)) (s : ℂ) : Tensor n :=
  (2⁻¹ : ℂ) • (D.curryLeft 1 + s • D.curryLeft I)

private theorem diagonal_zero (D : Tensor 0) (z : ℂ) : diagonal D z = D 0 := by
  unfold diagonal
  congr 1
  exact Subsingleton.elim _ _

private theorem diagonal_succ {n : ℕ} (D : Tensor (n + 1)) (z : ℂ) :
    diagonal D z = z * diagonal (slot D (-I)) z + conj z * diagonal (slot D I) z := by
  let v (_ : Fin n) := z
  have he : z = z.re • (1 : ℂ) + z.im • I := by simp [real_smul]
  have hd : diagonal D z = D.curryLeft z v := by
    unfold diagonal
    rw [ContinuousMultilinearMap.curryLeft_apply]
    exact congrArg D (Fin.cons_self_tail (fun _ : Fin (n + 1) => z)).symm
  rw [hd]
  conv_lhs => rw [he, map_add, map_smul, map_smul]
  simp only [diagonal, slot, add_apply, smul_apply, smul_eq_mul, real_smul, v]
  rw [show z = (z.re : ℂ) + z.im * I by simp, map_add, map_mul, conj_ofReal, conj_ofReal, conj_I]
  ring_nf
  simp [I_sq]

-- Coefficient of z^j times the conjugate to the complementary power in the diagonal.
private def coeff : (n : ℕ) → Tensor n → ℕ → ℂ
  | 0, D, j => if j = 0 then D 0 else 0
  | n + 1, D, 0 => coeff n (slot D I) 0
  | n + 1, D, j + 1 => coeff n (slot D (-I)) j + coeff n (slot D I) (j + 1)

private def jet (D : Tensor 2) (T : Tensor 3) (j k : ℕ) : ℂ :=
  if j + k = 2 then ((j.factorial * k.factorial : ℕ) : ℂ) / 2 * coeff 2 D j else
  if j + k = 3 then ((j.factorial * k.factorial : ℕ) : ℂ) / 6 * coeff 3 T j else 0

private theorem jet_eval (l : ℂ) (D : Tensor 2) (T : Tensor 3) (z : ℂ) :
    taylorField l (jet D T) z = l * z + diagonal D z / 2 + diagonal T z / 6 := by
  rw [taylorField_apply]
  simp only [diagonal_succ (n := 2), diagonal_succ (n := 1), diagonal_succ (n := 0), diagonal_zero]
  norm_num [jet, coeff, Nat.factorial]
  ring

private abbrev Regular {n : ℕ} (D : ℝ → Tensor n) :=
  ∀ v, ContDiffAt ℝ 2 (fun u => D u v) 0

private theorem slot_regular {n : ℕ} {D : ℝ → Tensor (n + 1)} (h : Regular D) (s : ℂ) :
    Regular (fun u => slot (D u) s) := fun v =>
  contDiffAt_const.mul ((h (Fin.cons 1 v)).add (contDiffAt_const.mul (h (Fin.cons I v))))

private theorem coeff_regular_of_tensor (n : ℕ) (D : ℝ → Tensor n) (h : Regular D) (j : ℕ) :
    ContDiffAt ℝ 2 (fun u => coeff n (D u) j) 0 := by
  induction n generalizing j with
  | zero => cases j <;> first | exact h 0 | exact contDiffAt_const
  | succ n ih =>
    cases j with
    | zero => exact ih _ (slot_regular h I) 0
    | succ j => exact (ih _ (slot_regular h (-I)) j).add (ih _ (slot_regular h I) (j + 1))

/-- **State Jacobian along the equilibrium branch.** In the order $(x,\mu)$, the state block
of the derivative is $A(\mu)v=DF(0,\mu)[(v,0)]$.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5,
Lemma 3.6)][kuznetsov2004elements] (not read; unverified). -/
@[expose] def stateJacobian (F : (ℝ × ℝ) × ℝ → ℝ × ℝ) (u : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (fderiv ℝ F (0, u)).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)

private abbrev EndPlane := Plane →L[ℝ] Plane
private def a (A : EndPlane) := (A (1, 0)).1
private def b (A : EndPlane) := (A (0, 1)).1
private def c (A : EndPlane) := (A (1, 0)).2
private def d (A : EndPlane) := (A (0, 1)).2
private def center (A : EndPlane) := (a A + d A) / 2
private def rad (A : EndPlane) := a A * d A - b A * c A - (center A) ^ 2
private def freq (A : EndPlane) := Real.sqrt (rad A)

/-- **Planar characteristic equation.** A complex number $\lambda$ is a root precisely when
$\lambda^2-(a+d)\lambda+ad-bc=0$ for the real matrix with rows $(a,b)$ and $(c,d)$.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5,
Lemma 3.6)][kuznetsov2004elements] (not read; unverified). -/
@[expose] def IsPlanarRoot (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (l : ℂ) : Prop :=
  l ^ 2 - ↑((A (1, 0)).1 + (A (0, 1)).2) * l +
    ↑((A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2) = 0

/-- **Complexification of the real linearization.** The matrix acting on complex column vectors
has columns $A(1,0)$ and $A(0,1)$, with the four real entries embedded in $\mathbb C$.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5,
Lemma 3.6)][kuznetsov2004elements] (not read; unverified). -/
@[expose] def complexMatrix (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![↑(A (1, 0)).1, ↑(A (0, 1)).1; ↑(A (1, 0)).2, ↑(A (0, 1)).2]

/-- **Spectral meaning of the quadratic equation.** The identity
$\lambda^2-\operatorname{tr}(A)\lambda+\det(A)=0$ is equivalent to $\lambda$ being an eigenvalue
of the complexified real linear map, not just a formal condition on the entries.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5,
Lemma 3.6)][kuznetsov2004elements] (not read; unverified). -/
theorem isPlanarRoot_iff_hasEigenvalue {A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {l : ℂ} :
    IsPlanarRoot A l ↔ Module.End.HasEigenvalue (complexMatrix A).toLin' l := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    Matrix.charpoly_fin_two, Polynomial.IsRoot.def]
  unfold IsPlanarRoot complexMatrix
  simp [Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]

/-- **Positive-frequency branch.** For $s=\operatorname{tr}(A)/2$, the chosen root is
$\lambda=s+i\sqrt{\det(A)-s^2}$ where the radicand is positive.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5,
Lemma 3.6)][kuznetsov2004elements] (not read; unverified). -/
def positiveRoot (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : ℂ := ⟨center A, freq A⟩

private theorem matrix_apply (A : EndPlane) (x : Plane) :
    A x = (a A * x.1 + b A * x.2, c A * x.1 + d A * x.2) := by
  have hv : x = x.1 • ((1, 0) : Plane) + x.2 • ((0, 1) : Plane) := by ext <;> simp
  conv_lhs => rw [hv, map_add, map_smul, map_smul]
  ext <;> simp [a, b, c, d, mul_comm]

private theorem crit_rad {A : EndPlane} {w : ℝ} (hw : 0 < w) (h : IsPlanarRoot A (w * I)) :
    center A = 0 ∧ rad A = w ^ 2 := by
  change (↑w * I) ^ 2 - ↑(a A + d A) * (↑w * I) + ↑(a A * d A - b A * c A) = 0 at h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [sq, mul_re, mul_im] at hr hi
  have ht : a A + d A = 0 := hi.resolve_right hw.ne'
  have hs : center A = 0 := by simp [center, ht]
  refine ⟨hs, ?_⟩
  unfold rad
  rw [hs]
  linarith [hr]

private theorem nonzero_entry {A : EndPlane} (hp : 0 < rad A) : b A ≠ 0 := by
  intro hb
  simp only [rad, hb, zero_mul, sub_zero, center] at hp
  nlinarith [sq_nonneg (a A - d A)]

/-- **Real eigenchart from complex amplitude to state.** With $s=(a+d)/2$ and
$t=\sqrt{ad-bc-s^2}$, put $P(u+iv)=(u,((s-a)u-tv)/b)$. The first column is normalized to
have first component one; the minus sign before $t$ chooses the positive-frequency eigenvalue.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5,
Lemma 3.6)][kuznetsov2004elements] (not read; unverified). -/
def realChart (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : ℂ →L[ℝ] (ℝ × ℝ) :=
  reCLM.prod 0 + ((center A - a A) / b A) • (0 : ℂ →L[ℝ] ℝ).prod reCLM -
    (freq A / b A) • (0 : ℂ →L[ℝ] ℝ).prod imCLM

/-- **Complex amplitude from state.** The inverse chart is
$B(x,y)=x+i((s-a)x-by)/t$ when $t=\sqrt{\det A-s^2}>0$.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5,
Lemma 3.6)][kuznetsov2004elements] (not read; unverified). -/
def complexChart (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] ℂ :=
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  ofRealCLM.comp X + ((center A - a A) / freq A) • (I • ofRealCLM.comp X) -
    (b A / freq A) • (I • ofRealCLM.comp Y)

private theorem real_apply (A : EndPlane) (z : ℂ) : realChart A z =
    (z.re, ((center A - a A) * z.re - freq A * z.im) / b A) := by
  simp [realChart, div_eq_mul_inv]
  ring

private theorem complex_apply (A : EndPlane) (x : Plane) : complexChart A x =
    ⟨x.1, ((center A - a A) * x.1 - b A * x.2) / freq A⟩ := by
  by_cases ht : freq A = 0
  · apply Complex.ext <;> simp [complexChart, ht]
  · apply Complex.ext <;> simp [complexChart, mul_re, mul_im]
    field_simp

private theorem inverse_charts {A : EndPlane} (hp : 0 < rad A) :
    Function.LeftInverse (complexChart A) (realChart A) ∧
    Function.RightInverse (complexChart A) (realChart A) := by
  have hb := nonzero_entry hp
  have ht : freq A ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  constructor
  · intro z
    rw [complex_apply, real_apply]
    apply Complex.ext <;> dsimp
    field_simp
    ring
  · intro x
    rw [real_apply, complex_apply]
    apply Prod.ext <;> dsimp
    field_simp
    ring

private theorem intertwines {A : EndPlane} (hp : 0 < rad A) (z : ℂ) :
    A (realChart A z) = realChart A (positiveRoot A * z) := by
  have hb := nonzero_entry hp
  have ht : freq A ^ 2 = a A * d A - b A * c A - center A ^ 2 := Real.sq_sqrt hp.le
  rw [matrix_apply, real_apply, real_apply]
  ext <;> simp only [positiveRoot, mul_re, mul_im] <;> field_simp <;>
    unfold center at * <;> nlinarith [congrArg (· * z.re) ht]

private def chartTensor (F : Field) (u : ℝ) (n : ℕ) : Tensor n :=
  let A := stateJacobian F u
  let V := (realChart A).prod (0 : ℂ →L[ℝ] ℝ)
  (complexChart A).compContinuousMultilinearMap
    ((iteratedFDeriv ℝ n F (0, u)).compContinuousLinearMap fun _ => V)

private theorem taylor_bound (F : Field) (p : Space) (hf : ContDiffAt ℝ 4 F p) :
    (fun x => F x - (F p + fderiv ℝ F p (x - p) +
      (2⁻¹ : ℝ) • iteratedFDeriv ℝ 2 F p (fun _ => x - p) +
      (6⁻¹ : ℝ) • iteratedFDeriv ℝ 3 F p (fun _ => x - p))) =O[𝓝 p] fun x => ‖x - p‖ ^ 4 := by
  let D := iteratedFDeriv ℝ 4 F p
  have hD : (fun x => D (fun _ => x - p)) =O[𝓝 p] (fun x => ‖x - p‖ ^ 4) := by
    apply isBigO_of_le' (𝓝 p) (c := ‖D‖)
    intro x
    simpa using D.le_opNorm (fun _ => x - p)
  have h := MathlibExt.Analysis.Calculus.TaylorLittleoRemainderWanted.taylor_isLittleO_multivariable
    (n := 4) hf
  have h₄ := hD.const_smul_left ((24 : ℝ)⁻¹)
  apply (h.isBigO.add h₄).congr_left
  intro x
  norm_num [Finset.sum_range_succ, Nat.factorial, D, iteratedFDeriv_one_apply]
  abel

private theorem expansion (F : Field) (u : ℝ) (hf : ContDiffAt ℝ 4 F (0, u)) (hz : F (0, u) = 0)
    (hp : 0 < rad (stateJacobian F u)) :
    let A := stateJacobian F u
    let g := jet (chartTensor F u 2) (chartTensor F u 3)
    (fun z => complexChart A (F (realChart A z, u)) - taylorField (positiveRoot A) g z)
      =O[𝓝 0] (fun z : ℂ => z ^ 4) := by
  let A := stateJacobian F u
  let P := realChart A
  let B := complexChart A
  let V := P.prod (0 : ℂ →L[ℝ] ℝ)
  let p : Space := (0, u)
  let pol (x : Space) := F p + fderiv ℝ F p (x - p) +
    (2⁻¹ : ℝ) • iteratedFDeriv ℝ 2 F p (fun _ => x - p) +
    (6⁻¹ : ℝ) • iteratedFDeriv ℝ 3 F p (fun _ => x - p)
  have h := taylor_bound F p hf
  have ht : Tendsto (fun z => p + V z) (𝓝 0) (𝓝 p) := by
    have ht₀ : Continuous (fun z => p + V z) := continuous_const.add V.continuous
    simpa only [map_zero, add_zero] using ht₀.tendsto (0 : ℂ)
  have hV : (fun z => ‖V z‖ ^ 4) =O[𝓝 0] (fun z : ℂ => z ^ 4) := (V.isBigO_id _).norm_left.pow 4
  have hs : (fun z => F (p + V z) - pol (p + V z)) =O[𝓝 0] (fun z : ℂ => z ^ 4) := by
    apply (h.comp_tendsto ht).trans
    simpa only [Function.comp_def, add_sub_cancel_left] using hV
  have hout := (B.isBigO_comp (fun z => F (p + V z) - pol (p + V z)) (𝓝 0)).trans hs
  apply hout.congr_left
  intro z
  have hv : p + V z = (P z, u) := by simp [p, V]
  have hlin : B (fderiv ℝ F p (V z)) = positiveRoot A * z := by
    change complexChart A (A (realChart A z)) = _
    rw [intertwines hp, (inverse_charts hp).1]
  rw [map_sub, show F (p + V z) = F (P z, u) by rw [hv], jet_eval]
  congr 1
  have hz₀ : F p = 0 := hz
  simp only [pol, add_sub_cancel_left, hz₀, zero_add, map_add, map_smul, real_smul, hlin]
  change _ = positiveRoot A * z + B (iteratedFDeriv ℝ 2 F p (fun _ => V z)) / 2 +
    B (iteratedFDeriv ℝ 3 F p (fun _ => V z)) / 6
  push_cast
  ring

private theorem chart_regular (F : Field) (hf : ContDiffAt ℝ 5 F (0, 0))
    (hp : 0 < rad (stateJacobian F 0)) :
    let A := stateJacobian F
    ContDiffAt ℝ 4 (fun u => rad (A u)) 0 ∧ ContDiffAt ℝ 4 (fun u => positiveRoot (A u)) 0 ∧
      ContDiffAt ℝ 4 (fun u => realChart (A u)) 0 ∧
      ContDiffAt ℝ 4 (fun u => complexChart (A u)) 0 := by
  let A := stateJacobian F
  have hbase : ContDiffAt ℝ 4 (fun u : ℝ => ((0 : Plane), u)) 0 := contDiffAt_const.prodMk
    contDiffAt_id
  have hpart (v : Plane) : ContDiffAt ℝ 4 (fun u => A u v) 0 :=
    ((hf.fderiv_right (m := 4) (by decide)).comp (0 : ℝ) hbase).clm_apply
      (contDiffAt_const (c := (v, (0 : ℝ))))
  have ha : ContDiffAt ℝ 4 (fun u => a (A u)) 0 := (hpart (1, 0)).fst
  have hb : ContDiffAt ℝ 4 (fun u => b (A u)) 0 := (hpart (0, 1)).fst
  have hc : ContDiffAt ℝ 4 (fun u => c (A u)) 0 := (hpart (1, 0)).snd
  have hd : ContDiffAt ℝ 4 (fun u => d (A u)) 0 := (hpart (0, 1)).snd
  have hs : ContDiffAt ℝ 4 (fun u => center (A u)) 0 := (ha.add hd).div_const 2
  have hr : ContDiffAt ℝ 4 (fun u => rad (A u)) 0 := ((ha.mul hd).sub (hb.mul hc)).sub (hs.pow 2)
  have ht : ContDiffAt ℝ 4 (fun u => freq (A u)) 0 := hr.sqrt hp.ne'
  have hb₀ : b (A 0) ≠ 0 := nonzero_entry hp
  have ht₀ : freq (A 0) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  refine ⟨hr, ?_, ?_, ?_⟩
  · have hcomplex := (ofRealCLM.contDiff.contDiffAt.comp 0 hs).add
      ((ofRealCLM.contDiff.contDiffAt.comp 0 ht).mul (contDiffAt_const (c := I)))
    exact hcomplex.congr_of_eventuallyEq (Eventually.of_forall fun u => (re_add_im _).symm)
  · exact (contDiffAt_const.add (((hs.sub ha).div hb hb₀).smul contDiffAt_const)).sub
      ((ht.div hb hb₀).smul contDiffAt_const)
  · exact (contDiffAt_const.add (((hs.sub ha).div ht ht₀).smul contDiffAt_const)).sub
      ((hb.div ht ht₀).smul contDiffAt_const)

private theorem tensor_regular (F : Field) (hf : ContDiffAt ℝ 5 F (0, 0))
    (hp : 0 < rad (stateJacobian F 0)) (n : ℕ) (hn : n ≤ 3) :
    Regular (fun u => chartTensor F u n) := by
  obtain ⟨_, _, hP, hB⟩ := chart_regular F hf hp
  intro v
  have hbase : ContDiffAt ℝ 2 (fun u : ℝ => ((0 : Plane), u)) 0 :=
    contDiffAt_const.prodMk contDiffAt_id
  have hD := (hf.iteratedFDeriv_right (i := n) (m := 2) (by exact_mod_cast (by omega : 2 + n ≤ 5)))
    |>.comp (0 : ℝ) hbase
  have hv : ContDiffAt ℝ 2 (fun u i => (realChart (stateJacobian F u) (v i), (0 : ℝ))) 0 :=
    contDiffAt_pi.mpr fun i => (((hP.of_le (by decide : (2 : WithTop ℕ∞) ≤ 4)).clm_apply
      (contDiffAt_const (c := v i))).prodMk contDiffAt_const)
  have he := ContinuousMultilinearMap.analyticAt_apply.contDiffAt (n := 2) |>.comp (0 : ℝ)
    (hD.prodMk hv)
  exact (hB.of_le (by decide : (2 : WithTop ℕ∞) ≤ 4)).clm_apply he

/-- **Eigenchart formulas in matrix entries.** Put $s=(a+d)/2$ and $t=\sqrt{ad-bc-s^2}$.
The two charts are $P(z)=(\operatorname{Re}z,((s-a)\operatorname{Re}z-t\operatorname{Im}z)/b)$
and $B(x,y)=x+i((s-a)x-by)/t$; the branch of the eigenvalue is $s+it$ when $t>0$.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5,
Lemma 3.6)][kuznetsov2004elements] (not read; unverified). -/
theorem eigencharts_apply (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (z : ℂ) (x : ℝ × ℝ) :
    let a₀ := (A (1, 0)).1
    let b₀ := (A (0, 1)).1
    let c₀ := (A (1, 0)).2
    let d₀ := (A (0, 1)).2
    let s := (a₀ + d₀) / 2
    let t := Real.sqrt (a₀ * d₀ - b₀ * c₀ - s ^ 2)
    positiveRoot A = ⟨s, t⟩ ∧ realChart A z = (z.re, ((s - a₀) * z.re - t * z.im) / b₀) ∧
      complexChart A x = ⟨x.1, ((s - a₀) * x.1 - b₀ * x.2) / t⟩ :=
  ⟨rfl, real_apply A z, complex_apply A x⟩

/-- **Taylor coefficients of the real family in its eigenchart.** For $n=j+k$ equal to two or
three, $g_{jk}$ is $j!k!/n!$ times the coefficient of $z^j\bar z^k$ in
$B D^n F(0,\mu)[(Pz,0),\ldots,(Pz,0)]$. All other entries are zero. This construction uses
only derivatives of the original field and evaluations of the two linear charts.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5,
equations (3.18)–(3.20))][kuznetsov2004elements] (not read; unverified). -/
def realTaylorJet (F : (ℝ × ℝ) × ℝ → ℝ × ℝ) (u : ℝ) : ℕ → ℕ → ℂ :=
  jet (chartTensor F u 2) (chartTensor F u 3)

private theorem regular_jet (F : Field) (hf : ContDiffAt ℝ 5 F (0, 0))
    (hp : 0 < rad (stateJacobian F 0)) (j k : ℕ) :
    ContDiffAt ℝ 2 (fun u => realTaylorJet F u j k) 0 := by
  unfold realTaylorJet jet
  split_ifs
  · exact contDiffAt_const.mul
      (coeff_regular_of_tensor 2 _ (tensor_regular F hf hp 2 (by decide)) j)
  · exact contDiffAt_const.mul (coeff_regular_of_tensor 3 _ (tensor_regular F hf hp 3 le_rfl) j)
  · exact contDiffAt_const

private theorem root_pair {A : EndPlane} (hp : 0 < rad A) :
    IsPlanarRoot A (positiveRoot A) ∧ IsPlanarRoot A (conj (positiveRoot A)) := by
  have ht : freq A ^ 2 = a A * d A - b A * c A - center A ^ 2 := Real.sq_sqrt hp.le
  have hs : a A + d A = 2 * center A := by unfold center; ring
  unfold IsPlanarRoot
  change (positiveRoot A ^ 2 - ↑(a A + d A) * positiveRoot A + ↑(a A * d A - b A * c A) = 0) ∧
    (conj (positiveRoot A) ^ 2 - ↑(a A + d A) * conj (positiveRoot A) +
      ↑(a A * d A - b A * c A) = 0)
  rw [hs]
  constructor <;> apply Complex.ext <;> simp [positiveRoot, sq, mul_re, mul_im] <;> nlinarith

/-- **Hopf normalization from a real planar family.** Let $F(x,\mu)$ be $C^5$ on an open
neighborhood of $(0,0)$, with $F(0,\mu)=0$, and let $i\omega_0$ be a characteristic root of
the state Jacobian at $(0,0)$, with $\omega_0>0$. The explicitly constructed $C^4$ eigencharts
$P_\mu,B_\mu=P_\mu^{-1}$ put the linear part into multiplication by $\lambda(\mu)$.
For small $|\mu|$ the field $G_\mu(z)=B_\mu F(P_\mu z,\mu)$ has its stated complex Taylor
expansion $G_\mu=J_\mu+O(|z|^4)$, and the polynomial $W_\mu$ reduces it to
$\dot w=\lambda(\mu)w+c_1(\mu)w|w|^2+O(|w|^4)$. The map $(\mu,z)\mapsto(\mu,W_\mu(z))$
has a common local inverse. The chart is smooth in each state fiber and $C^2$ in the parameter.
The remainder estimate is a conclusion, obtained from the fourth-order real Taylor formula.
No transversality or nonvanishing cubic coefficient is needed for this reduction.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5, Lemma 3.6,
equations (3.18)–(3.20))][kuznetsov2004elements] (not read; unverified). -/
theorem normalForm_real (F : (ℝ × ℝ) × ℝ → ℝ × ℝ) (U : Set ((ℝ × ℝ) × ℝ))
    (hu : IsOpen U) (h₀ : (0, 0) ∈ U) (hf : ContDiffOn ℝ 5 F U)
    (heq : ∀ u, (0, u) ∈ U → F (0, u) = 0) {w₀ : ℝ} (hw : 0 < w₀)
    (hroot : Module.End.HasEigenvalue (complexMatrix (stateJacobian F 0)).toLin' (w₀ * I)) :
    let A := stateJacobian F
    let P u := realChart (A u)
    let B u := complexChart (A u)
    let l u := positiveRoot (A u)
    let g := realTaylorJet F
    let G u z := B u (F (P u z, u))
    let W u := coordinate (l u) (g u)
    l 0 = w₀ * I ∧ ContDiffAt ℝ 4 P 0 ∧ ContDiffAt ℝ 4 B 0 ∧
    (∀ z : ℂ, ContDiffAt ℝ 2 (fun p : ℝ × ℂ => W p.1 p.2) (0, z)) ∧
    ContDiffAt ℝ 2 (fun u => cubicCoefficient (l u) (g u)) 0 ∧
    (∃ e : OpenPartialHomeomorph (ℝ × ℂ) (ℝ × ℂ), (∀ p, e p = (p.1, W p.1 p.2)) ∧
      (0, 0) ∈ e.source ∧ ContDiffAt ℝ 2 (e.symm : ℝ × ℂ → ℝ × ℂ) (0, 0)) ∧
    ∀ᶠ u in 𝓝 0, (∃ e : ℂ ≃L[ℝ] (ℝ × ℝ), e.toContinuousLinearMap = P u ∧
      e.symm.toContinuousLinearMap = B u) ∧ IsPlanarRoot (A u) (l u) ∧
      IsPlanarRoot (A u) (conj (l u)) ∧ 0 < (l u).im ∧
      HasFDerivAt (fun x => F (x, u)) (A u) 0 ∧ (∀ z, A u (P u z) = P u (l u * z)) ∧
      ((fun z => G u z - taylorField (l u) (g u) z) =O[𝓝 0] (fun z => z ^ 4)) ∧
      Normalizes (l u) (cubicCoefficient (l u) (g u)) (G u) (W u) := by
  intro A P B l g G W
  have hf₀ := hf.contDiffAt (hu.mem_nhds h₀)
  obtain ⟨hs, hrad⟩ := crit_rad hw (isPlanarRoot_iff_hasEigenvalue.mpr hroot)
  have hp : 0 < rad (A 0) := hrad ▸ sq_pos_of_pos hw
  obtain ⟨hr, hl, hP, hB⟩ := chart_regular F hf₀ hp
  have hcrit : l 0 = w₀ * I := by
    apply Complex.ext <;> simp [l, A, positiveRoot, hs, freq, hrad, Real.sqrt_sq hw.le]
  have hu₀ : ∀ᶠ u : ℝ in 𝓝 0, ((0 : Plane), u) ∈ U :=
    (continuous_const.prodMk continuous_id).continuousAt (hu.mem_nhds h₀)
  have hposs := hr.continuousAt.eventually (lt_mem_nhds hp)
  have jets : ∀ᶠ u in 𝓝 0, (fun z => G u z - taylorField (l u) (g u) z) =O[𝓝 0]
      (fun z => z ^ 4) := by
    filter_upwards [hu₀, hposs] with u hU hpos
    exact expansion F u ((hf.contDiffAt (hu.mem_nhds hU)).of_le (by decide)) (heq u hU) hpos
  have hgc (j k : ℕ) (_hj : 2 ≤ j + k) (_hk : j + k ≤ 3) :
      ContDiffAt ℝ 2 (fun u => g u j k) 0 := regular_jet F hf₀ hp j k
  have hl₂ : ContDiffAt ℝ 2 l 0 := hl.of_le (by decide)
  have ht : 0 < (l 0).im := Real.sqrt_pos.mpr hp
  obtain ⟨hW, hc, hn⟩ := normalForm_family l g G ht hl₂ hgc jets
  refine ⟨hcrit, hP, hB, hW, hc, coordinate_common_neighborhood l g ht hl₂ hgc, ?_⟩
  filter_upwards [hu₀, hposs, jets, hn] with u hU hpos hj hn₀
  obtain ⟨hleft, hright⟩ := inverse_charts hpos
  have hd := ((hf.contDiffAt (hu.mem_nhds hU)).differentiableAt (by decide)).hasFDerivAt
  refine ⟨⟨ContinuousLinearEquiv.equivOfInverse (P u) (B u) hleft hright, rfl, rfl⟩,
    (root_pair hpos).1,
    (root_pair hpos).2, Real.sqrt_pos.mpr hpos, ?_, intertwines hpos, hj, hn₀⟩
  exact hd.comp (0 : Plane) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : Plane) u)

end PlanarHopf
