/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Asymptotics.Ring
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Sign
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The cubic normal form at a planar Hopf point

We work in a positive-frequency complex eigenbasis and push the vector field **forward**
by a polynomial tangent to the identity. The cubic change has zero resonant coefficient;
in particular it never involves division by the real part of the eigenvalue.

## References

* [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5, Lemma 3.6,
  equations (3.18)–(3.20))][kuznetsov2004elements] (not read; unverified).
* [J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations
  of Vector Fields* (§3.4, equations (3.4.11), (3.4.25))][guckenheimerholmes1983nonlinear]
  (not read; unverified).
-/

public noncomputable section

open Asymptotics Complex Filter
open scoped ComplexConjugate ContDiff Topology

namespace PlanarHopf

private structure Quad where
  a : ℂ
  b : ℂ
  c : ℂ

private structure Cub where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ

private def Quad.eval (q : Quad) (z : ℂ) : ℂ :=
  q.a * z ^ 2 + q.b * z * conj z + q.c * conj z ^ 2

private def Cub.eval (k : Cub) (z : ℂ) : ℂ :=
  k.a * z ^ 3 + k.b * z ^ 2 * conj z + k.c * z * conj z ^ 2 + k.d * conj z ^ 3

private def qInput (g : ℕ → ℕ → ℂ) : Quad := ⟨g 2 0 / 2, g 1 1, g 0 2 / 2⟩

private def kInput (g : ℕ → ℕ → ℂ) : Cub := ⟨g 3 0 / 6, g 2 1 / 2, g 1 2 / 2, g 0 3 / 6⟩

private def qSolve (l : ℂ) (q : Quad) : Quad :=
  ⟨-q.a / l, -q.b / conj l, -q.c / (2 * conj l - l)⟩

-- Coefficients of the cubic field after the quadratic change: K + DH₂[Q].
private def effective (q h : Quad) (k : Cub) : Cub :=
  ⟨k.a + 2 * h.a * q.a + h.b * conj q.c,
   k.b + 2 * h.a * q.b + h.b * q.a + h.b * conj q.b + 2 * h.c * conj q.c,
   k.c + 2 * h.a * q.c + h.b * q.b + h.b * conj q.a + 2 * h.c * conj q.b,
   k.d + h.b * q.c + 2 * h.c * conj q.a⟩

private def kSolve (l : ℂ) (s : Cub) : Cub :=
  ⟨-s.a / (2 * l), 0, -s.c / (2 * conj l), -s.d / (3 * conj l - l)⟩

/-- **Third-order Taylor field.** In a complex eigenbasis the polynomial is
$J(z)=\lambda z+\sum_{2\le j+k\le3}g_{jk}z^j\bar z^k/(j!k!)$.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5,
equations (3.18)–(3.20))][kuznetsov2004elements] (not read; unverified). -/
def taylorField (l : ℂ) (g : ℕ → ℕ → ℂ) (z : ℂ) : ℂ :=
  l * z + (qInput g).eval z + (kInput g).eval z

/-- **Forward normalizing coordinate.** Write $Q,K$ for the homogeneous quadratic and cubic
terms of the field and $d_{jk}=(j-1)\lambda+k\bar\lambda$. The change is
$W(z)=z+H_2(z)+H_3(z)$ with $(H_2)_{jk}=-Q_{jk}/d_{jk}$ and
$(H_3)_{jk}=-(K+DH_2[Q])_{jk}/d_{jk}$ except that $(H_3)_{21}=0$.
Here subscripts are ordinary monomial coefficients, without factorials.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5,
Lemma 3.6)][kuznetsov2004elements] (not read; unverified). -/
def coordinate (l : ℂ) (g : ℕ → ℕ → ℂ) (z : ℂ) : ℂ :=
  let h := qSolve l (qInput g)
  z + h.eval z + (kSolve l (effective (qInput g) h (kInput g))).eval z

/-- **Resonant cubic coefficient.** In the forward normalization $c_1=(K+DH_2[Q])_{21}$,
the coefficient of $z^2\bar z$ after removing all quadratic monomials.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5,
Lemma 3.6)][kuznetsov2004elements] (not read; unverified). -/
def cubicCoefficient (l : ℂ) (g : ℕ → ℕ → ℂ) : ℂ :=
  (effective (qInput g) (qSolve l (qInput g)) (kInput g)).b

/-- **First Lyapunov coefficient.** At positive frequency $\omega$ the convention is
$\ell_1=\operatorname{Re}(c_1)/\omega$ for $\lambda=i\omega$.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5,
equations (3.18)–(3.20))][kuznetsov2004elements] (not read; unverified). -/
def firstLyapunov (freq : ℝ) (g : ℕ → ℕ → ℂ) : ℝ :=
  (cubicCoefficient (freq * I) g).re / freq

private def Quad.dEval (q : Quad) (z v : ℂ) : ℂ :=
  (2 * q.a * z + q.b * conj z) * v + (q.b * z + 2 * q.c * conj z) * conj v

private def Cub.dEval (k : Cub) (z v : ℂ) : ℂ :=
  (3 * k.a * z ^ 2 + 2 * k.b * z * conj z + k.c * conj z ^ 2) * v +
    (k.b * z ^ 2 + 2 * k.c * z * conj z + 3 * k.d * conj z ^ 2) * conj v

private theorem Quad.deriv_eval (q : Quad) (z v : ℂ) :
    fderiv ℝ q.eval z v = q.dEval z v := by
  have hz := hasFDerivAt_id (𝕜 := ℝ) z
  have hb := (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt (x := z)
  have hd := ((((hz.pow 2).const_mul q.a).add ((hz.const_mul q.b).mul hb)).add
    ((hb.pow 2).const_mul q.c)).fderiv
  calc
    _ = _ := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hd
    _ = _ := by simp [Quad.dEval, nsmul_eq_mul]; ring

private theorem Cub.deriv_eval (k : Cub) (z v : ℂ) :
    fderiv ℝ k.eval z v = k.dEval z v := by
  have hz := hasFDerivAt_id (𝕜 := ℝ) z
  have hb := (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt (x := z)
  have hd := (((((hz.pow 3).const_mul k.a).add (((hz.pow 2).const_mul k.b).mul hb)).add
    ((hz.const_mul k.c).mul (hb.pow 2))).add ((hb.pow 3).const_mul k.d)).fderiv
  calc
    _ = _ := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hd
    _ = _ := by simp [Cub.dEval, nsmul_eq_mul]; ring

private theorem divisors {l : ℂ} (hl : l.im ≠ 0) :
    l ≠ 0 ∧ conj l ≠ 0 ∧ 2 * conj l - l ≠ 0 ∧ 3 * conj l - l ≠ 0 := by
  have hl₀ : l ≠ 0 := fun h => hl (by simp [h])
  refine ⟨hl₀, by simpa using hl₀, ?_, ?_⟩ <;>
    intro he <;> have hi := congrArg Complex.im he <;>
    norm_num [sub_im, mul_im] at hi <;> exact hl (by linarith)

private theorem solve_two {l : ℂ} (hl : l.im ≠ 0) (q : Quad) (z : ℂ) :
    q.eval z + (qSolve l q).dEval z (l * z) = l * (qSolve l q).eval z := by
  obtain ⟨h₁, h₂, h₃, _⟩ := divisors hl
  let h := qSolve l q
  have ha : h.a * l = -q.a := div_mul_cancel₀ _ h₁
  have hb : h.b * conj l = -q.b := div_mul_cancel₀ _ h₂
  have hc : h.c * (2 * conj l - l) = -q.c := div_mul_cancel₀ _ h₃
  change q.eval z + h.dEval z (l * z) = l * h.eval z
  simp only [Quad.eval, Quad.dEval, map_mul]
  linear_combination z ^ 2 * ha + z * conj z * hb + conj z ^ 2 * hc

private theorem effective_eval (q h : Quad) (k : Cub) (z : ℂ) :
    (effective q h k).eval z = k.eval z + h.dEval z (q.eval z) := by
  simp [effective, Cub.eval, Quad.dEval, Quad.eval]
  ring

private theorem solve_three {l : ℂ} (hl : l.im ≠ 0) (s : Cub) (z : ℂ) :
    s.eval z + (kSolve l s).dEval z (l * z) =
      l * (kSolve l s).eval z + s.b * z ^ 2 * conj z := by
  obtain ⟨h₁, h₂, _, h₃⟩ := divisors hl
  let k := kSolve l s
  have ha : k.a * (2 * l) = -s.a := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero h₁)
  have hc : k.c * (2 * conj l) = -s.c := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero h₂)
  have hd : k.d * (3 * conj l - l) = -s.d := div_mul_cancel₀ _ h₃
  have hb : k.b = 0 := rfl
  change s.eval z + k.dEval z (l * z) = l * k.eval z + s.b * z ^ 2 * conj z
  simp only [Cub.eval, Cub.dEval, map_mul, hb]
  linear_combination z ^ 3 * ha + z * conj z ^ 2 * hc + conj z ^ 3 * hd

-- Bookkeeping for remainders of order at least n at the origin.
private abbrev Order (n : ℕ) (f : ℂ → ℂ) := f =O[𝓝 0] (fun z : ℂ => z ^ n)

private theorem order_mul {m n : ℕ} {f g : ℂ → ℂ} (hf : Order m f) (hg : Order n g) :
    Order (m + n) (fun z => f z * g z) := by
  simpa only [Order, pow_add] using hf.mul hg

private theorem order_pow {m : ℕ} {f : ℂ → ℂ} (hf : Order m f) (n : ℕ) :
    Order (m * n) (fun z => f z ^ n) := by
  simpa only [Order, pow_mul] using hf.pow n

private theorem order_conj {n : ℕ} {f : ℂ → ℂ} (hf : Order n f) :
    Order n (fun z => conj (f z)) :=
  (isBigO_of_le (𝓝 0) (fun z => (norm_conj (f z)).le)).trans hf

private theorem order_weaken {n m : ℕ} {f : ℂ → ℂ} (hf : Order m f) (hn : n ≤ m) : Order n f := by
  apply hf.trans
  refine isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
  simp only [norm_pow, one_mul]
  have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
  exact pow_le_pow_of_le_one (norm_nonneg z) hz'.le hn

private theorem order_z : Order 1 (fun z => z) := by
  simpa only [Order, pow_one] using isBigO_refl (fun z : ℂ => z) (𝓝 0)

private theorem Quad.order (q : Quad) : Order 2 q.eval :=
  (((order_pow order_z 2).const_mul_left q.a).add
    (order_mul (order_z.const_mul_left q.b) (order_conj order_z))).add
    ((order_pow (order_conj order_z) 2).const_mul_left q.c)

private theorem Cub.order (k : Cub) : Order 3 k.eval :=
  ((((order_pow order_z 3).const_mul_left k.a).add
    (order_mul ((order_pow order_z 2).const_mul_left k.b) (order_conj order_z))).add
    (order_mul (m := 1) (n := 2) (order_z.const_mul_left k.c)
      (order_pow (order_conj order_z) 2))).add
    ((order_pow (order_conj order_z) 3).const_mul_left k.d)

private theorem Quad.order_dEval (q : Quad) {n : ℕ} {f : ℂ → ℂ} (hf : Order n f) :
    Order (1 + n) (fun z => q.dEval z (f z)) :=
  (order_mul ((order_z.const_mul_left (2 * q.a)).add ((order_conj order_z).const_mul_left q.b))
    hf).add (order_mul ((order_z.const_mul_left q.b).add
      ((order_conj order_z).const_mul_left (2 * q.c))) (order_conj hf))

private theorem Cub.order_dEval (k : Cub) {n : ℕ} {f : ℂ → ℂ} (hf : Order n f) :
    Order (2 + n) (fun z => k.dEval z (f z)) :=
  (order_mul (Quad.order ⟨3 * k.a, 2 * k.b, k.c⟩) hf).add
    (order_mul (Quad.order ⟨k.b, 2 * k.c, 3 * k.d⟩) (order_conj hf))

private theorem order_cubic_difference {w : ℂ → ℂ} (hw : Order 1 w)
    (he : Order 2 (fun z => w z - z)) : Order 4 (fun z => w z ^ 2 * conj (w z) - z ^ 2 * conj z) :=
  ((order_mul (order_mul he (hw.add order_z)) (order_conj hw)).add
    (order_mul (m := 2) (n := 2) (order_pow order_z 2) (order_conj he))).congr_left fun z => by
      rw [map_sub]
      ring

private theorem smooth_conj {n : WithTop ℕ∞} : ContDiff ℝ n (fun z : ℂ => conj z) :=
  conjCLE.contDiff

private theorem Quad.smooth {n : WithTop ℕ∞} (q : Quad) : ContDiff ℝ n q.eval := by
  unfold Quad.eval
  have hc := @smooth_conj n
  fun_prop

private theorem Cub.smooth {n : WithTop ℕ∞} (k : Cub) : ContDiff ℝ n k.eval := by
  unfold Cub.eval
  have hc := @smooth_conj n
  fun_prop

private theorem chart_deriv (h : Quad) (k : Cub) (z v : ℂ) :
    fderiv ℝ (fun u => u + h.eval u + k.eval u) z v = v + h.dEval z v + k.dEval z v := by
  have hh := (h.smooth (n := ∞)).differentiable (by simp) z
  have hk := (k.smooth (n := ∞)).differentiable (by simp) z
  have hd := (((hasFDerivAt_id (𝕜 := ℝ) z).add hh.hasFDerivAt).add hk.hasFDerivAt).fderiv
  calc
    _ = _ := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hd
    _ = _ := by simp [Quad.deriv_eval, Cub.deriv_eval]

private theorem forward_error {l : ℂ} (hl : l.im ≠ 0) (g : ℕ → ℕ → ℂ) (F : ℂ → ℂ)
    (hF : Order 4 (fun z => F z - taylorField l g z)) :
    Order 4 (fun z => fderiv ℝ (coordinate l g) z (F z) -
      (l * coordinate l g z + cubicCoefficient l g * coordinate l g z ^ 2 *
        conj (coordinate l g z))) := by
  let q := qInput g
  let k := kInput g
  let h := qSolve l q
  let s := effective q h k
  let p := kSolve l s
  let w := coordinate l g
  let r (z : ℂ) := F z - taylorField l g z
  have hv (z : ℂ) : F z = l * z + q.eval z + k.eval z + r z := by
    dsimp [q, k, r, taylorField]
    ring
  have hk := k.order.add (order_weaken hF (by decide : 3 ≤ 4))
  have hq := q.order.add (order_weaken hk (by decide : 2 ≤ 3))
  have he : Order 2 (fun z => w z - z) :=
    (h.order.add (order_weaken p.order (by decide : 2 ≤ 3))).congr_left fun z => by
      change h.eval z + p.eval z = z + h.eval z + p.eval z - z
      ring
  have hw : Order 1 w :=
    (order_z.add (order_weaken he (by decide : 1 ≤ 2))).congr_left fun z => by abel
  have hres := (((hF.add (h.order_dEval hk)).add (p.order_dEval hq)).sub
    ((order_cubic_difference hw he).const_mul_left s.b))
  apply hres.congr_left
  intro z
  have h₂ := solve_two hl q z
  have h₃ := solve_three hl s z
  change s.eval z + p.dEval z (l * z) = l * p.eval z + s.b * z ^ 2 * conj z at h₃
  rw [effective_eval] at h₃
  have hsplit : h.dEval z (F z) = h.dEval z (l * z) + h.dEval z (q.eval z) +
      h.dEval z (k.eval z + r z) := by
    simp only [← Quad.deriv_eval, hv z, map_add]
    abel
  have psplit : p.dEval z (F z) = p.dEval z (l * z) + p.dEval z (q.eval z + (k.eval z + r z)) := by
    simp only [← Cub.deriv_eval, hv z, map_add]
    abel
  change r z + h.dEval z (k.eval z + r z) + p.dEval z (q.eval z + (k.eval z + r z)) -
    s.b * (w z ^ 2 * conj (w z) - z ^ 2 * conj z) =
      fderiv ℝ (fun u => u + h.eval u + p.eval u) z (F z) -
        (l * w z + s.b * w z ^ 2 * conj (w z))
  rw [chart_deriv, hsplit, psplit]
  have hwz : w z = z + h.eval z + p.eval z := rfl
  change q.eval z + h.dEval z (l * z) = l * h.eval z at h₂
  linear_combination -hv z - h₂ - h₃ + l * hwz

/-- **Local Hopf normal form.** For $W$ and $c_1$ to normalize $F$ means $W(0)=0$,
$DW(0)=1$, and $W$ is a smooth change of local coordinates. In the new variable $w=W(z)$,
its pushforward satisfies $DW(z)F(z)=\lambda w+c_1 w^2\bar w+O(|w|^4)$.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5,
Lemma 3.6)][kuznetsov2004elements] (not read; unverified). -/
def Normalizes (l c : ℂ) (F W : ℂ → ℂ) : Prop :=
  W 0 = 0 ∧ HasFDerivAt W (ContinuousLinearMap.id ℝ ℂ) 0 ∧ ContDiff ℝ ∞ W ∧
    ∃ e : OpenPartialHomeomorph ℂ ℂ, (e : ℂ → ℂ) = W ∧ 0 ∈ e.source ∧
      (∃ V, IsOpen V ∧ 0 ∈ V ∧ V ⊆ e.target ∧ ContDiffOn ℝ ∞ (e.symm : ℂ → ℂ) V) ∧
      (fun w => fderiv ℝ W (e.symm w) (F (e.symm w)) - (l * w + c * w ^ 2 * conj w))
        =O[𝓝 0] (fun w : ℂ => w ^ 4)

/-- **Reduction in a fixed eigenbasis.** If $\operatorname{Im}\lambda\ne0$ and
$F(z)=J(z)+O(|z|^4)$, the explicit polynomial $W=z+H_2+H_3$ is tangent to the identity,
smoothly invertible at zero, and removes all terms of degree two or three except $c_1w|w|^2$.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5,
Lemma 3.6)][kuznetsov2004elements] (not read; unverified). -/
theorem normalForm {l : ℂ} (hl : l.im ≠ 0) (g : ℕ → ℕ → ℂ) (F : ℂ → ℂ)
    (hF : (fun z => F z - taylorField l g z) =O[𝓝 0] (fun z : ℂ => z ^ 4)) :
    Normalizes l (cubicCoefficient l g) F (coordinate l g) := by
  let h := qSolve l (qInput g)
  let k := kSolve l (effective (qInput g) h (kInput g))
  let W := coordinate l g
  have hW : ContDiff ℝ ω W := (contDiff_id.add h.smooth).add k.smooth
  have hzero : W 0 = 0 := by simp [W, coordinate, Quad.eval, Cub.eval]
  have hd : HasFDerivAt W (ContinuousLinearMap.id ℝ ℂ) 0 := by
    convert (hW.differentiable (by simp) 0).hasFDerivAt using 1
    ext v
    change v = fderiv ℝ (fun z => z + h.eval z + k.eval z) 0 v
    simp [chart_deriv, Quad.dEval, Cub.dEval]
  let e := hW.contDiffAt.toOpenPartialHomeomorph W (f' := ContinuousLinearEquiv.refl ℝ ℂ) hd
    (by simp)
  have hsrc : 0 ∈ e.source := hW.contDiffAt.mem_toOpenPartialHomeomorph_source
    (f' := ContinuousLinearEquiv.refl ℝ ℂ) hd (by simp)
  have he₀ : e 0 = 0 := hzero
  have htgt : 0 ∈ e.target := he₀ ▸ e.map_source hsrc
  have hi₀ : e.symm 0 = 0 := by simpa only [he₀] using e.left_inv hsrc
  have hi : ContDiffAt ℝ ω (e.symm : ℂ → ℂ) 0 := by
    rw [← he₀]
    exact hW.contDiffAt.to_localInverse (f' := ContinuousLinearEquiv.refl ℝ ℂ) hd (by simp)
  obtain ⟨V, hV, hopen, h₀⟩ := mem_nhds_iff.mp
    ((hi.eventually (by simp)).and (e.open_target.mem_nhds htgt))
  refine ⟨hzero, hd, hW.of_le le_top, e, rfl, hsrc, ⟨V, hopen, h₀, fun x hx => (hV hx).2,
    fun x hx => ((hV hx).1.of_le le_top).contDiffWithinAt⟩, ?_⟩
  have hiO : (e.symm : ℂ → ℂ) =O[𝓝 0] (fun z => z) := by
    simpa only [hi₀, sub_zero] using (hi.differentiableAt (by simp)).isBigO_sub
  have herr := (forward_error hl g F hF).comp_tendsto (hi₀ ▸ hi.continuousAt.tendsto)
  apply (herr.trans (hiO.pow 4)).congr' _ Filter.EventuallyEq.rfl
  filter_upwards [e.open_target.mem_nhds htgt] with w hw
  change fderiv ℝ W (e.symm w) (F (e.symm w)) -
    (l * e (e.symm w) + cubicCoefficient l g * e (e.symm w) ^ 2 * conj (e (e.symm w))) = _
  rw [e.right_inv hw]

/-- **Critical cubic coefficient.** At $\lambda=i\omega$, $\omega>0$, one has
$c_1=i g_{20}g_{11}/(2\omega)-i|g_{11}|^2/\omega-i|g_{02}|^2/(6\omega)+g_{21}/2$.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5,
equations (3.18)–(3.20))][kuznetsov2004elements] (not read; unverified). -/
theorem cubicCoefficient_critical {freq : ℝ} (hf : 0 < freq) (g : ℕ → ℕ → ℂ) :
    cubicCoefficient (freq * I) g = I * g 2 0 * g 1 1 / (2 * freq) -
      I * (‖g 1 1‖ : ℂ) ^ 2 / freq - I * (‖g 0 2‖ : ℂ) ^ 2 / (6 * freq) + g 2 1 / 2 := by
  have hf' : (freq : ℂ) ≠ 0 := ofReal_ne_zero.mpr hf.ne'
  simp only [cubicCoefficient, qSolve, effective, qInput, kInput, map_div₀, map_ofNat,
    map_mul, conj_ofReal, conj_I, ← Complex.mul_conj']
  rw [show 2 * (↑freq * -I) - ↑freq * I = -3 * ↑freq * I by ring]
  field_simp [hf', I_ne_zero]
  ring_nf
  simp [I_sq, sub_eq_add_neg]

/-- **Real first Lyapunov coefficient.** The two squared norms in the critical cubic coefficient
contribute only to its imaginary part. Thus $\ell_1=\operatorname{Re}(i g_{20}g_{11}+
\omega g_{21})/(2\omega^2)$.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5,
equations (3.18)–(3.20))][kuznetsov2004elements] (not read; unverified). -/
theorem firstLyapunov_eq {freq : ℝ} (hf : 0 < freq) (g : ℕ → ℕ → ℂ) :
    firstLyapunov freq g = (I * g 2 0 * g 1 1 + freq * g 2 1).re / (2 * freq ^ 2) := by
  rw [firstLyapunov, cubicCoefficient_critical hf]
  simp [div_eq_mul_inv, mul_re, mul_im, ← ofReal_pow, ← ofReal_inv]
  field_simp

private theorem realSmooth_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {x : E} {a b : E → ℂ} (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x)
    (h₀ : b x ≠ 0) : ContDiffAt ℝ n (fun u => a u / b u) x := by
  simpa only [div_eq_mul_inv, Function.comp_apply] using!
    ha.mul (((contDiffAt_inv ℂ h₀ (n := n)).restrict_scalars ℝ).comp x hb)

attribute [local fun_prop] realSmooth_div

private theorem regular_data {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {x : E} (l z : E → ℂ) (g : E → ℕ → ℕ → ℂ) (hn : (l x).im ≠ 0)
    (hl : ContDiffAt ℝ n l x) (hz : ContDiffAt ℝ n z x)
    (hg : ∀ j k, 2 ≤ j + k → j + k ≤ 3 → ContDiffAt ℝ n (fun u => g u j k) x) :
    ContDiffAt ℝ n (fun u => coordinate (l u) (g u) (z u)) x ∧
    ContDiffAt ℝ n (fun u => cubicCoefficient (l u) (g u)) x := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := divisors hn
  have h₅ := mul_ne_zero two_ne_zero h₁
  have h₆ := mul_ne_zero two_ne_zero h₂
  have hc {f : E → ℂ} (hf : ContDiffAt ℝ n f x) : ContDiffAt ℝ n (fun u => conj (f u)) x :=
    smooth_conj.contDiffAt.comp x hf
  have h20 := hg 2 0 (by decide) (by decide)
  have h11 := hg 1 1 (by decide) (by decide)
  have h02 := hg 0 2 (by decide) (by decide)
  have h30 := hg 3 0 (by decide) (by decide)
  have h21 := hg 2 1 (by decide) (by decide)
  have h12 := hg 1 2 (by decide) (by decide)
  have h03 := hg 0 3 (by decide) (by decide)
  have hcl := hc hl
  have hcz := hc hz
  have hc02 := hc (h02.div_const 2)
  have hc11 := hc h11
  have hc20 := hc (h20.div_const 2)
  constructor <;> dsimp only [coordinate, cubicCoefficient, qInput, kInput, qSolve, kSolve,
    effective, Quad.eval, Cub.eval] <;> fun_prop (disch := first | assumption | norm_num)

/-- **Parameter-dependent Hopf reduction.** Near a positive-frequency crossing, the same
polynomial normalizes every fiber. If the complex Taylor data are $C^r$ at the critical
parameter, then $W(\mu,z)$ is $C^r$ there jointly in parameter and state and $c_1(\mu)$ is
$C^r$ there as well. For a $C^5$ field its third derivatives have two continuous parameter
derivatives; no infinite parameter regularity is required. The chart in each state fiber is smooth.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5,
Lemma 3.6)][kuznetsov2004elements] (not read; unverified). -/
theorem normalForm_family {n : WithTop ℕ∞} (l : ℝ → ℂ) (g : ℝ → ℕ → ℕ → ℂ) (F : ℝ → ℂ → ℂ)
    (hpos : 0 < (l 0).im) (hl : ContDiffAt ℝ n l 0)
    (hg : ∀ j k, 2 ≤ j + k → j + k ≤ 3 → ContDiffAt ℝ n (fun u => g u j k) 0)
    (hF : ∀ᶠ u in 𝓝 0, (fun z => F u z - taylorField (l u) (g u) z) =O[𝓝 0] (fun z => z ^ 4)) :
    (∀ z : ℂ, ContDiffAt ℝ n (fun p : ℝ × ℂ => coordinate (l p.1) (g p.1) p.2) (0, z)) ∧
    ContDiffAt ℝ n (fun u => cubicCoefficient (l u) (g u)) 0 ∧
    ∀ᶠ u in 𝓝 0, Normalizes (l u) (cubicCoefficient (l u) (g u)) (F u)
      (coordinate (l u) (g u)) := by
  refine ⟨fun z => ?_, (regular_data l (fun _ => 0) g hpos.ne' hl contDiffAt_const hg).2, ?_⟩
  · exact (regular_data (E := ℝ × ℂ) (x := ((0 : ℝ), z)) (l ∘ Prod.fst) Prod.snd
      (fun p => g p.1) hpos.ne' (hl.comp (0, z) contDiffAt_fst) contDiffAt_snd
      (fun j k hj hk => (hg j k hj hk).comp (0, z) contDiffAt_fst)).1
  · have hp := (continuous_im.continuousAt.comp hl.continuousAt).eventually (lt_mem_nhds hpos)
    filter_upwards [hp, hF] with u hu hjet
    exact normalForm (ne_of_gt hu) (g u) (F u) hjet

/-- **Taylor coefficients after a change of complex amplitude and time.** With old amplitude
$z=au$, $a\ne0$, multiplying the vector field by $r$ sends $g_{jk}$ to
$g'_{jk}=(r/a)g_{jk}a^j\bar a^k$.

Source: [J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and
Bifurcations of Vector Fields* (§3.4,
equations (3.4.11), (3.4.25))][guckenheimerholmes1983nonlinear] (not read; unverified). -/
def reframe (r : ℝ) (a : ℂ) (g : ℕ → ℕ → ℂ) (j k : ℕ) : ℂ :=
  r / a * g j k * a ^ j * conj a ^ k

private theorem taylor_reframe {a : ℂ} (ha : a ≠ 0) (r : ℝ) (l : ℂ) (g : ℕ → ℕ → ℂ) (u : ℂ) :
    taylorField (r * l) (reframe r a g) u = r / a * taylorField l g (a * u) := by
  simp only [taylorField, reframe, Quad.eval, Cub.eval, qInput, kInput, map_mul]
  field_simp

private theorem lyapunov_reframe {a : ℂ} (ha : a ≠ 0) {r freq : ℝ} (hr : 0 < r)
    (hf : 0 < freq) (g : ℕ → ℕ → ℂ) :
    firstLyapunov (r * freq) (reframe r a g) = ‖a‖ ^ 2 * firstLyapunov freq g := by
  have he : I * reframe r a g 2 0 * reframe r a g 1 1 + ↑(r * freq) * reframe r a g 2 1 =
      ↑(r ^ 2 * ‖a‖ ^ 2) * (I * g 2 0 * g 1 1 + freq * g 2 1) := by
    push_cast
    rw [← Complex.mul_conj']
    unfold reframe
    field_simp
  rw [firstLyapunov_eq (mul_pos hr hf), firstLyapunov_eq hf, he, re_ofReal_mul]
  field_simp

private theorem complex_transition (e : ℂ ≃L[ℝ] ℂ) {freq : ℝ} (hf : 0 < freq)
    (h : e (freq * I) = freq * I * e 1) (z : ℂ) : e z = e 1 * z := by
  have hi : e I = I * e 1 := by
    change e (freq • I) = ↑freq * I * e 1 at h
    rw [map_smul, real_smul, mul_assoc] at h
    exact mul_left_cancel₀ (ofReal_ne_zero.mpr hf.ne') h
  have decomp : z = z.re • (1 : ℂ) + z.im • I := by simp [real_smul]
  conv_lhs => rw [decomp, map_add, map_smul, map_smul, hi]
  conv_rhs => rhs; rw [decomp]
  simp only [real_smul]
  ring

/-- **Invariance under real linear coordinates and positive time scaling.** Let $T$ be an
arbitrary invertible real linear change of plane coordinates and let $A,B$ be positive-frequency
eigencharts before and after that change. Their transition $E=A T^{-1} B^{-1}$ is multiplication
by $a=E(1)\ne0$. The Taylor field in the new chart and time is $rE^{-1}J(Eu)$, $r>0$;
its coefficient obeys $\ell'_1=|a|^2\ell_1$, including when $\ell_1=0$. Thus the sign does not
require either an amplitude normalization or an orientation assumption on $T$.

Source: [J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and
Bifurcations of Vector Fields* (§3.4,
equations (3.4.11), (3.4.25))][guckenheimerholmes1983nonlinear] (not read; unverified). -/
theorem firstLyapunov_linear_invariance (T A B : ℂ ≃L[ℝ] ℂ) (L : ℂ →L[ℝ] ℂ)
    {freq r : ℝ} (hf : 0 < freq) (hr : 0 < r) (g : ℕ → ℕ → ℂ)
    (hA : ∀ x, A (L x) = freq * I * A x) (hB : ∀ x, B (T (L x)) = freq * I * B (T x)) :
    let e := (B.symm.trans T.symm).trans A
    let a := e 1
    let g' := reframe r a g
    (∀ u, taylorField (↑(r * freq) * I) g' u = r • e.symm (taylorField (freq * I) g (e u))) ∧
    firstLyapunov (r * freq) g' = ‖a‖ ^ 2 * firstLyapunov freq g ∧
    Real.sign (firstLyapunov (r * freq) g') = Real.sign (firstLyapunov freq g) := by
  let e := (B.symm.trans T.symm).trans A
  let x := T.symm (B.symm 1)
  have hx : B (T x) = 1 := by simp [x]
  have he : e (freq * I) = freq * I * e 1 := by
    have hu := hB x
    rw [hx, mul_one] at hu
    conv_lhs => rw [← hu]
    simpa [e, x] using hA x
  have hs := complex_transition e hf he
  have ha : e 1 ≠ 0 := (map_ne_zero_iff e e.injective).mpr one_ne_zero
  have hinv (v : ℂ) : e.symm v = v / e 1 := by
    apply (eq_div_iff ha).mpr
    simpa only [mul_comm, e.apply_symm_apply] using (hs (e.symm v)).symm
  have hscale := lyapunov_reframe ha hr hf g
  refine ⟨fun u => ?_, hscale, ?_⟩
  · change taylorField (↑(r * freq) * I) (reframe r (e 1) g) u =
      r • e.symm (taylorField (freq * I) g (e u))
    rw [ofReal_mul, mul_assoc, taylor_reframe ha, hinv, hs u, real_smul]
    ring
  · have hp : 0 < ‖e 1‖ ^ 2 := pow_pos (norm_pos_iff.mpr ha) 2
    rw [hscale]
    rcases lt_trichotomy (firstLyapunov freq g) 0 with hn | hz | hpos
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hp hn), Real.sign_of_neg hn]
    · simp [hz]
    · rw [Real.sign_of_pos (mul_pos hp hpos), Real.sign_of_pos hpos]

/-- **Taylor expansion in monomials.** In degrees two and three, the factors $1/(j!k!)$ are
$1/2,1,1/2$ and $1/6,1/2,1/2,1/6$, respectively.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5,
equations (3.18)–(3.20))][kuznetsov2004elements] (not read; unverified). -/
theorem taylorField_apply (l : ℂ) (g : ℕ → ℕ → ℂ) (z : ℂ) :
    taylorField l g z = l * z + (g 2 0 / 2 * z ^ 2 + g 1 1 * z * conj z + g 0 2 / 2 * conj z ^ 2) +
      (g 3 0 / 6 * z ^ 3 + g 2 1 / 2 * z ^ 2 * conj z + g 1 2 / 2 * z * conj z ^ 2 +
        g 0 3 / 6 * conj z ^ 3) := by
  simp only [taylorField, qInput, kInput, Quad.eval, Cub.eval]

/-- **The two homological equations.** Writing $Q,K$ for the input homogeneous terms, there
exist homogeneous polynomials $H_2,H_3$ with no resonant monomial in $H_3$, such that
$W=z+H_2+H_3$, $Q+DH_2[\lambda z]=\lambda H_2$, and
$K+DH_2[Q]+DH_3[\lambda z]=\lambda H_3+c_1 z^2\bar z$.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5,
Lemma 3.6)][kuznetsov2004elements] (not read; unverified). -/
theorem homologicalEquations {l : ℂ} (hl : l.im ≠ 0) (g : ℕ → ℕ → ℂ) :
    let Q (z : ℂ) := g 2 0 / 2 * z ^ 2 + g 1 1 * z * conj z + g 0 2 / 2 * conj z ^ 2
    let K (z : ℂ) := g 3 0 / 6 * z ^ 3 + g 2 1 / 2 * z ^ 2 * conj z +
      g 1 2 / 2 * z * conj z ^ 2 + g 0 3 / 6 * conj z ^ 3
    ∃ a b c d e f : ℂ,
      let H (z : ℂ) := a * z ^ 2 + b * z * conj z + c * conj z ^ 2
      let P (z : ℂ) := d * z ^ 3 + e * z * conj z ^ 2 + f * conj z ^ 3
      ∀ z, coordinate l g z = z + H z + P z ∧
        Q z + fderiv ℝ H z (l * z) = l * H z ∧
        K z + fderiv ℝ H z (Q z) + fderiv ℝ P z (l * z) = l * P z +
          cubicCoefficient l g * z ^ 2 * conj z := by
  let h := qSolve l (qInput g)
  let s := effective (qInput g) h (kInput g)
  let k := kSolve l s
  refine ⟨h.a, h.b, h.c, k.a, k.c, k.d, fun z => ?_⟩
  have hk : (fun u => k.a * u ^ 3 + k.c * u * conj u ^ 2 + k.d * conj u ^ 3) = k.eval := by
    funext u
    simp [k, kSolve, Cub.eval]
  rw [hk]
  refine ⟨rfl, ?_, ?_⟩
  · change (qInput g).eval z + fderiv ℝ h.eval z (l * z) = l * h.eval z
    rw [Quad.deriv_eval]
    exact solve_two hl (qInput g) z
  · change (kInput g).eval z + fderiv ℝ h.eval z ((qInput g).eval z) +
      fderiv ℝ k.eval z (l * z) = l * k.eval z + s.b * z ^ 2 * conj z
    rw [Quad.deriv_eval, Cub.deriv_eval, ← effective_eval]
    exact solve_three hl s z

/-- **Already-normalized cubic.** If $g_{21}=2c$ is the only nonzero coefficient, then the
normalizing coordinate is the identity and the retained coefficient is exactly $c$.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5,
Lemma 3.6)][kuznetsov2004elements] (not read; unverified). -/
theorem resonant_only (l c : ℂ) :
    let g (j k : ℕ) := if j = 2 ∧ k = 1 then 2 * c else 0
    coordinate l g = id ∧ cubicCoefficient l g = c := by
  constructor
  · funext z
    simp [coordinate, qInput, kInput, qSolve, effective, kSolve, Quad.eval, Cub.eval]
  · simp [cubicCoefficient, qInput, kInput, qSolve, effective]

-- The two real directional derivatives are in the state plane, with parameter held fixed.
private def wirtinger (s : ℂ) (F : ℝ × ℂ → ℂ) (p : ℝ × ℂ) : ℂ :=
  (fderiv ℝ F p (0, 1) + s * fderiv ℝ F p (0, I)) / 2

/-- **Complex Taylor derivatives in a real plane.** For $z=x+iy$, the coefficients are
$g_{jk}(\mu)=\partial_z^j\partial_{\bar z}^k F(\mu,0)$, where
$\partial_z=(\partial_x-i\partial_y)/2$ and $\partial_{\bar z}=(\partial_x+i\partial_y)/2$.
These derivatives do not require the vector field to be holomorphic.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5,
equations (3.18)–(3.20))][kuznetsov2004elements] (not read; unverified). -/
def taylorCoefficient (F : ℝ × ℂ → ℂ) (μ : ℝ) (j k : ℕ) : ℂ :=
  (wirtinger (-I))^[j] ((wirtinger I)^[k] F) (μ, 0)

private theorem wirtinger_regular {F : ℝ × ℂ → ℂ} {p : ℝ × ℂ} (s : ℂ) (n : ℕ)
    (h : ContDiffAt ℝ (↑(n + 1 : ℕ)) F p) : ContDiffAt ℝ n (wirtinger s F) p := by
  have hd : ContDiffAt ℝ n (fderiv ℝ F) p := h.fderiv_right (by simp)
  exact ((hd.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (hd.clm_apply contDiffAt_const))).div_const 2

private theorem iter_wirtinger {F : ℝ × ℂ → ℂ} {p : ℝ × ℂ} (s : ℂ) (j n : ℕ)
    (h : ContDiffAt ℝ (↑(n + j : ℕ)) F p) : ContDiffAt ℝ n ((wirtinger s)^[j] F) p := by
  induction j generalizing n with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    apply wirtinger_regular s n
    apply ih
    simpa only [Nat.add_right_comm n 1 j, Nat.add_assoc] using h

private theorem coeff_regular {F : ℝ × ℂ → ℂ} (h : ContDiffAt ℝ 5 F (0, 0)) (j k : ℕ)
    (hk : j + k ≤ 3) : ContDiffAt ℝ 2 (fun μ => taylorCoefficient F μ j k) 0 := by
  have ht : 2 + j + k ≤ 5 := by omega
  have h₀ : ContDiffAt ℝ (↑(2 + j + k : ℕ)) F (0, 0) := h.of_le (by exact_mod_cast ht)
  have hs : ContDiffAt ℝ 2 (fun u : ℝ => (u, (0 : ℂ))) 0 := contDiffAt_id.prodMk contDiffAt_const
  have hd := iter_wirtinger (-I) j 2 (iter_wirtinger I k (2 + j) h₀)
  have hres := hd.comp (0 : ℝ) hs
  exact hres

/-- **Reduction for a five-times differentiable family.** In complex eigencoordinates suppose
$F(\mu,z)=J(\mu,z)+O(|z|^4)$, where $\lambda=g_{10}$ and the $g_{jk}$ are the mixed Taylor
derivatives of the field. If $F$ is $C^5$ at the origin and $\operatorname{Im}\lambda(0)>0$,
then $W(\mu,z)$ and $c_1(\mu)$ are $C^2$ at the critical parameter and the normal form holds
for all sufficiently small $|\mu|$. Each fixed-parameter chart is smooth. No separate regularity
assumption on any Taylor coefficient is needed.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5,
Lemma 3.6)][kuznetsov2004elements] (not read; unverified). -/
theorem normalForm_of_contDiff_five (F : ℝ × ℂ → ℂ) (h : ContDiffAt ℝ 5 F (0, 0)) :
    let g := taylorCoefficient F
    let l (u : ℝ) := g u 1 0
    0 < (l 0).im →
    (∀ᶠ u in 𝓝 0, (fun z => F (u, z) - taylorField (l u) (g u) z) =O[𝓝 0] (fun z => z ^ 4)) →
    (∀ z : ℂ, ContDiffAt ℝ 2 (fun p : ℝ × ℂ => coordinate (l p.1) (g p.1) p.2) (0, z)) ∧
    ContDiffAt ℝ 2 (fun u => cubicCoefficient (l u) (g u)) 0 ∧
    ∀ᶠ u in 𝓝 0, Normalizes (l u) (cubicCoefficient (l u) (g u)) (fun z => F (u, z))
      (coordinate (l u) (g u)) := by
  intro g l hp hexp
  exact normalForm_family l g (fun u z => F (u, z)) hp (coeff_regular h 1 0 (by decide))
    (fun j k _ hk => coeff_regular h j k hk) hexp

/-- **A common neighborhood for the fiber inverses.** For a $C^2$ family of third-order
Taylor data, the parameter-preserving map $(\mu,z)\mapsto(\mu,W(\mu,z))$ is itself locally
invertible at $(0,0)$, with $C^2$ local inverse. In particular its open domain contains one
product neighborhood, rather than just a separately chosen domain in each state fiber.

Source: [Yu. A. Kuznetsov, *Elements of Applied Bifurcation Theory* (§3.5,
Lemma 3.6)][kuznetsov2004elements] (not read; unverified). -/
theorem coordinate_common_neighborhood (l : ℝ → ℂ) (g : ℝ → ℕ → ℕ → ℂ) (hp : 0 < (l 0).im)
    (hl : ContDiffAt ℝ 2 l 0)
    (hg : ∀ j k, 2 ≤ j + k → j + k ≤ 3 → ContDiffAt ℝ 2 (fun u => g u j k) 0) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℂ) (ℝ × ℂ),
      (∀ p, e p = (p.1, coordinate (l p.1) (g p.1) p.2)) ∧ (0, 0) ∈ e.source ∧
      ContDiffAt ℝ 2 (e.symm : ℝ × ℂ → ℝ × ℂ) (0, 0) := by
  let W (p : ℝ × ℂ) := coordinate (l p.1) (g p.1) p.2
  have hs : ContDiffAt ℝ 2 W (0, 0) :=
    (regular_data (E := ℝ × ℂ) (x := (0, 0)) (l ∘ Prod.fst) Prod.snd (fun p => g p.1) hp.ne'
      (hl.comp (0, 0) contDiffAt_fst) contDiffAt_snd (fun j k hj hk =>
        (hg j k hj hk).comp (0, 0) contDiffAt_fst)).1
  have hbase (u : ℝ) : W (u, 0) = 0 := by simp [W, coordinate, Quad.eval, Cub.eval]
  have hstate := (normalForm hp.ne' (g 0) (taylorField (l 0) (g 0))
    (isBigO_refl_left _ _)).2.1
  let D := fderiv ℝ W (0, 0)
  have hD : HasFDerivAt W D (0, 0) := (hs.differentiableAt (by decide)).hasFDerivAt
  have hx := hD.comp (0 : ℝ) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) (0 : ℂ))
  have hz := hD.comp (0 : ℂ) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) (0 : ℂ))
  have hx' : D.comp (ContinuousLinearMap.inl ℝ ℝ ℂ) = 0 := by
    apply hx.unique
    simpa only [Function.comp_def, hbase] using hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) (0 : ℝ)
  have hz' := hz.unique hstate
  have hfull := hasFDerivAt_fst.prodMk hD
  let G (p : ℝ × ℂ) := (p.1, W p)
  have hG : HasFDerivAt G (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (0, 0) := by
    convert hfull using 1
    apply ContinuousLinearMap.ext
    rintro ⟨u, z⟩
    change (u, z) = (u, D (u, z))
    have hxv : D (u, 0) = 0 := congrArg (fun f : ℝ →L[ℝ] ℂ => f u) hx'
    have hzv : D (0, z) = z := congrArg (fun f : ℂ →L[ℝ] ℂ => f z) hz'
    rw [show (u, z) = (u, 0) + (0, z) by simp, map_add, hxv, hzv]
    simp
  have hreg : ContDiffAt ℝ 2 G (0, 0) := contDiffAt_fst.prodMk hs
  let e := hreg.toOpenPartialHomeomorph G (f' := ContinuousLinearEquiv.refl ℝ (ℝ × ℂ)) hG
    (by decide)
  have h₀ : G (0, 0) = (0, 0) := by simp [G, hbase]
  refine ⟨e, fun _ => rfl, hreg.mem_toOpenPartialHomeomorph_source
    (f' := ContinuousLinearEquiv.refl ℝ (ℝ × ℂ)) hG (by decide), ?_⟩
  have hi : ContDiffAt ℝ 2 (e.symm : ℝ × ℂ → ℝ × ℂ) (G (0, 0)) :=
    hreg.to_localInverse (f' := ContinuousLinearEquiv.refl ℝ (ℝ × ℂ)) hG (by decide)
  simpa only [h₀] using hi

end PlanarHopf
