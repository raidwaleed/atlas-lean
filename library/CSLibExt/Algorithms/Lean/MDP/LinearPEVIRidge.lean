/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PessimisticValueIteration
public import CSLibExt.MachineLearning.Regression.LeastSquares
import Mathlib.Tactic

/-!
# Ridge updates for pessimistic value iteration in linear MDPs

For finite actions and $\lambda>0$, the linear updates fit a ridge regression of the responses
$y_h^\tau = r_h^\tau + \widehat V_{h+1}(x_{h+1}^\tau)$ on the features
$u_h^\tau = \phi(x_h^\tau, a_h^\tau)$ of $K$ trajectories: with the ridge matrix
$\Lambda_h = \lambda I_d + \sum_\tau u_h^\tau (u_h^\tau)^\top$ the fitted weight is
$\widehat w_h = \Lambda_h^{-1} \sum_\tau u_h^\tau y_h^\tau$, the estimated backup is
$\phi(x, a)^\top \widehat w_h$ and the penalty is
$\Gamma_h(x, a) = \beta \sqrt{\phi(x, a)^\top \Lambda_h^{-1} \phi(x, a)}$. These updates in the
meta-algorithm of pessimistic value iteration give the algorithm of Jin, Yang and Wang for linear
MDPs. For a finite nonempty set of actions a run exists, $\Lambda_h$ is symmetric with
$\Lambda_h - \lambda I_d$ positive semidefinite, for $\lambda > 0$ the fitted weight is the only
minimizer of the ridge objective, and the estimates of a run satisfy
$0 \le \widehat V_h \le H - h + 1$.

* `design`, `ridgeMatrix`, `fittedWeight`, `ridgeBackup`, `ellipticalPenalty`: the ridge matrix
  $\Lambda_h$, the fitted weight $\widehat w_h$, the estimated backup and the penalty.
* `IsLinearPEVIRun`, `exists_isLinearPEVIRun`: runs for finite action sets, with existence for
  nonempty finite action sets and all real $\lambda$ and $\beta$.
* `posSemidef_ridgeMatrix_sub`: $\Lambda_h$ is symmetric and $\Lambda_h - \lambda I$ is positive
  semidefinite.
* `fittedWeight_spec`: for $\lambda > 0$, $\widehat w_h$ is the only minimizer of
  $\sum_\tau (y_h^\tau - (u_h^\tau)^\top w)^2 + \lambda \|w\|_2^2$.
* `value_mem_Icc`: the estimates of a run lie in $[0, H - h + 1]$.

**Reading.** The linear algorithm is the meta-algorithm of pessimistic value iteration with one
ridge regression per stage and an elliptical penalty.

## Implementation notes

The dataset is given by the states `x τ h` for the stages $h = 1, \ldots, H + 1$ and the actions
`a τ h` and real rewards `r τ h` for $h = 1, \ldots, H$, numbered from $0$, as in
`Cslib.Algorithms.Lean.MarkovDecision.CountableEpisodicMDP.IsCompliant`. The ridge matrix is
`Xᵀ X + λ I` and the fitted weight `LeastSquares.ridgeEstimate` for the design matrix `X` of the
features. A run satisfies `IsPessimisticValueIteration` for these backups and penalties on a fixed
dataset. The policy at a state may be any maximizing distribution. For finite nonempty action sets,
`exists_isPessimisticValueIteration` supplies a run.

## References

* Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline RL?*, ICML 2021, PMLR
  139, §§2.2, 4.1 and 4.2, Algorithms 1 and 2, (4.5) to (4.7).
-/

@[expose] public section

open Matrix Set

namespace Cslib.Algorithms.Lean.MarkovDecision.LinearPEVI

variable {S A ι : Type*} [Fintype ι] [DecidableEq ι] {H K : ℕ}

/-- **The design matrix of stage $h$ is the $K \times d$ matrix whose row $\tau$ is the feature
vector $u_h^\tau = \phi(x_h^\tau, a_h^\tau)$.** For a set of states $S$, a set of actions $A$, a
finite set $\iota$ with $d$ elements, a feature map $\phi : S \times A \to \mathbb{R}^d$ and a
dataset of $K$ trajectories with states $x_h^\tau$, actions $a_h^\tau$ and real rewards $r_h^\tau$,
write $u_h^\tau = \phi(x_h^\tau, a_h^\tau)$ for the feature vector of trajectory $\tau$ at stage
$h$.

Source: introduced here, as notation. -/
noncomputable def design (φ : S × A → EuclideanSpace ℝ ι) (x : Fin K → Fin (H + 1) → S)
    (a : Fin K → Fin H → A) (h : Fin H) : Matrix (Fin K) ι ℝ :=
  Matrix.of fun τ i => φ (x τ h.castSucc, a τ h) i

/-- **The ridge matrix of stage $h$ with ridge parameter $\lambda$ is
$\Lambda_h = \lambda I_d + \sum_{\tau=1}^K u_h^\tau (u_h^\tau)^\top$.** For a set of states $S$, a
set of actions $A$, a finite set $\iota$ with $d$ elements, a feature map
$\phi : S \times A \to \mathbb{R}^d$ and a dataset of $K$ trajectories with states $x_h^\tau$,
actions $a_h^\tau$ and real rewards $r_h^\tau$, write $u_h^\tau = \phi(x_h^\tau, a_h^\tau)$ for the
feature vector of trajectory $\tau$ at stage $h$. Here $I_d$ is the identity matrix.

Source: in substance, Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline
RL?*, ICML 2021, PMLR 139, Algorithm 2, (4.5). -/
noncomputable def ridgeMatrix (φ : S × A → EuclideanSpace ℝ ι) (x : Fin K → Fin (H + 1) → S)
    (a : Fin K → Fin H → A) (lam : ℝ) (h : Fin H) : Matrix ι ι ℝ :=
  (design φ x a h)ᵀ * design φ x a h + lam • 1

/-- **The fitted weight of stage $h$ for a next value $f : S \to \mathbb{R}$ is the ridge estimate
$\widehat w_h = \Lambda_h^{-1} \sum_{\tau=1}^K u_h^\tau y_h^\tau$ of the responses
$y_h^\tau = r_h^\tau + f(x_{h+1}^\tau)$.** For a set of states $S$, a set of actions $A$, a finite
set $\iota$ with $d$ elements, a feature map $\phi : S \times A \to \mathbb{R}^d$ and a dataset of
$K$ trajectories with states $x_h^\tau$, actions $a_h^\tau$ and real rewards $r_h^\tau$, write
$u_h^\tau = \phi(x_h^\tau, a_h^\tau)$ for the feature vector of trajectory $\tau$ at stage $h$. The
inverse of a singular matrix is taken to be $0$; for $\lambda > 0$ the matrix $\Lambda_h$ is
invertible.

Source: in substance, Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline
RL?*, ICML 2021, PMLR 139, Algorithm 2, (4.6). -/
noncomputable def fittedWeight (φ : S × A → EuclideanSpace ℝ ι) (x : Fin K → Fin (H + 1) → S)
    (a : Fin K → Fin H → A) (r : Fin K → Fin H → ℝ) (lam : ℝ) (h : Fin H) (f : S → ℝ) :
    ι → ℝ :=
  Cslib.MachineLearning.LeastSquares.ridgeEstimate (design φ x a h)
    (fun τ => r τ h + f (x τ h.succ)) lam

/-- **The estimated backup of stage $h$ for a next value $f$ is
$(\widehat{\mathbb{B}}_h f)(x, a) = \phi(x, a)^\top \widehat w_h$, with the fitted weight
$\widehat w_h$ of the responses $r_h^\tau + f(x_{h+1}^\tau)$.** For a set of states $S$, a set of
actions $A$, a finite set $\iota$ with $d$ elements, a feature map
$\phi : S \times A \to \mathbb{R}^d$ and a dataset of $K$ trajectories with states $x_h^\tau$,
actions $a_h^\tau$ and real rewards $r_h^\tau$, write $u_h^\tau = \phi(x_h^\tau, a_h^\tau)$ for the
feature vector of trajectory $\tau$ at stage $h$.

Source: in substance, Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline
RL?*, ICML 2021, PMLR 139, Algorithm 2, (4.6). -/
noncomputable def ridgeBackup (φ : S × A → EuclideanSpace ℝ ι) (x : Fin K → Fin (H + 1) → S)
    (a : Fin K → Fin H → A) (r : Fin K → Fin H → ℝ) (lam : ℝ) (h : Fin H) (f : S → ℝ)
    (s : S) (b : A) : ℝ :=
  (φ (s, b) : ι → ℝ) ⬝ᵥ fittedWeight φ x a r lam h f

/-- **The elliptical penalty of stage $h$ is
$\Gamma_h(x, a) = \beta \sqrt{\phi(x, a)^\top \Lambda_h^{-1} \phi(x, a)}$, the same for every next
value.** For a set of states $S$, a set of actions $A$, a finite set $\iota$ with $d$ elements, a
feature map $\phi : S \times A \to \mathbb{R}^d$ and a dataset of $K$ trajectories with states
$x_h^\tau$, actions $a_h^\tau$ and real rewards $r_h^\tau$, write
$u_h^\tau = \phi(x_h^\tau, a_h^\tau)$ for the feature vector of trajectory $\tau$ at stage $h$. Here
$\beta$ is the penalty scale and $\Lambda_h$ the ridge matrix. For $\lambda>0$ the square root is
the norm for $\Lambda_h^{-1}$. A singular matrix has inverse $0$ by convention, and the square root
of a negative number is $0$.

Source: in substance, Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline
RL?*, ICML 2021, PMLR 139, Algorithm 2, (4.7). -/
noncomputable def ellipticalPenalty (φ : S × A → EuclideanSpace ℝ ι)
    (x : Fin K → Fin (H + 1) → S) (a : Fin K → Fin H → A) (lam β : ℝ) (h : Fin H) (_f : S → ℝ)
    (s : S) (b : A) : ℝ :=
  β * √((φ (s, b) : ι → ℝ) ⬝ᵥ ((ridgeMatrix φ x a lam h)⁻¹ *ᵥ (φ (s, b) : ι → ℝ)))

/-- **A run of pessimistic value iteration with the linear ridge updates, with ridge parameter
$\lambda$ and penalty scale $\beta$, is a run of pessimistic value iteration whose estimated backups
are $(\widehat{\mathbb{B}}_h f)(x, a) = \phi(x, a)^\top \widehat w_h$ and whose penalties are
$\Gamma_h(x, a) = \beta \sqrt{\phi(x,a)^\top \Lambda_h^{-1}\phi(x,a)}$: $\widehat V_{H+1} = 0$,
$\widehat Q_h(x, a) = \max\{0, \min\{\phi(x, a)^\top \widehat w_h - \Gamma_h(x, a), H - h + 1\}\}$,
the action distribution $\widehat\pi_h(\cdot \mid x)$ maximizes the mean of $\widehat Q_h(x, \cdot)$
and $\widehat V_h(x)$ is this maximal mean.** For a set of states $S$, a set of actions $A$, a
finite set $\iota$ with $d$ elements, a feature map $\phi : S \times A \to \mathbb{R}^d$ and a
dataset of $K$ trajectories with states $x_h^\tau$, actions $a_h^\tau$ and real rewards $r_h^\tau$,
write $u_h^\tau = \phi(x_h^\tau, a_h^\tau)$ for the feature vector of trajectory $\tau$ at stage
$h$. The set of actions is finite, and $\widehat w_h$ is the fitted weight of the responses
$r_h^\tau + \widehat V_{h+1}(x_{h+1}^\tau)$. The output $\mathrm{Pess}(\mathcal D)$ is the policy
$(\widehat\pi_h)_{h=1}^H$. Stage $h$ here has index $h-1$ in the arrays. A singular matrix has
inverse $0$ by convention, and a negative argument has square root $0$.

Source: in substance, Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline
RL?*, ICML 2021, PMLR 139, §§2.2, 4.1 and 4.2, Algorithms 1 and 2, (4.5) to (4.7). -/
def IsLinearPEVIRun [Fintype A] (φ : S × A → EuclideanSpace ℝ ι) (x : Fin K → Fin (H + 1) → S)
    (a : Fin K → Fin H → A) (r : Fin K → Fin H → ℝ) (lam β : ℝ) (V : Fin (H + 1) → S → ℝ)
    (Q : Fin H → S → A → ℝ) (π : Fin H → Simplex.StochasticPolicy S A) : Prop :=
  IsPessimisticValueIteration (ridgeBackup φ x a r lam) (ellipticalPenalty φ x a lam β) V Q π

/-- **For a nonempty finite set of actions $A$, a set of states $S$, a finite set $\iota$, a feature
map $\phi : S \times A \to \mathbb{R}^d$, every dataset and all real $\lambda$ and $\beta$,
pessimistic value iteration with the linear ridge updates has a run.** The maxima of the algorithm
are attained at every stage and state.

Source: derived here. -/
theorem exists_isLinearPEVIRun [Fintype A] [Nonempty A] (φ : S × A → EuclideanSpace ℝ ι)
    (x : Fin K → Fin (H + 1) → S) (a : Fin K → Fin H → A) (r : Fin K → Fin H → ℝ)
    (lam β : ℝ) : ∃ V Q π, IsLinearPEVIRun φ x a r lam β V Q π := by
  obtain ⟨V, Q, g, -, h⟩ := exists_isPessimisticValueIteration (S := S) (A := A) (H := H)
    (ridgeBackup φ x a r lam) (ellipticalPenalty φ x a lam β)
  exact ⟨V, Q, _, h⟩

omit [Fintype ι] in
/-- **For a set of states $S$, a set of actions $A$, a finite set $\iota$, a feature map
$\phi : S \times A \to \mathbb{R}^d$, every dataset and every real $\lambda$, the ridge matrix
$\Lambda_h$ of every stage is real symmetric and $\Lambda_h - \lambda I$ is positive
semidefinite.** Here $I$ is the identity matrix and $\Lambda_h - \lambda I$ is the Gram matrix
$\sum_\tau u_h^\tau (u_h^\tau)^\top$ of the features.

Source: derived here. -/
theorem posSemidef_ridgeMatrix_sub (φ : S × A → EuclideanSpace ℝ ι)
    (x : Fin K → Fin (H + 1) → S) (a : Fin K → Fin H → A) (lam : ℝ) (h : Fin H) :
    (ridgeMatrix φ x a lam h).IsHermitian ∧ (ridgeMatrix φ x a lam h - lam • 1).PosSemidef := by
  refine ⟨?_, ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp [ridgeMatrix, transpose_add, transpose_mul]
  · rw [ridgeMatrix, add_sub_cancel_right, ← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self _

/-- **For a set of states $S$, a set of actions $A$, a finite set $\iota$, a feature map
$\phi : S \times A \to \mathbb{R}^d$, every dataset, $\lambda > 0$, every stage $h$ and every next
value $f : S \to \mathbb{R}$, the fitted weight $\widehat w_h$ is the only minimizer over
$w \in \mathbb{R}^d$ of the ridge objective
$\sum_{\tau=1}^K (y_h^\tau - (u_h^\tau)^\top w)^2 + \lambda \|w\|_2^2$, with
$y_h^\tau = r_h^\tau + f(x_{h+1}^\tau)$.**

Source: in substance, Y. Jin, Z. Yang and Z. Wang, *Is Pessimism Provably Efficient for Offline
RL?*, ICML 2021, PMLR 139, Algorithm 2, (4.6). -/
theorem fittedWeight_spec (φ : S × A → EuclideanSpace ℝ ι) (x : Fin K → Fin (H + 1) → S)
    (a : Fin K → Fin H → A) (r : Fin K → Fin H → ℝ) {lam : ℝ} (hlam : 0 < lam) (h : Fin H)
    (f : S → ℝ) :
    let obj := fun w : ι → ℝ => ∑ τ, (r τ h + f (x τ h.succ) -
      (φ (x τ h.castSucc, a τ h) : ι → ℝ) ⬝ᵥ w) ^ 2 + lam * (w ⬝ᵥ w)
    (∀ w, obj (fittedWeight φ x a r lam h f) ≤ obj w) ∧
      ∀ w, obj w ≤ obj (fittedWeight φ x a r lam h f) → w = fittedWeight φ x a r lam h f := by
  intro obj
  have hobj : ∀ w, obj w = Cslib.MachineLearning.LeastSquares.ridge (design φ x a h)
      (fun τ => r τ h + f (x τ h.succ)) lam w := fun w => by
    simp only [obj, Cslib.MachineLearning.LeastSquares.ridge,
      Cslib.MachineLearning.LeastSquares.rss_eq_sum]
    congr 1
  refine ⟨fun w => ?_, fun w hw => ?_⟩
  · rw [hobj, hobj]
    exact Cslib.MachineLearning.LeastSquares.ridge_le_ridgeEstimate _ _ hlam w
  · rw [hobj, hobj] at hw
    exact Cslib.MachineLearning.LeastSquares.eq_ridgeEstimate_of_ridge_le _ _ hlam hw

/-- **For a finite set of actions $A$, a set of states $S$, a finite set $\iota$,
a feature map $\phi$, every dataset and all real $\lambda$ and $\beta$, the estimates of a run of
pessimistic value iteration with the linear ridge updates satisfy
$0 \le \widehat V_h(x) \le H - h + 1$ at every stage $h = 1, \ldots, H + 1$ and state $x$.** In the
numbering from $0$ of the stages, the estimate of stage $k$ lies in $[0, H - k]$.

Source: derived here. -/
theorem value_mem_Icc [Fintype A] {φ : S × A → EuclideanSpace ℝ ι}
    {x : Fin K → Fin (H + 1) → S} {a : Fin K → Fin H → A} {r : Fin K → Fin H → ℝ} {lam β : ℝ}
    {V : Fin (H + 1) → S → ℝ} {Q : Fin H → S → A → ℝ}
    {π : Fin H → Simplex.StochasticPolicy S A} (hrun : IsLinearPEVIRun φ x a r lam β V Q π)
    (k : Fin (H + 1)) (s : S) : V k s ∈ Icc 0 ((H : ℝ) - k) := by
  induction k using Fin.lastCases with
  | last => rw [hrun.value_last]; simp
  | cast h =>
    have hQ : ∀ b, Q h s b ∈ Icc 0 ((H : ℝ) - h) := fun b => by
      rw [hrun.qfun_eq]
      have : (0 : ℝ) ≤ H - h := by
        have := h.isLt; rw [sub_nonneg]; exact_mod_cast this.le
      exact ⟨le_max_right _ _, max_le (min_le_right _ _) this⟩
    rw [hrun.value_castSucc, Fin.val_castSucc]
    refine ⟨?_, Simplex.StochasticPolicy.expect_le_of_forall_le _ fun b => (hQ b).2⟩
    calc (0 : ℝ) = (π h).expect (fun _ => 0) s := by
          simp [Simplex.StochasticPolicy.expect]
      _ ≤ _ := Simplex.StochasticPolicy.expect_mono _ fun b => (hQ b).1

end Cslib.Algorithms.Lean.MarkovDecision.LinearPEVI
