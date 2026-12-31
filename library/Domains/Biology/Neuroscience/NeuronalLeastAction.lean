/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

@[expose] public section

namespace WantedExt.Biology.NeuronalLeastActionWanted

/-- **Neuronal network.** A network with $n$ network neurons and $m$ input neurons consists of input
weights $W_{\mathrm{in}} \in \mathbb{R}^{n \times m}$, recurrent weights
$W_{\mathrm{net}} \in \mathbb{R}^{n \times n}$, a transfer function
$\rho : \mathbb{R} \to \mathbb{R}$, real parameters $\tau$ (time constant) and $\beta$ (nudging
strength), a set $O$ of output neurons among the network neurons, input voltages
$u_{\mathrm{in},j}(t)$ for the input neurons and target voltages $u^*_i(t)$ for the network neurons.
Network and input neurons are indexed separately. -/
structure Network (n m : ℕ) where
  inputWeights : Matrix (Fin n) (Fin m) ℝ
  recurrentWeights : Matrix (Fin n) (Fin n) ℝ
  transfer : ℝ → ℝ
  tau : ℝ
  beta : ℝ
  outputs : Finset (Fin n)
  inputVoltage : ℝ → Fin m → ℝ
  targetVoltage : ℝ → Fin n → ℝ

/-- **The weighted rate sum $\sum_j W_{ij} \bar r_j$.** For a network with input weights
$W_{\mathrm{in}}$, recurrent weights $W_{\mathrm{net}}$ and transfer function $\rho$, network
voltages $v$ at time $t$ and a network neuron $i$, the sum $\sum_j W_{ij} \bar r_j$ over the input
and network neurons $j$, with the rates $\bar r_j = \rho(u_{\mathrm{in},j}(t))$ of the input
neurons and $\bar r_j = \rho(v_j)$ of the network neurons:
$(W_{\mathrm{in}}\,\rho(u_{\mathrm{in}}(t)))_i + (W_{\mathrm{net}}\,\rho(v))_i$.

Source: as defined on the repository page
`euler-lagrange-dynamics-of-the-neuronal-least-action-principle.md` in the folder
`neuronal-least-action-principle/` of `graph/roadmap/Biology/mathematical-neuroscience/part-02/`
`neural-dynamics-connectivity-inference-and-network-statistics/`, which credits [W. Senn, D. Dold,
A. F. Kungl, B. Ellenberger, J. Jordan, Y. Bengio, J. Sacramento, M. A. Petrovici, *A neuronal
least-action principle for real-time learning in cortical circuits*][senn2024leastaction] (Results,
Eqs (1)–(7b), and Methods (Euler–Lagrange equations as inverse low-pass filters; deriving the
network dynamics)) (not read; unverified). -/
noncomputable def filteredDrive {n m : ℕ} (M : Network n m)
    (t : ℝ) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  (M.inputWeights.mulVec (fun j => M.transfer (M.inputVoltage t j))) i +
    (M.recurrentWeights.mulVec (fun j => M.transfer (v j))) i

/-- **Somato-dendritic mismatch error.** For a network, network voltages $v$ at time $t$ and a
network neuron $i$, the mismatch error $\bar e_i = v_i - \sum_j W_{ij} \bar r_j$, with the rates
$\bar r_j = \rho(u_{\mathrm{in},j}(t))$ of the input neurons and $\bar r_j = \rho(v_j)$ of the
network neurons.

Source: as defined on the repository page
`euler-lagrange-dynamics-of-the-neuronal-least-action-principle.md` in the folder
`neuronal-least-action-principle/` of `graph/roadmap/Biology/mathematical-neuroscience/part-02/`
`neural-dynamics-connectivity-inference-and-network-statistics/`, which credits [W. Senn, D. Dold,
A. F. Kungl, B. Ellenberger, J. Jordan, Y. Bengio, J. Sacramento, M. A. Petrovici, *A neuronal
least-action principle for real-time learning in cortical circuits*][senn2024leastaction] (Results,
Eqs (1)–(7b), and Methods (Euler–Lagrange equations as inverse low-pass filters; deriving the
network dynamics)) (not read; unverified). -/
noncomputable def mismatch {n m : ℕ} (M : Network n m)
    (t : ℝ) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  v i - filteredDrive M t v i

/-- **Target error.** For a network with output neurons $O$ and target voltages $u^*$, network
voltages $v$ at time $t$ and a network neuron $i$, the target error
$\bar e^*_i = u^*_i(t) - v_i$ if $i \in O$ and $\bar e^*_i = 0$ otherwise.

Source: as defined on the repository page
`euler-lagrange-dynamics-of-the-neuronal-least-action-principle.md` in the folder
`neuronal-least-action-principle/` of `graph/roadmap/Biology/mathematical-neuroscience/part-02/`
`neural-dynamics-connectivity-inference-and-network-statistics/`, which credits [W. Senn, D. Dold,
A. F. Kungl, B. Ellenberger, J. Jordan, Y. Bengio, J. Sacramento, M. A. Petrovici, *A neuronal
least-action principle for real-time learning in cortical circuits*][senn2024leastaction] (Results,
Eqs (1)–(7b), and Methods (Euler–Lagrange equations as inverse low-pass filters; deriving the
network dynamics)) (not read; unverified). -/
noncomputable def targetError {n m : ℕ} (M : Network n m)
    (t : ℝ) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i ∈ M.outputs then M.targetVoltage t i - v i else 0

/-- **Error residual.** For a voltage path $u$, a time $t$ and a network neuron $i$, the value
$\bar e_i - \rho'(u_i(t))\,(W_{\mathrm{net}}^{\mathsf T} \bar e)_i - \beta\,\bar e^*_i$. Here
$\bar e_k = u_k(t) - (W_{\mathrm{in}}\,\rho(u_{\mathrm{in}}(t)))_k -
(W_{\mathrm{net}}\,\rho(u(t)))_k$;
$\bar e^*_i = u^*_i(t) - u_i(t)$ if $i \in O$ and $0$ otherwise; and $\rho'$ is the derivative of
the transfer function in its voltage argument (not a time derivative; $0$ where it does not exist).
-/
noncomputable def errorResidual {n m : ℕ} (M : Network n m)
    (u : ℝ → Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ :=
  mismatch M t (u t) i -
    deriv M.transfer (u t i) *
      (M.recurrentWeights.transpose.mulVec (mismatch M t (u t))) i -
    M.beta * targetError M t (u t) i

end WantedExt.Biology.NeuronalLeastActionWanted
