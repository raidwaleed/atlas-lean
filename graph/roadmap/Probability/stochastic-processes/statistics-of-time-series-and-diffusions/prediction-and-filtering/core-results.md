# Prediction and smoothing of time series and random processes: core results

Predicting the future of a process, or recovering a hidden signal, from noisy past observations: linear least squares prediction, recursive filters for state space models, and nonlinear filtering.

Mathematics Subject Classification (MSC2020): 62M20.

## Depends on

- [Hidden Markov model](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/hidden-markov-models/hmm.md)

## Proof depends on

None.

## Expansion

These results of the subject have a page; the hypotheses and the exact statements are on the pages:

- [The best linear predictor as an orthogonal projection in the space of square-integrable random variables](best-linear-predictor-as-an-orthogonal-projection.md)
- [Rauch-Tung-Striebel smoother gives the exact smoothing distribution of a linear-Gaussian model](../../../../ComputerScience/machine-learning/hidden-markov-and-kalman-laws/linear-gaussian-filtering-and-smoothing/rauch-tung-striebel-smoother.md), in discrete time, for positive definite covariances of the observation noise and of the predicted state
- [Kalman–LQR duality and steady-state Riccati convergence](../../../../Physics/classical-mechanics/robot-estimation-and-slam/kalman-lqr-duality-and-steady-state-riccati-convergence.md), whose part 2 states the convergence of the covariance of the one-step prediction error of the Kalman filter to the stabilising Riccati solution, in discrete time
- [Van Handel: stability of the nonlinear filter for ergodic signals under nondegenerate observations](../../../../ComputerScience/machine-learning/hidden-markov-and-kalman-laws/nonlinear-filtering-equations-and-stability/stability-of-the-nonlinear-filter-for-ergodic-signals.md), in discrete time: when the signal starts from an initial law, the filters started from that law and from the invariant law merge in total variation almost surely if and only if the law of the signal converges to the invariant law in total variation
- [Uniform exponential forgetting of the initial law in strongly mixing hidden Markov filters](../../../../ComputerScience/machine-learning/hidden-markov-and-kalman-laws/hidden-markov-learning-and-structured-prediction/exponential-forgetting-in-hidden-markov-filters.md), in discrete time, when the transition kernel is bounded below and above by positive multiples of one probability measure
- [Atar-Zeitouni: observation-uniform Lyapunov exponent bound for finite-state nonlinear filters](../../../../ComputerScience/machine-learning/hidden-markov-and-kalman-laws/nonlinear-filtering-equations-and-stability/exponential-stability-of-the-nonlinear-filter.md), for an ergodic chain observed in white noise and two initial laws with positive entries; the bound is negative when all off-diagonal transition rates are positive
- [Ocone-Pardoux: asymptotic stability of the optimal filter with respect to its initial condition](../../../../ComputerScience/machine-learning/hidden-markov-and-kalman-laws/linear-gaussian-filtering-and-smoothing/kalman-bucy-filter-forgets-initial-condition.md), for the Kalman–Bucy filter of a stabilisable and detectable time-invariant linear model, started from the true Gaussian law of the initial state and from another Gaussian law

These results of other subjects, which this subject uses, have a page; the hypotheses and the exact statements are on the pages:

- [Kalman-Bucy filter and its Riccati differential equation](../../../../ComputerScience/machine-learning/hidden-markov-and-kalman-laws/linear-gaussian-filtering-and-smoothing/kalman-bucy-filter-and-riccati-equation.md) (60G35), in continuous time
- [Kallianpur-Striebel formula: the nonlinear filter as a Bayes formula on path space](../../../../ComputerScience/machine-learning/hidden-markov-and-kalman-laws/nonlinear-filtering-equations-and-stability/kallianpur-striebel-formula.md) (60G35)
- [Zakai equation for the unnormalized conditional distribution](../../../../ComputerScience/machine-learning/hidden-markov-and-kalman-laws/nonlinear-filtering-equations-and-stability/zakai-equation-for-the-unnormalized-filter.md) (60G35)

A good expansion replaces this node by pages that each state one result and cite the source they follow. At least this result, which belongs to another subject (code in brackets), is still missing; plan it in its own subject, whose node lists it, and link its page here:

- Wiener–Hopf equation and the causal Wiener filter by spectral factorization (93E10)

Search the graph for it first, and link a page that states it. Before you remove this node, compare the folder with a graduate textbook or a survey of the subject, and leave a node for each part of the subject that has no page.

## Related topics

- [Kalman filter](../../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/README.md)
- [Laws of hidden Markov and Kalman models](../../../../ComputerScience/machine-learning/hidden-markov-and-kalman-laws/README.md)
- [Data assimilation](../../../statistical-estimation/data-assimilation/README.md)
- [Autoregressive processes](../../../markov-chains/autoregressive-processes/README.md)
- [Stochastic differential equations](../../../stochastic-calculus/stochastic-differential-equations/README.md)
- [Filtering of multiscale reaction networks](../../../../Biology/systems-biology/stochastic-reaction-networks/filtering-of-multiscale-reaction-networks/README.md)

## Sources

- Associate Editors of Mathematical Reviews and zbMATH, [*MSC2020-Mathematics Subject Classification System*](https://msc2020.org/MSC_2020.pdf), 2020, code 62M20, for the scope of the subject.
