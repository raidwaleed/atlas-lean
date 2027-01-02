# One Gaussian coupling controls both early-stopping Wasserstein costs

Let $d\ge 1$ be an integer and $R\ge 0$ a real number. Let $q$ be a Borel probability measure on $\mathbb R^d$ with $q(\{x:\|x\|\le R\})=1$. No singularity assumption is needed. Take independent random vectors $X\sim q$ and $Z\sim\mathcal N(0,I_d)$. For $t\ge 0$ put

$$X_t=e^{-t}X+\sqrt{1-e^{-2t}}\,Z,\qquad q_t=\mathcal L(X_t).$$

The coupling $(X,X_t)$ of the data law and its forward Ornstein–Uhlenbeck marginal has squared Euclidean cost

$$E\|X-X_t\|^2=(1-e^{-t})^2 E\|X\|^2+(1-e^{-2t})d.$$

For the Wasserstein distances of orders one and two with Euclidean ground distance,

$$W_1(q,q_t)\le W_2(q,q_t)\le\sqrt{(1-e^{-t})^2R^2+(1-e^{-2t})d}\le\sqrt{t^2R^2+2td}.$$

At $t=0$ one has $q_0=q$ and every term in this chain is zero. The estimate bounds the cost of stopping an exact reverse process at the marginal $q_t$ instead of continuing to $q$. It does not require that this coupling be optimal.

## Depends on

- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md): the forward time convention.
- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md): the infimum over couplings with its $p$th root.

## Proof depends on

- [Every coupling bounds the Wasserstein distance](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-le-of-is-coupling.md): the bound from the displayed squared cost.
- [Monotonicity of the Wasserstein distances in the exponent](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-mono.md): comparison of orders one and two.
- [Linear lower bound for the exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md): the short-time estimate.

## Expansion

Distinguish the exact cost of this coupling from the upper bounds on the two distances under the stated time normalization.

## Sources

- V. De Bortoli, [*Convergence of denoising diffusion models under the manifold hypothesis*](https://openreview.net/forum?id=MhK5aXo3gB), Transactions on Machine Learning Research (2022), Section 3 (not read; unverified), for the early-stopping question on lower-dimensional data. The coupling cost and bounds are derived here.
