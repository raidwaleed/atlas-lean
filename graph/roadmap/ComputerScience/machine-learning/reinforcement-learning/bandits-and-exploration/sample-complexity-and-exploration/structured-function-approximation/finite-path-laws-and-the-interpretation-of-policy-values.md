# Finite path laws and the interpretation of policy values

Consider an episodic Markov decision process with measurable state and action spaces $S,A$,
nonnegative integer horizon $H$, probability kernels $P_t$ from $S \times A$ to $S$, and
measurable rewards $r_t : S \times A \to [0,1]$ for $t = 1,\ldots,H$. All products carry the
product $\sigma$-algebra.

For a deterministic policy with measurable maps $\pi_t : S \to A$, let $V_t,Q_t$ be the
[recursively defined values](measurability-and-bounds-in-a-finite-horizon-policy-recursion.md).
At stage $h$, give $X_h$ the Dirac law at $x \in S$. Take $A_t = \pi_t(X_t)$ and draw each
next state $X_{t+1}$ from $P_t(\cdot \mid X_t,A_t)$ for $t=h,\ldots,H$. This gives a
probability law on the paths $(X_h,A_h,\ldots,X_H,A_H,X_{H+1})$. For every $1 \le h \le H$,

$$
V_h(x) = \mathbb E\!\left[\sum_{t=h}^H r_t(X_t,A_t)\right].
$$

For every $a \in A$, $Q_h(x,a)$ is the expectation of the same sum under the law that
uses $a$ at stage $h$ and follows $\pi$ thereafter.

More generally, a randomized policy may use the entire history. Let
$D_t = (S \times A)^{t-1} \times S$ be the space of histories through state $X_t$ for
$1 \le t \le H+1$. Take a probability kernel $K_t$ from $D_t$ to $A$ for each $1 \le t \le H$.
Starting with the Dirac law at any $u \in D_h$ for $1 \le h \le H$, the successive action kernels
$K_t$ and transitions $P_t$ determine a probability law on $D_{H+1}$. At each step $t$ from
$h$ through $H$, the action uses the full history and the transition uses its last state and
the new action.

Write $x_t(v)$ for the last state of $v \in D_t$ and $(v,a,y)$ for the history extended by
action $a$ and state $y$. Set $W_{H+1}=0$ and define backwards

$$
B_t(v,a) = r_t(x_t(v),a) + \int_S W_{t+1}(v,a,y)\,P_t(dy \mid x_t(v),a),
\qquad W_t(v) = \int_A B_t(v,a)\,K_t(da \mid v).
$$

Both functions are measurable and take values in $[0,H-t+1]$. The expected reward sum from
stage $h$ through $H$ is $W_h(u)$, or $B_h(u,a)$ if the first action is fixed at $a$ instead.
At $h=H+1$, including the start when $H=0$, the path stops at the given state or history,
the sum is zero, and there is no first action.

## Depends on

- [Linear MDP](linear-mdp.md), for the episodic setting only
- [A probability law at every input](../../../../../../Probability/kernels/markov-kernels/a-probability-law-at-every-input.md)
- [Measurability and bounds in a finite-horizon policy recursion](measurability-and-bounds-in-a-finite-horizon-policy-recursion.md)
- [Point masses along a measurable map](../../../../../../Probability/kernels/kernels-of-deterministic-maps/point-masses-along-a-measurable-map.md)

## Proof depends on

- [Measurability of a parameter-dependent kernel integral](../../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/measurable-kernel-integral.md)
- [Joint measure of a measure and a kernel](../../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/measure-kernel-product.md)
- [Tonelli's theorem for a measure and a kernel](../../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/lintegral-comp-prod.md)

## Sources

- The result is derived here using the linked conventions for policies, kernels, and joint measures.
