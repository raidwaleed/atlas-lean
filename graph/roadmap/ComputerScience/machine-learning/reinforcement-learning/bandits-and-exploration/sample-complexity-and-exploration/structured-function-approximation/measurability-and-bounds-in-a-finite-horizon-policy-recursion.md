# Measurability and bounds in a finite-horizon policy recursion

Let $S$ and $A$ be measurable spaces of states and actions, and let the horizon $H$ be a
nonnegative integer. At each stage $h = 1,\ldots,H$ of an episodic Markov decision process,
let $P_h$ be a probability kernel from $S \times A$ to $S$ and let the reward
$r_h : S \times A \to [0,1]$ be measurable. Use the product $\sigma$-algebra on $S \times A$.
No linearity of the transitions or rewards is assumed.

Fix a deterministic policy given by measurable maps $\pi_h : S \to A$. Starting with
$V_{H+1} = 0$ on $S$, define the action values $Q_h = Q_h^\pi$ and state values $V_h = V_h^\pi$
backwards for $h = H,\ldots,1$ by

$$
Q_h(x,a) = r_h(x,a) + \int_S V_{h+1}(y)\,P_h(dy \mid x,a),
\qquad V_h(x) = Q_h(x,\pi_h(x)).
$$

Every integral is finite. At each stage $h$, the functions $Q_h$ on $S \times A$ and $V_h$
on $S$ are measurable and both take values in $[0,H-h+1]$. When $H=0$ only the terminal
function $V_1=0$ occurs.

## Depends on

- [Linear MDP](linear-mdp.md), for the episodic setting only
- [A probability law at every input](../../../../../../Probability/kernels/markov-kernels/a-probability-law-at-every-input.md)

## Proof depends on

- [Integrating a nonnegative measurable function](../../../../../../Probability/kernels/measurability-of-a-kernel-integral/integrating-a-nonnegative-measurable-function.md)

## Sources

- The result is derived here using the linked conventions for episodic processes and kernels.
