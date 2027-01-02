# Gradient descent on a differentiable scale-invariant loss does not decrease the Euclidean weight norm

Let $U \subseteq \mathbb{R}^d$, $d \ge 1$, be a nonempty open set such that $c w \in U$ for all $w \in U$ and all real $c > 0$. Let $L : U \to \mathbb{R}$ be a differentiable function that is scale-invariant: $L(c w) = L(w)$ for all $w \in U$ and $c > 0$. Let $T \ge 0$ be an integer, let $\eta_0, \dots, \eta_{T-1}$ be real step sizes, and let $w_0, \dots, w_T \in U$ satisfy

$$w_{t+1} = w_t - \eta_t \nabla L(w_t) \qquad (0 \le t < T).$$

Then, with the Euclidean norm,

$$\|w_T\|^2 = \|w_0\|^2 + \sum_{t=0}^{T-1} \eta_t^2 \, \|\nabla L(w_t)\|^2 .$$

So $\|w_0\| \le \|w_1\| \le \cdots \le \|w_T\|$.

## Remarks

An example is a differentiable loss, on the set of the weight vectors for which the pre-activations have positive variance over the batch, that depends on the weight vector only through the batch-normalised pre-activations without a constant added to the variance, if this set is nonempty; see the [scale invariance under batch normalisation](batch-normalisation-scale-invariance.md).

## Expansion

For $w \in U$ the function $c \mapsto L(c w)$ is constant on $c > 0$. Its derivative at $c = 1$ is $\langle \nabla L(w), w \rangle$, so the gradient is orthogonal to $w$, and Pythagoras' theorem gives the change of the squared norm in one step. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Arora, Li and Lyu for the growth of the norm of scale-invariant weights under gradient descent, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Arora, Z. Li and K. Lyu, "Theoretical analysis of auto rate-tuning by batch normalization", *International Conference on Learning Representations* (ICLR 2019), 2019 (not read; unverified).
