# Riesz duality and causal orthogonality of linear concept representations

Under the linear representation hypothesis with a nondegenerate causal inner product, unembedding and embedding concept directions are uniquely identified up to positive scaling via the Riesz isomorphism, and causally separable concepts are mutually orthogonal.

Let $\mathcal{V}$ be a finite vocabulary with softmax next-token model $\Pr(Y = y \mid x) \propto \exp(\langle \lambda(x), \gamma(y) \rangle)$ in $\mathbb{R}^d$ ($d \ge 1$), and suppose $W_1, \dots, W_d$ is a maximal set of $d$ causally separable binary concepts with linearly independent unembedding representations $\bar{\gamma}_{W_1}, \dots, \bar{\gamma}_{W_d} \in \mathbb{R}^d$ and embedding representations $\bar{\lambda}_{W_1}, \dots, \bar{\lambda}_{W_d} \in \mathbb{R}^d$.

Then (Park, Choe, and Veitch, ICML 2024, Lemma 2.4 and Theorems 2.2, 2.5, and 3.2):

1. **Biorthogonality and interventional steering (Lemma 2.4, Theorem 2.5).** For a counterfactual token pair $(Y(0), Y(1))$ of a concept $W$, the log-odds of $Y(1)$ against $Y(0)$ at a context $x$ are $\langle \lambda(x), \gamma(Y(1)) - \gamma(Y(0)) \rangle$, a positive multiple of $\langle \lambda(x), \bar{\gamma}_W \rangle$. Suppose that for every $i$ some pair of contexts $x_0, x_1$ witnesses $\bar{\lambda}_{W_i}$: $\lambda(x_1) - \lambda(x_0)$ is a positive multiple of $\bar{\lambda}_{W_i}$, the log-odds within the token pairs of $W_i$ are larger at $x_1$ than at $x_0$, and those within the token pairs of every $W_j$ with $j \ne i$ are the same at $x_0$ and $x_1$. Then, for every $i, j \in \{1, \dots, d\}$, $\langle \bar{\lambda}_{W_i}, \bar{\gamma}_{W_j} \rangle = 0$ whenever $i \ne j$ and $\langle \bar{\lambda}_{W_i}, \bar{\gamma}_{W_i} \rangle > 0$; consequently, adding $\alpha \bar{\lambda}_{W_i}$ to $\lambda(x)$ shifts the log-odds within each token pair of $W_i$ by a positive multiple of $\alpha$ and leaves the log-odds within each token pair of every causally separable concept $W_j$ ($j \ne i$) unchanged.

2. **Riesz unification (Theorem 3.2).** Suppose that for every concept $W$ there are concepts $Z_1, \dots, Z_{d-1}$, each causally separable with $W$, such that $\bar{\gamma}_W, \bar{\gamma}_{Z_1}, \dots, \bar{\gamma}_{Z_{d-1}}$ is a basis of $\mathbb{R}^d$, and that, as in 1, $\langle \bar{\lambda}_W, \bar{\gamma}_W \rangle > 0$ and $\langle \bar{\lambda}_W, \bar{\gamma}_{Z_k} \rangle = 0$ for every $k$. Then, for every causal inner product $\langle \cdot, \cdot \rangle_C$ and every concept $W$, the image of the unembedding representation $\bar{\gamma}_W$ under the Riesz isomorphism $\bar{\gamma} \mapsto \langle \bar{\gamma}, \cdot \rangle_C$ is the embedding representation of $W$ up to a positive factor: $\langle \bar{\gamma}_W, \cdot \rangle_C = c\, \bar{\lambda}_W^\top$ with $c = \langle \bar{\gamma}_W, \bar{\gamma}_W \rangle_C / \langle \bar{\lambda}_W, \bar{\gamma}_W \rangle > 0$, because both functionals vanish on every $\bar{\gamma}_{Z_k}$ and are positive on $\bar{\gamma}_W$. Both representations are determined only up to positive scaling; $\langle \bar{\gamma}_W, \cdot \rangle_C = \bar{\lambda}_W^\top$ holds exactly when they are scaled so that $\langle \bar{\lambda}_W, \bar{\gamma}_W \rangle = \langle \bar{\gamma}_W, \bar{\gamma}_W \rangle_C$ (for the canonical representation, $\langle \bar{\gamma}_W, \bar{\gamma}_W \rangle_C = 1$, so both are $1$).

## Depends on

- [Linear concept representations and the causal inner product](counterfactual-concept-representation-and-causal-inner-product.md)

## Proof depends on

- [Linear concept representations and the causal inner product](counterfactual-concept-representation-and-causal-inner-product.md)

## Sources

- K. Park, Y. J. Choe, and V. Veitch, *The linear representation hypothesis and the geometry of large language models*, Proceedings of the 41st International Conference on Machine Learning (ICML 2024), PMLR 235, 39643–39666, Lemma 2.4 and Theorems 2.2, 2.5, and 3.2. <https://proceedings.mlr.press/v235/park24c.html> The hypothesis on witnessing contexts in 1 and the positive factor in 2 are added here, to fit the definitions on the linked page.
