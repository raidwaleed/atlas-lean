# Halfspaces are SQ learnable and hence learnable under random classification noise

Linear threshold functions in $\mathbb{R}^n$ are learnable in polynomial time from statistical queries, hence PAC learnable under random classification noise, via outlier removal and a modified perceptron.

Let $C_n = \{x \mapsto \operatorname{sign}(\langle w, x \rangle - \theta) : w \in \mathbb{R}^n, \theta \in \mathbb{R}\}$ be the class of halfspaces over i.i.d. examples $x \in \mathbb{Q}^n$ given with $b$-bit coordinates, whose labels are flipped, independently of $x$ and across examples, with probability $\eta \le \eta_b < 1/2$, where $\eta_b$ is known.

**Theorem (Blum-Frieze-Kannan-Vempala).** There is an algorithm that, for every distribution on such points, every target halfspace, every noise rate $\eta \le \eta_b$ and all $\varepsilon, \delta \in (0,1)$, outputs with probability at least $1 - \delta$ a hypothesis (a decision list of halfspaces) with error at most $\varepsilon$ with respect to the clean target, in time polynomial in $n$, $b$, $1/\varepsilon$, $\log(1/\delta)$ and $1/(1 - 2\eta_b)$. The algorithm uses only statistical queries, so halfspaces are SQ learnable.

## Expansion

The key tool is outlier removal: any distribution can be restricted to a subset of most of its mass and linearly transformed so that no direction has a few points with disproportionately large projection, which makes the perceptron's progress measurable by statistical queries. On such well-conditioned regions a modified perceptron finds a halfspace with a polynomially small advantage, and iterating on the remaining mass yields a decision list. Noise tolerance follows from the general SQ-to-noise simulation. A good expansion adds pages for the outlier-removal lemma and the SQ perceptron update.

## Depends on

- [VC dimension of halfspaces](../../sample-complexity-dimensions-compression-and-occam-bounds/sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vc-dimension-of-halfspaces.md)
- [Statistical query model with tolerance and the SQ dimension](../statistical-query-dimension.md)

## Proof depends on

- [Statistical-query learning implies noise-tolerant PAC learning](../../statistical-query-learning-implies-noise-tolerant-pac-learni.md)
- [Statistical query model with tolerance and the SQ dimension](../statistical-query-dimension.md)

## Sources

- Avrim Blum, Alan Frieze, Ravi Kannan, Santosh Vempala, *A polynomial-time algorithm for learning noisy linear threshold functions*, Algorithmica 22(1-2) (1998), main theorem on polynomial-time learning of noisy linear threshold functions (Sections 3-5). <https://doi.org/10.1007/pl00013833>
