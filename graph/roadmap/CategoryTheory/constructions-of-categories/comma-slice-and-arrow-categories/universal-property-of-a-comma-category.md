# The two-dimensional universal property of a comma category

Let $L \colon A \to T$ and $R \colon B \to T$ be functors, and let $L \downarrow R$ be their [comma category](comma-categories-of-two-functors/statement.md): its objects are the triples $(a, b, h)$ with $a$ in $A$, $b$ in $B$ and $h \colon L(a) \to R(b)$ in $T$, and its arrows from $(a, b, h)$ to $(a', b', h')$ are the pairs $(u, v)$ of arrows $u \colon a \to a'$ and $v \colon b \to b'$ with $R(v) \circ h = h' \circ L(u)$. Let $P \colon L \downarrow R \to A$ and $Q \colon L \downarrow R \to B$ be the projections, with $P(u, v) = u$ and $Q(u, v) = v$, and let $\theta \colon L P \Rightarrow R Q$ be the [natural transformation](../../categories-and-functors/natural-transformation.md) whose component at $(a, b, h)$ is $h$.

Let $X$ be a category.

1. For all functors $F \colon X \to A$ and $G \colon X \to B$ and every natural transformation $\lambda \colon L F \Rightarrow R G$ there is exactly one functor $H \colon X \to L \downarrow R$ with $P H = F$, $Q H = G$ and $\theta_{H(x)} = \lambda_x$ for every object $x$ of $X$.
2. Let $H, H' \colon X \to L \downarrow R$ be functors, and let $\alpha \colon P H \Rightarrow P H'$ and $\beta \colon Q H \Rightarrow Q H'$ be natural transformations with

    $$R(\beta_x) \circ \theta_{H(x)} = \theta_{H'(x)} \circ L(\alpha_x) \qquad \text{for every object } x \text{ of } X.$$

    Then there is exactly one natural transformation $\gamma \colon H \Rightarrow H'$ with $P(\gamma_x) = \alpha_x$ and $Q(\gamma_x) = \beta_x$ for every object $x$ of $X$.

## Expansion

The conditions on $H$ force $H(x) = (F(x), G(x), \lambda_x)$ on objects and $H(f) = (F(f), G(f))$ on arrows. The naturality of $\lambda$ says that $(F(f), G(f))$ is an arrow of $L \downarrow R$, and $H$ respects identities and composites because $F$ and $G$ do. In the same way $\gamma_x$ must be the pair $(\alpha_x, \beta_x)$, the displayed equation says that this pair is an arrow of $L \downarrow R$, and it is natural in $x$ because $\alpha$ and $\beta$ are. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Kelly's article for the universal property of a comma object in the 2-category of categories, compare the statement with it and give the place.

## Depends on

- [Comma categories of two functors: definition](comma-categories-of-two-functors/statement.md)
- [Functor](../../categories-and-functors/functor.md)
- [Natural transformation](../../categories-and-functors/natural-transformation.md)

## Proof depends on

None.

## Sources

- G. M. Kelly, *Elementary observations on 2-categorical limits*, Bulletin of the Australian Mathematical Society 39 (1989), 301–317 (not read; unverified).
- S. Mac Lane, *Categories for the Working Mathematician*, 2nd ed., Graduate Texts in Mathematics 5, Springer, 1998 (not read; unverified).
