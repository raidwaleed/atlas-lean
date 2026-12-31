# Descent of trackers from a discrete generic object

Let $\mathcal C$ be a locally small category with finite limits and
terminal object $1$. Suppose the global-sections functor
$\Gamma=\mathcal C(1,-)$ is faithful and has a right adjoint $\nabla$
with unit $\eta$. An arrow is closed if its naturality square for
$\eta$ is a pullback. Let $G$ be a discrete generic object: every object
has a closed arrow to $G$, and maps into $G$ descend uniquely along
closed arrows surjective on global sections.

Put $A=\Gamma G$. For $\alpha:I\to A$ let

$$
G_\alpha=\nabla I\times_{\nabla A}G
$$

be the pullback of $\eta_G$ along $\nabla\alpha$. Its global sections
identify canonically with $I$, and the projection to $G$ induces
$\alpha$. For $D\subseteq A$ write $G|_D$ for the pullback indexed by
the inclusion $D\hookrightarrow A$.

Let $F_A$ consist of the partial functions $p:A\rightharpoonup A$ with
domain $D\subseteq A$ whose function $D\to A$ is induced on points by
some arrow $G|_D\to G$. Then $(A,F_A)$ is a discrete combinatory object.
For any $\alpha,\beta:I\to A$ the following are equivalent:

- There is an arrow $G_\alpha\to G_\beta$ inducing the identity on $I$.
- A single $p\in F_A$ is defined at every $\alpha(i)$ and satisfies
  $p(\alpha(i))=\beta(i)$ for every $i\in I$.

When these conditions hold, the tracker may be taken with domain
exactly $\alpha(I)$, including the empty image. Every object $C$ is
isomorphic over $\Gamma C$ to some $G_\alpha$ with $I=\Gamma C$.
This describes the order in each fiber, not equality of labels.

## Depends on

- [Local categories](local-categories.md)
- [Discrete combinatory objects and their family preorders](discrete-combinatory-objects.md)
- [Functor](../../categories-and-functors/functor.md)
- [Categories with finite limits](../../limits-and-colimits/limits-of-diagrams/finite-limits.md)
- [Terminal object](../../limits-and-colimits/shapes-of-limits/terminal-object.md)
- [Adjunction between functors](../../adjunctions-and-kan-extensions/adjunction.md)
- [The pullback condition for a commutative square](../../limits-and-colimits/shapes-of-limits/pullbacks-pushouts-and-cartesian-squares/the-pullback-condition-for-a-commutative-square/statement.md)

## Proof depends on

- [The units of a local category are dense](units-of-a-local-category-are-dense.md)

## Expansion

Identify the points of the pullbacks using the counit. Separate
composition on the domain of a partial composite from descent along
the surjection onto the image of a label.

## Sources

The partial tracker construction and its fiber comparison are derived
here. The references give context for the family and genericity conventions.

- J. Frey, *Characterizing partitioned assemblies and realizability toposes*, J. Pure Appl. Algebra 223(5) (2019) 2000–2014, [doi:10.1016/j.jpaa.2018.08.012](https://doi.org/10.1016/j.jpaa.2018.08.012) (not read; unverified).

- J. Frey, *Characterizing partitioned assemblies and realizability toposes*, [arXiv:1404.6997v2](https://arxiv.org/abs/1404.6997v2) (2018), Definition 2.3 and Proposition 2.4, pp. 3–4 (not read; unverified), and Remark 3.4, item 2, p. 9 (not read; unverified).
