# Shifted mapping towers for an invertible coefficient action

Let $R$ be a commutative algebra over the sphere spectrum and $M,N$
modules of cell $R$-module homotopy type. Work in the derived category
$\mathcal D_R$. Let $X\subseteq\pi_*R$ consist of homogeneous classes.
Assume that for each $x\in X$ of degree $d\in\mathbb Z$, the action
$\Sigma^d N\xrightarrow{x}N$ is an equivalence.

Choose a countable sequence $y_1,y_2,\ldots$ of finite products from $X$,
ordered and cofinal under divisibility by such products. Repetitions and
the empty product $1$ are allowed. Let $n_i$ be the sum of the degrees
of the factors of $y_i$, with empty sum zero. Put $q_0=0$ and
$q_i=q_{i-1}+n_i$ for $i\ge 1$. Write $M_i=\Sigma^{-q_i}M$ and
$s_i:M_{i-1}\to M_i$ for the step of the localization telescope induced
by $y_i$.

For every $u\in\mathbb Z$, all the transition maps in the inverse tower

$$
\mathcal D_R(\Sigma^u M_i,N)\longrightarrow
\mathcal D_R(\Sigma^u M_{i-1},N),\qquad
f\longmapsto f\circ\Sigma^u s_i
\quad(i\ge 1)
$$

are isomorphisms of abelian groups. Evaluation at the initial stage is
an isomorphism

$$
\varprojlim_i\mathcal D_R(\Sigma^u M_i,N)
\xrightarrow{\ \cong\ }\mathcal D_R(\Sigma^u M,N),\qquad
(f_i)_i\longmapsto f_0.
$$

## Depends on

- [The telescope of suspended coefficient actions](module-telescope.md)
- [Derived mapping objects and stable invariants](../derived-mappings.md)

## Proof depends on

- [Relative smash product of module spectra](../../../algebraic-topology/chromatic-homotopy-theory/relative-smash-of-module-spectra.md)

## Sources

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May,
  [*Rings, Modules, and Algebras in Stable Homotopy Theory*](https://math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=107),
  Mathematical Surveys and Monographs **47**, American Mathematical Society, 1997,
  V, Lemma 1.13 and proof, p. 94; conventions, pp. 91–92 (not read; unverified).
  This credit is for the localization conventions only. The mapping tower
  lemma is derived here.
