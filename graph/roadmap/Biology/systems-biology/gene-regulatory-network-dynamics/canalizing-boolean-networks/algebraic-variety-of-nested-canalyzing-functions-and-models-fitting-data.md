# Algebraic variety of nested canalyzing functions and nested canalyzing models fitting data

**Setting.** Boolean functions $h : \mathbb{F}_2^n \to \mathbb{F}_2$ are identified with square-free polynomials $h = \sum_{S \subseteq [n]} c_S\prod_{i\in S}x_i$ in $R = \mathbb{F}_2[x_1,\dots,x_n]/\langle x_i^2 - x_i\rangle$, i.e. with coefficient vectors $(c_S) \in \mathbb{F}_2^{2^n}$.

**Variety of nested canalyzing functions.** Let $n \ge 1$. For a permutation $\sigma$ of $[n]$, the functions that are nested canalyzing with respect to $\sigma$ form, by [Coefficient characterisation of nested canalyzing functions](coefficient-characterisation-of-nested-canalyzing-functions.md), the variety $V_\sigma^{\mathrm{ncf}} \subset \mathbb{F}_2^{2^n}$ cut out by the equations on that page. All nested canalyzing functions (NCFs) form $V^{\mathrm{ncf}} = \bigcup_\sigma V_\sigma^{\mathrm{ncf}}$. Let $\mathbb{I}(V^{\mathrm{ncf}}) \subset \bar{\mathbb{F}}_2[c_S : S \subseteq [n]]$ be the ideal of all polynomials that vanish at every point of $V^{\mathrm{ncf}}$.

**Theorem (models fitting data).** Let $D = \{(\mathbf{s}_j, t_j)\}_{j=1}^r$ be input–output data for one network node, in which equal inputs have equal outputs, $f$ any interpolating polynomial and $I = \langle\prod_{j}(1 - \prod_e(1 - (x_e - s_{j,e})))\rangle$ the ideal of functions vanishing on the inputs, so the set of all models fitting $D$ is $f + I$. Writing each model as $f + g\cdot p$, with $p = \prod_{j}\big(1 - \prod_e(1 - (x_e - s_{j,e}))\big)$ the generator of $I$ and $g = \sum_H b_H\prod_{i\in H}x_i$, and collecting coefficients $c_S = W_S(b_H, \mathbf{s}_j, t_j)$, the kernel of the ring map $\Phi : \bar{\mathbb{F}}_2[c_S] \to \bar{\mathbb{F}}_2[b_H]$, $c_S \mapsto W_S$, is the ideal of all polynomials fitting $D$, that is, of the polynomials in $\bar{\mathbb{F}}_2[c_S]$ that vanish at the coefficient vectors of all $f + g \cdot p$ with $b_H \in \bar{\mathbb{F}}_2$. The ideal of all nested canalyzing functions fitting $D$, that is, of the polynomials that vanish at their coefficient vectors, is

$$\mathbb{I}(V^{\mathrm{ncf}}) + \ker\Phi.$$

Its $\mathbb{F}_2$-rational points (computable by Gröbner bases) are exactly the NCF models consistent with the data.

## Depends on

- [Coefficient characterisation of nested canalyzing functions](coefficient-characterisation-of-nested-canalyzing-functions.md)

## Proof sketch

(outline; not compared with the source's proof)

Intersecting the elimination-theoretic description of all data-consistent polynomials with the NCF variety restricts the huge model space $f + I$ to biologically motivated regulatory rules, since nested canalyzing rules are stable and common in gene regulatory networks.

## Sources

- Franziska Hinkelmann and Abdul Salam Jarrah, "Inferring Biologically Relevant Models: Nested Canalyzing Functions", *ISRN Biomathematics* 2012 (2012), 1–7, <https://doi.org/10.5402/2012/613174>. Preprint version: arXiv:1011.6064 (2010), Section 2 (definition, coefficient theorem and variety $V_\sigma^{\mathrm{ncf}}$) and Section 3 (ideal of nested canalyzing models fitting data), <https://doi.org/10.48550/arXiv.1011.6064>.
