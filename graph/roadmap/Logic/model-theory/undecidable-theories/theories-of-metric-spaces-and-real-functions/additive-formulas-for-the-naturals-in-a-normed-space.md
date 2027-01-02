# Additive formulas for extreme points, standard basis pairs and natural numbers in normed spaces

In the [normed-space language $\mathcal L_N$](two-sorted-metric-and-normed-space-theories.md), with $u,v,w,p,q$ variables of the vector sort and $\varepsilon,x$ variables of the scalar sort, the following formulas are defined. Chains of equalities abbreviate conjunctions, and $\tfrac12(u+w)$ is the product of the rational constant $\tfrac12$ and the vector $u+w$, so every formula below is additive.

- $\mathrm{EP}(v)$ is $\forall u\,\forall w\,\bigl(\lVert u\rVert=\lVert v\rVert=\lVert w\rVert\wedge v=\tfrac12(u+w)\to u=v=w\bigr)$.
- $\mathrm O(v,w)$ is $\lVert v-w\rVert=\lVert v+w\rVert$.
- $\mathrm{ACC}(v)$ is $\mathrm{EP}(v)\wedge\forall\varepsilon\,\bigl(\varepsilon>0\to\exists u\,(\lVert u\rVert=\lVert v\rVert\wedge\mathrm{EP}(u)\wedge u\ne v\wedge\lVert u-v\rVert<\varepsilon)\bigr)$.
- $\mathrm B(p,q)$ is $\lVert p\rVert=\lVert q\rVert=1\wedge\mathrm{ACC}(p)\wedge\mathrm{EP}(q)\wedge\mathrm O(q,p)$.
- $\mathrm{XAX}(v,p,q)$ is $v=0\vee\bigl(\mathrm{ACC}(v)\wedge\lVert v+p\rVert=\lVert v\rVert+\lVert p\rVert\bigr)$.
- $\mathrm Z(v,p,q)$ is $\mathrm{XAX}(v,p,q)\wedge\mathrm{EP}(v+q)$.
- $\mathrm{Nat}(x)$ is $\exists v\,\exists p\,\exists q\,\bigl(x=\lVert v\rVert\wedge\mathrm B(p,q)\wedge\mathrm Z(v,p,q)\bigr)$; its only free variable is the scalar variable $x$.

## Depends on

- [Two-sorted first-order theories of metric, normed and Banach spaces](two-sorted-metric-and-normed-space-theories.md)

## Sources

- R. M. Solovay, R. D. Arthan and J. Harrison, *Some new results on decidability for elementary algebra and geometry*, Annals of Pure and Applied Logic 163(12) (2012) 1765–1802, doi:10.1016/j.apal.2012.04.003 (not read; unverified); read in arXiv:0904.3482v3: §5.1, pp. 36 and 38 (the formulas $\mathrm{EP}$, $\mathrm O$, $\mathrm{ACC}$ and $\mathrm B$, p. 36, and $\mathrm{XAX}$, $\mathrm Z$ and $\mathrm{Nat}$, p. 38). The source defines a further formula on p. 38 that $\mathrm{Nat}$ does not use; it is left out here. <https://arxiv.org/abs/0904.3482v3>
