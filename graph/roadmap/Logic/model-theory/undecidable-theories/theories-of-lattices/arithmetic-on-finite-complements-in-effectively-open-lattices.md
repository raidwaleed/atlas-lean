# Arithmetic on finite complements in effectively open Euclidean lattices of dimension at least two

Let $n\ge2$ be an integer and let $L_n=(\mathcal U_n;\subseteq)$ be the [lattice of effectively open subsets](effectively-open-euclidean-lattice.md) of $\mathbb R^n$ in the language with equality and inclusion. For $U\in\mathcal U_n$ write $U^{c}=\mathbb R^n\setminus U$, and write $|F|$ for the number of elements of a finite set $F$.

There are first-order formulas $\delta(u)$, $\varepsilon(u,v)$, $\alpha(u,v,w)$ and $\mu(u,v,w)$ of this language, without parameters, such that:

1. every $U\in\mathcal U_n$ with $L_n\models\delta(U)$ has a finite complement $U^{c}$, and for every $k\in\mathbb N=\{0,1,2,\ldots\}$ some such $U$ has $|U^{c}|=k$;
2. for all $U,V,W\in\mathcal U_n$ satisfying $\delta$,

$$
\begin{aligned}
L_n\models\varepsilon(U,V)&\iff|U^{c}|=|V^{c}|,\\
L_n\models\alpha(U,V,W)&\iff|U^{c}|+|V^{c}|=|W^{c}|,\\
L_n\models\mu(U,V,W)&\iff|U^{c}|\cdot|V^{c}|=|W^{c}|.
\end{aligned}
$$

Thus the map $U\mapsto|U^{c}|$ induces an isomorphism from the set of elements satisfying $\delta$, taken modulo $\varepsilon$, with the relations defined by $\alpha$ and $\mu$, onto $(\mathbb N;P_+,P_\times)$, where $P_+(a,b,c)$ and $P_\times(a,b,c)$ mean $a+b=c$ and $ab=c$. The formulas may depend on $n$.

## Depends on

- [The lattice of effectively open Euclidean sets](effectively-open-euclidean-lattice.md)

## Proof depends on

- [Connected components of effectively open Euclidean sets are effectively open](components-of-effectively-open-euclidean-sets-are-effectively-open.md)
- [Uniform first-order definability of connectedness in effectively open Euclidean lattices](uniform-definability-of-connected-components.md)

## Expansion

A source check compares the domain and the formulas with the cited proof. A good expansion then gives separate pages for defining the elements with finite complement, for comparing the cardinalities of their complements, and for addition and multiplication of these cardinalities.

## Sources

- Oleg Kudinov and Victor Selivanov, "First Order Theories of Some Lattices of Open Sets", Logical Methods in Computer Science 13(3), paper 16 (2017), doi:10.23638/LMCS-13(3:16)2017, <https://arxiv.org/abs/1705.04564v3>: Section 4.2, proof of the lower bound in Theorem 9, the case $n\ge2$ (not read; unverified). The statement above is written here as the form this proof is cited for; the source's exact form is to be checked.
