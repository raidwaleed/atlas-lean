# The lattice of computably enumerable sets is interpretable in the effectively open sets of the line

Let $L_1=(\mathcal U_1;\subseteq)$ be the [lattice of effectively open subsets](effectively-open-euclidean-lattice.md) of $\mathbb R$ in the language with equality and inclusion. Let $\mathcal E=(\{W_e:e\in\mathbb N\};\subseteq)$ be the inclusion order of the computably enumerable subsets of $\mathbb N=\{0,1,2,\ldots\}$, where $(W_e)_{e\in\mathbb N}$ is the [standard enumeration](../../../../TheoryOfComputation/degrees-and-hierarchies/productive-creative-simple-and-immune-sets/enum-re.md).

There are an integer $k\ge0$ and first-order formulas $\theta(\bar p)$, $\delta(u,\bar p)$, $\eta(u,v,\bar p)$ and $\lambda(u,v,\bar p)$ of this language, where $\bar p=(p_1,\ldots,p_k)$, such that $L_1\models\exists\bar p\,\theta(\bar p)$ and, for every tuple $\bar P\in\mathcal U_1^{k}$ with $L_1\models\theta(\bar P)$:

1. $\eta(\cdot,\cdot,\bar P)$ is an equivalence relation on the set $D_{\bar P}=\{U\in\mathcal U_1:L_1\models\delta(U,\bar P)\}$, and $\lambda(\cdot,\cdot,\bar P)$ respects it on $D_{\bar P}$;
2. the quotient $D_{\bar P}/\eta(\cdot,\cdot,\bar P)$ with the relation induced by $\lambda(\cdot,\cdot,\bar P)$ is isomorphic to $\mathcal E$.

The set of admissible parameter tuples is thus nonempty and definable, and every admissible tuple gives a copy of $\mathcal E$.

## Depends on

- [The lattice of effectively open Euclidean sets](effectively-open-euclidean-lattice.md)
- [Standard enumeration of the recursively enumerable sets](../../../../TheoryOfComputation/degrees-and-hierarchies/productive-creative-simple-and-immune-sets/enum-re.md)

## Proof depends on

- [Connected components of effectively open Euclidean sets are effectively open](components-of-effectively-open-euclidean-sets-are-effectively-open.md)
- [Uniform first-order definability of connectedness in effectively open Euclidean lattices](uniform-definability-of-connected-components.md)

## Expansion

A source check compares the parameters and the formulas with the cited proof. For $P=\mathbb R\setminus\mathbb N$, the elements of $\mathcal U_1$ containing $P$ are exactly the sets $P\cup A$ with $A\subseteq\mathbb N$ computably enumerable, ordered as $\mathcal E$; a good expansion gives a page for this and a page for a formula $\theta$ that selects parameters of this kind.

## Sources

- Oleg Kudinov and Victor Selivanov, "First Order Theories of Some Lattices of Open Sets", Logical Methods in Computer Science 13(3), paper 16 (2017), doi:10.23638/LMCS-13(3:16)2017, <https://arxiv.org/abs/1705.04564v3>: Section 4.2, proof of the lower bound in Theorem 9, the case $n=1$ (not read; unverified). The statement above is written here as the form this proof is cited for; the source's exact form is to be checked.
