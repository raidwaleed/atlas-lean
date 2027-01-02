# True arithmetic reduces to the theory of the lattice of computably enumerable sets

Let $\mathcal E=(\{W_e:e\in\mathbb N\};\subseteq)$ be the inclusion order of the computably enumerable subsets of $\mathbb N=\{0,1,2,\ldots\}$, where $(W_e)_{e\in\mathbb N}$ is the [standard enumeration](../../../../TheoryOfComputation/degrees-and-hierarchies/productive-creative-simple-and-immune-sets/enum-re.md), in the first-order language with equality and inclusion. Let $\mathcal N=(\mathbb N;P_+,P_\times)$, where $P_+(a,b,c)$ and $P_\times(a,b,c)$ mean $a+b=c$ and $ab=c$, respectively. For any structure $M$ here, write $\mathrm{FO}(M)$ for the set of natural-number codes of the first-order sentences true in $M$, using a fixed effective coding with a decidable set of sentence codes.

Then

$$
\mathrm{FO}(\mathcal N)\le_m\mathrm{FO}(\mathcal E),
$$

where $A\le_m B$ means that there exists a total computable function $g:\mathbb N\to\mathbb N$ with $k\in A$ if and only if $g(k)\in B$ for every $k\in\mathbb N$.

## Depends on

- [Standard enumeration of the recursively enumerable sets](../../../../TheoryOfComputation/degrees-and-hierarchies/productive-creative-simple-and-immune-sets/enum-re.md)
- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)

## Proof depends on

None.

## Expansion

A source check finds the original proof behind the cited statement and records its prerequisites.

## Sources

- Oleg Kudinov and Victor Selivanov, "First Order Theories of Some Lattices of Open Sets", Logical Methods in Computer Science 13(3), paper 16 (2017), doi:10.23638/LMCS-13(3:16)2017, <https://arxiv.org/abs/1705.04564v3>: Section 1, the stated many-one degree of the theory of the lattice of computably enumerable sets (not read; unverified).
