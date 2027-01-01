# Moving-head local maps on the optional-head space

Let $d,n,k$ be natural numbers, where $0$ is allowed. Put $\Gamma=\mathbb Z^d$, $\Sigma=\{0,\ldots,n-1\}$ and
$Q=\{1,\ldots,k\}$. Let $X$ consist of pairs of tracks $c=(x,b)$ with $x:\Gamma\to\Sigma$
and $b:\Gamma\to Q\cup\{0\}$ such that at most one site $h\in\Gamma$ has $b(h)\ne 0$. A nonzero
entry $b(h)=q$ encodes the configuration $(x,q,h)$. If $b$ is identically zero the
configuration is *headless*. Give $X$ the [subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md) from the [product](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md) of the discrete
cell alphabets $\Sigma\times(Q\cup\{0\})$. Write $(\tau_g c)(i)=c(i+g)$ for [translation](../../../../TheoryOfComputation/equivalence-of-models/cellular-automata/group-foundations/group-configurations.md)
on both tracks.

A [moving-head rule](reversible-turing-machine-group.md) reads the state and the tape on
$h+R$ for a fixed finite window $R\subseteq\Gamma$. Its table returns a pattern to write on
$h+W$ for a fixed finite window $W\subseteq\Gamma$, a new state and a displacement $v\in\Gamma$.
All other tape cells stay unchanged. The new head is at $h+v$. Both windows use the old
head position, and either may be empty. The rule is not assumed to have an inverse.

A map $F:X\to X$ is the extension of such a rule by the identity on headless configurations
if and only if all of the following hold:

1. $F$ is [continuous](../../../../Topology/topological-spaces/continuous-map.md).
2. $F\circ\tau_g=\tau_g\circ F$ for every $g\in\Gamma$.
3. $F$ fixes each headless configuration.
4. $F$ sends every configuration with one head to a configuration with one head.

## Proof sketch

*From a rule to the four conditions.* Conditions 3 and 4 hold by construction, and condition 2 holds because $F$ is the identity on headless configurations, and otherwise both windows and the displacement are relative to the head. For condition 1, fix a configuration $c$ and a site $i$. It is enough to find a finite set of sites such that $F(c')(i)=F(c)(i)$ for every $c'\in X$ that agrees with $c$ on it.

- If $c$ has its head at $h$, take $i$, $h$ and $h+R$. Then $c'$ has its head at $h$ in the same state, the rule reads the same pattern, and the old symbol at $i$ is the same.
- If $c$ is headless, let $D$ be the set of the displacements in the table. It is finite, since $R$, $\Sigma$ and $Q$ are finite. Take $i$ and the sites $i-e$ with $e\in W\cup D$. If $c'$ is headless, then $F(c')(i)=c'(i)=c(i)=F(c)(i)$. If $c'$ has a head, at $h'$, then $i-h'\notin W\cup D$. So the rule neither writes at $i$ nor moves the head to $i$, and $F(c')(i)=c'(i)=c(i)=F(c)(i)$.

*From the four conditions to a rule.* The space $X$ is closed in a product of finite discrete spaces, so it is compact, by [Tychonoff's theorem](../../../../Topology/compactness/tychonoff-theorem.md) and because [a closed subset of a compact space is compact](../../../../Topology/compactness/closed-subset-compact.md). The map $c\mapsto F(c)(0)$ is continuous and has values in a finite discrete space. By compactness, each of its fibres is the trace on $X$ of a finite union of [cylinders](../../../../TheoryOfComputation/equivalence-of-models/cellular-automata/group-foundations/finite-patterns-and-cylinders.md). So there is a finite set $S\subseteq\Gamma$ such that $F(c)(0)$ depends only on $c$ on $S$. By condition 2, $F(c)(i)$ depends only on $c$ on $i+S$, for every $i\in\Gamma$.

Put $W=\{-j:j\in S\}$ and $R=\{0\}\cup(W+S)$. Let $c=(x,b)$ have its head at $0$, in the state $q$.

- If $i\notin W$, then $0\notin i+S$. So $c$ agrees on $i+S$ with the headless configuration with tape $x$, and $F(c)(i)=(x(i),0)$ by condition 3. Hence $F$ changes no tape symbol outside $W$, and the head of $F(c)$, which exists by condition 4, lies in $W$.
- If $i\in W$, then $i+S\subseteq R$, so $F(c)(i)$ depends only on $q$ and on $x$ on $R$.

So the symbols of $F(c)$ on $W$, its state and the position of its head are functions of $q$ and of the pattern of $x$ on $R$. Every pair of a pattern on $R$ and a state occurs: extend the pattern to $\Gamma$ by its symbol at $0$. This gives the table of a rule with the windows $R$ and $W$. It describes $F$ for a head at $0$, and by condition 2 for a head at any site.

## Sources

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/211ADC1F9478BC66C81233336975AC7F/S2050509425101187a.pdf): Definition 2.1, p. 6, and Lemma 2.3 and Proposition 2.4, pp. 7–9 (not read; unverified).

The finite-window characterization is derived here.
