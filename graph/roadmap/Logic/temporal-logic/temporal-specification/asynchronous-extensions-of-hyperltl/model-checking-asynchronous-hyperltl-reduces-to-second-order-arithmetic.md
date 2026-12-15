# Model checking asynchronous HyperLTL reduces to truth in second-order arithmetic

Number the atomic propositions by the natural numbers. A finite transition system is given here by an explicit finite graph with a finite list of proposition numbers at each vertex, a sentence names propositions by the same numbers, and the size of an input counts the binary length of every number in it. There is a polynomial-time translation mapping each pair $(\mathcal T, \varphi)$ of a finite transition system $\mathcal T$ and a sentence $\varphi$ of [asynchronous HyperLTL](asynchronous-hyperltl.md) to a sentence $\varphi'$ of second-order arithmetic such that $\mathcal T \models \varphi$ if and only if $(\mathbb N, +, \cdot, <, \in) \models \varphi'$.

## Depends on

- [Asynchronous HyperLTL](asynchronous-hyperltl.md)

## Proof depends on

None.

## Expansion

- Define truth in second-order arithmetic: whether a sentence with first-order quantifiers over natural numbers and second-order quantifiers over sets of natural numbers holds in $(\mathbb N, +, \cdot, <, \in)$ (Regaud and Zimmermann, Section 2.2).
- Prove that Cantor's pairing function $\mathrm{pair}(i, j) = \frac12 (i + j)(i + j + 1) + j$ is a bijection $\mathbb N \times \mathbb N \to \mathbb N$ definable in first-order arithmetic (stated without proof in Regaud and Zimmermann, proof of Theorem 4).
- Prove that every number $n$ is defined in first-order arithmetic by a formula whose length is polynomial in the binary length of $n$, by repeated doubling (not covered in Regaud and Zimmermann, Section 2.2).
- Prove that from every finite transition system $\mathcal T$, given as above, one can compute in polynomial time a formula $\alpha_{\mathrm{trc}}(X)$ of second-order arithmetic that holds exactly when $X = \{\mathrm{pair}(i, h(p)) : p \in \sigma(i)\}$ for a trace $\sigma$ of $\mathcal T$, where $h(p)$ is the number of the proposition $p$ (used without proof in Regaud and Zimmermann, proof of Theorem 4, citing Frenkel, Regaud and Zimmermann).
- Define, for a fixed effective bijection $g$ from the trace variables to $\mathbb N$, the code of a trace assignment $\Pi$ into traces of $\mathcal T$ as $\{\mathrm{pair}(g(x), 0) : x \in \mathrm{Dom}(\Pi)\} \cup \{\mathrm{pair}(g(x), n + 1) : x \in \mathrm{Dom}(\Pi), n \in S_{\Pi(x)}\}$, where $S_\sigma$ encodes the trace $\sigma$ as above. The first part records the domain, and the empty trace assignment has the code $\emptyset$ (Regaud and Zimmermann, proof of Theorem 4, with the sets $\{\mathrm{pair}(g(x), n) : x \in \mathrm{Dom}(\Pi), n \in S_{\Pi(x)}\}$, which do not show a variable whose trace has only empty letters).
- Prove that from $\mathcal T$ one can compute in polynomial time a formula $\alpha_{\mathrm{ta}}(X)$ that holds exactly when $X$ is the code of some trace assignment into traces of $\mathcal T$ (stated without proof in Regaud and Zimmermann, proof of Theorem 4).
- Prove that from every finite set $W$ of trace variables one can compute in polynomial time a formula $\alpha_{\mathrm{pa}}(X)$ that holds exactly when $X = \{\mathrm{pair}(g(x), \Pi_{po}(x)) : x \in W\}$ for some pointer assignment $\Pi_{po}$ with domain $W$, that is, when each variable in $W$ has exactly one encoded position and $X$ has no other elements, and a formula $\alpha_{\mathrm{init}}(X)$ that holds exactly when, in addition, all these positions are $0$ (stated without proof in Regaud and Zimmermann, proof of Theorem 4).
- Prove that from every quantifier-free formula $\psi$ one can compute in polynomial time a formula $\alpha_{\mathrm{trj}}(X)$ that holds exactly when $X = \{\mathrm{pair}(i, g(x)) : x \in t(i)\}$ for some trajectory $t$ for $\psi$, that is, when for every $i$ the numbers $j$ with $\mathrm{pair}(i, j) \in X$ form a nonempty set of numbers $g(x)$ of variables $x$ of $\psi$ (stated without proof in Regaud and Zimmermann, proof of Theorem 4). A single trajectory need not be definable: two variables already give uncountably many trajectories, and there are only countably many formulas without parameters.
- Prove that on these encodings, looking up whether a proposition holds on the trace of a variable at its current position is definable in second-order arithmetic (stated without proof in Regaud and Zimmermann, proof of Theorem 4).
- Prove that on these encodings, updating a trace assignment at one variable is definable in second-order arithmetic (stated without proof in Regaud and Zimmermann, proof of Theorem 4).
- Prove that on these encodings, applying the forward operator $k$ times to a pointer assignment along a trajectory from position $i$ is definable in second-order arithmetic (stated without proof in Regaud and Zimmermann, proof of Theorem 4).

## Sources

- G. Regaud and M. Zimmermann, "The Complexity of Asynchronous HyperLTL", *Electronic Proceedings in Theoretical Computer Science* 454, 2026, pp. 183–199, doi:10.4204/EPTCS.454.13; read as arXiv:2606.06091v2, <https://arxiv.org/abs/2606.06091v2>: Section 2.2 and the upper-bound part of the proof of Theorem 4.
