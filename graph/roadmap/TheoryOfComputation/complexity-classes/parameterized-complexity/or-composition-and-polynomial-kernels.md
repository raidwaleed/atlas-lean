# OR-composition and the absence of polynomial kernels

Let $P$ be a [parameterized problem](param-problem.md), which gives a yes-or-no answer to each pair $(x, k)$ of a bitstring $x$ and a natural number $k$. Its *unparameterized version* is the language $\widetilde P$ of the strings that encode a pair $(x, 1^k)$ for which the answer of $P$ to $(x, k)$ is yes, where $1^k$ is the string of $k$ ones.

- An *OR-composition* for $P$ is an algorithm that maps each finite sequence $(x_1, k), \dots, (x_t, k)$, $t \ge 1$, of pairs with the same parameter $k$, in time polynomial in $|x_1| + \dots + |x_t| + t + k$, to a pair $(y, l)$ such that $l \le q(k)$ for a fixed polynomial $q$, and such that the answer of $P$ to $(y, l)$ is yes if and only if its answer to $(x_i, k)$ is yes for at least one $i$.
- A *polynomial kernelization* of $P$ is an algorithm that maps each pair $(x, k)$, in time polynomial in $|x| + k$, to a pair $(x', k')$ with the same answer and with $|x'| + k' \le s(k)$ for a fixed polynomial $s$.

Suppose that $\widetilde P$ is $\mathsf{NP}$-hard under polynomial-time many-one reductions, and that $P$ has an OR-composition. If $P$ has a polynomial kernelization, then $\mathsf{coNP} \subseteq \mathsf{NP}/\mathrm{poly}$.

## Expansion

Suppose that $P$ has both algorithms. Take an instance of OR-SAT: a list of formulas, each of size at most $n$. Reduce each formula to a string in polynomial time. Leave out the strings that do not encode a pair $(x, 1^k)$, since they do not belong to $\widetilde P$. The others give pairs $(x_i, k_i)$, where $k_i$ is bounded by a polynomial in $n$. Collect the pairs with the same parameter, compose each nonempty group to one pair and apply the kernelization to it. The number of groups and the size of each result are bounded by polynomials in $n$, and some formula is satisfiable if and only if one of the results has the answer yes. So OR-SAT is compressible, and the theorem of Fortnow and Santhanam gives $\mathsf{coNP} \subseteq \mathsf{NP}/\mathrm{poly}$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Bodlaender, Downey, Fellows and Hermelin for the theorem on compositional parameterized problems, compare the assumptions on the unparameterized version and the form of the conclusion with the statement and give the place.

## Depends on

- [Parameterized problems](param-problem.md)
- [Polynomial-time many-one reduction](../../np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)
- [The complexity class NP](../the-classes-p-np-and-conp/np.md)
- [The class coNP](../the-classes-p-np-and-conp/co-np.md)
- [OR-SAT is not compressible unless NP ⊆ coNP/poly](or-sat-is-not-compressible-unless-np-in-conp-poly.md), for the class $\mathsf{NP}/\mathrm{poly}$ and for the proof

## Proof depends on

- [Instance compression of parametric problems](instance-compression-of-parametric-problems.md)

## Related topics

- [Kernelization and fixed-parameter tractability](kernelization-and-fpt.md)

## Sources

- H. L. Bodlaender, R. G. Downey, M. R. Fellows and D. Hermelin, "On problems without polynomial kernels", *Journal of Computer and System Sciences* 75 (2009), 423–434 (not read; unverified).
- L. Fortnow and R. Santhanam, "Infeasibility of instance compression and succinct PCPs for NP", *Journal of Computer and System Sciences* 77 (2011), 91–106 (not read; unverified).
