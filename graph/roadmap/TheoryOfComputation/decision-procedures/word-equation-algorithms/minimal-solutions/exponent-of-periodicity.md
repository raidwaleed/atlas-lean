# Exponent of periodicity

The exponent of periodicity of a word is the largest $k$ such that $u^k$ is a factor of the word for some nonempty word $u$, and $0$ for the empty word; for a word equation with a nonerasing solution it is the largest value over the solution words of its length-minimal solutions.

Let $A$ be an alphabet, finite or infinite. For a word $w \in A^*$ the exponent of periodicity is

$$
\mathrm{per}(w) = \max \big( \{0\} \cup \{ k \ge 1 : u^k \text{ is a factor of } w \text{ for some } u \in A^+ \} \big) ,
$$

so $\mathrm{per}(\varepsilon) = 0$ and $\mathrm{per}(w) \ge 1$ for nonempty $w$.

For a word equation $U = V$ over $A$ that has a nonerasing solution, its exponent of periodicity is

$$
\mathrm{per}(U = V) = \max \{ \mathrm{per}(\sigma(U)) : \sigma \text{ a length-minimal solution of } U = V \},
$$

the maximum of a finite nonempty set of numbers, where [length-minimal solutions](length-minimal-solution.md) send every variable that occurs to a nonempty word and every other variable to $\varepsilon$, and make the common word $\sigma(U)=\sigma(V)$ as short as possible. For an equation without nonerasing solutions, such as $X = \varepsilon$, there is no length-minimal solution, and $\mathrm{per}(U = V) = 0$ by convention.

## Remarks

The source's claims beyond the statement above.

The $A$-exponent of periodicity $\mathrm{per}_A(w)$ is defined in the same way as $\mathrm{per}(w)$, with $u$ restricted to single letters $u \in A$; it is the length of the longest block $a^\ell$ in $w$, and $0$ for $w = \varepsilon$. The $A$-exponent of periodicity of a word equation that has a nonerasing solution is defined in the same way as $\mathrm{per}(U = V)$, with $\mathrm{per}_A$ in place of $\mathrm{per}$.

Derived here: the candidate set in the definition of $\mathrm{per}(w)$ is bounded by $|w|$, because $u^k$ with $u \neq \varepsilon$ is a factor of $w$ only for $k \le |w|$; including $0$ makes the maximum exist also for the empty word and for the empty alphabet. The maximum over length-minimal solutions exists because all of them have the same length $|\sigma(U)|$, which bounds the exponents; over a finite alphabet there are only finitely many such solutions.

## Sources

- Artur Jeż, "Recompression: a simple and powerful technique for word equations", arXiv:1203.3705v3 (2014), https://arxiv.org/abs/1203.3705v3; published in Journal of the ACM 63(1), Article 4 (2016), https://doi.org/10.1145/2743014; conference version STACS 2013, LIPIcs 20, 233–244, https://doi.org/10.4230/LIPIcs.STACS.2013.233, Definition 5 (Section 8, "Exponent of periodicity"); the informal definition is in Section 1
- Volker Diekert, "Makanin's Algorithm for Solving Word Equations with Regular Constraints", Report Nr. 1998/02, Fakultät Informatik, Universität Stuttgart (1998), https://elib.uni-stuttgart.de/server/api/core/bitstreams/3846bd76-7ca9-4e0d-8595-75cc76db3018/content; with minor modifications Chapter 12, "Makanin's Algorithm", of M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press (2002), 387–442, https://doi.org/10.1017/CBO9781107326019.013, Definition 2.4 (Section 2.2), the same notion written $\exp(w)$
