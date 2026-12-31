# The cases of the triples-to-cells function exclude each other on the triples of a computation

Let $\mathcal A = (Q, \Sigma, q_0, q_f, \delta_{\mathcal A})$ be a [Turing machine with a left-end marker](turing-machines-with-a-left-end-marker.md), with blank $\sqcup$, marker $\triangleright$, move symbols $\mathsf l$ and $\mathsf r$ and computation $(C_n \mid n < H)$ with empty input, write $C_n(m)$ for cell $m$ of $C_n$, and let $Q^- = Q \setminus \{q_f\}$. Call $(x, y, z)$ a *triple of the computation* if, for some $n$ with $0 < n < H$, it is one of

- $(\sqcup, C_{n-1}(0), C_{n-1}(1))$;
- $(C_{n-1}(m-1), C_{n-1}(m), C_{n-1}(m+1))$, for some $m$ with $0 < m < n$;
- $(C_{n-1}(n-1), \sqcup, C_n(0))$.

There are none if $H = 1$. These are the triples at which [The triples-to-cells function determines the computation](triples-to-cells-function-determines-the-computation.md) applies the [triples-to-cells function](triples-to-cells-function.md) $\tau_{\mathcal A}$. For a triple $(x, y, z)$, consider the conditions of the first four cases of $\tau_{\mathcal A}$, the first two without their condition $y \in \Sigma \cup \{\triangleright\}$:

1. $x \in Q^- \times (\Sigma \cup \{\triangleright\})$ and $\delta_{\mathcal A}(x) = (q', \mathsf r)$ for some $q' \in Q$;
2. $z \in Q^- \times \Sigma$ and $\delta_{\mathcal A}(z) = (q', \mathsf l)$ for some $q' \in Q$;
3. $y \in Q^- \times \Sigma$ and $\delta_{\mathcal A}(y) = (q', s')$ for some $q' \in Q$ and $s' \in \Sigma$;
4. $y = (q, s)$ with $q \in Q^-$, and $\delta_{\mathcal A}(y) = (q', \mathsf l)$ or $\delta_{\mathcal A}(y) = (q', \mathsf r)$ for some $q' \in Q$.

At each triple of the computation at most one of these conditions holds, and if condition 1 or condition 2 holds, then $y \in \Sigma \cup \{\triangleright\}$. So at these triples $\tau_{\mathcal A}$ takes the value of the case whose condition holds, or $y$ if none does, whatever the order in which the cases are tried, and with or without the condition $y \in \Sigma \cup \{\triangleright\}$ in the first two cases. In particular, at the triples of the computation, $\tau_{\mathcal A}$ agrees with the function given by these cases with the first two forming one case, which is how [The triples-to-cells function of a Turing machine](triples-to-cells-function.md) describes the source's definition.

## Depends on

- [Turing machines with a left-end marker and their computation from the empty tape](turing-machines-with-a-left-end-marker.md)
- [The triples-to-cells function of a Turing machine](triples-to-cells-function.md)

## Proof depends on

None.

## Sources

- D. Bresolin, A. Kurucz, E. Muñoz-Velasco, V. Ryzhikov, G. Sciavicco and M. Zakharyaschev, *Horn fragments of the Halpern–Shoham interval temporal logic*, ACM Transactions on Computational Logic 18(3), Article 22, 2017, doi:10.1145/3105909, for the machines and their computation (§4.2) and the function $\tau_{\mathcal A}$ of (26) (§4.4), as the pages linked above give them. The statement and its proof are derived here.
