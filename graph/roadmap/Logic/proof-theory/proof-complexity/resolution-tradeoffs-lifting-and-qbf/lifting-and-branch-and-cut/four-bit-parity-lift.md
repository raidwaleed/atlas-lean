# Four-bit parity lift of a CNF formula

Let $F$ be a CNF formula and let $z_1, \dots, z_n$ be the variables that occur in it. The **four-bit parity lift** $F \circ \mathrm{XOR}_4^n$ is the CNF formula in the $4n$ variables $x_{i,j}$, $1 \le i \le n$, $1 \le j \le 4$, that is obtained from $F$ by the substitution

$$
z_i := x_{i,1} \oplus x_{i,2} \oplus x_{i,3} \oplus x_{i,4}
$$

and expansion into clauses, as follows. For each clause $C \in F$ and each assignment $w \in \{0,1\}^{4n}$ under which every literal of $C$ is false after the substitution, it has the clause that is falsified exactly by the assignments $x$ with $x_{i,j} = w_{i,j}$ for every variable $z_i$ of $C$ and every $j$.

See [Lifting resolution depth to semantic cutting planes depth](semantic-cutting-planes-depth-lifting.md).

## Sources

- N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, A. Wigderson, "On the power and limitations of branch and cut", *CCC 2021*, LIPIcs 200, doi:10.4230/LIPIcs.CCC.2021.6, arXiv:2102.05019v2 (version read: Section 5.1, Theorem 5.5).
