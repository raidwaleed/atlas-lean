# Embedding countably infinite existentially-finitely-covered substructures

Let $\mathcal{L}$ be a countable first-order language, let $\mathcal{A}$ and $\mathcal{B}$ be $\mathcal{L}$-structures, and let $\mathcal{A}'$ be a countably infinite $\mathcal{L}$-substructure of $\mathcal{A}$ (with underlying domain $A'$). Suppose that:

1. $\mathcal{B} \models \operatorname{Th}_\exists(\mathcal{A})$ (every existential $\mathcal{L}$-sentence true in $\mathcal{A}$ is true in $\mathcal{B}$); and
2. for every $a \in A'$, there exists a parameter-free existential $\mathcal{L}$-formula $\theta(x)$ in one free variable such that $\mathcal{A} \models \theta(a)$ and both solution sets $\theta(\mathcal{A}) = \{c \in A \mid \mathcal{A} \models \theta(c)\}$ and $\theta(\mathcal{B}) = \{d \in B \mid \mathcal{B} \models \theta(d)\}$ are finite (not necessarily of equal cardinality).

Then there exists an $\mathcal{L}$-embedding of $\mathcal{A}'$ into $\mathcal{B}$.

## Proof sketch

(outline; not compared with the source's proof)

Write $A' = \{a_0, a_1, \dots\}$, and for each $i$ choose a formula $\theta_i$ as in hypothesis 2 for $a_i$. Let $\psi_0, \psi_1, \dots$ be the quantifier-free $\mathcal{L}$-formulas in the variables $x_0, x_1, \dots$ that are true in $\mathcal{A}$ when every $x_i$ has the value $a_i$. Let $T_n \subseteq B^{n+1}$ be the set of the tuples $(b_0, \dots, b_n)$ such that $\mathcal{B} \models \theta_i(b_i)$ for every $i \le n$, and such that each $\psi_k$ with $k \le n$ whose variables are among $x_0, \dots, x_n$ is true in $\mathcal{B}$ when $x_i$ has the value $b_i$ for $i \le n$. The sets $T_n$ are finite by hypothesis 2 and nonempty by hypothesis 1. [Kőnig's lemma for inverse systems](../../../../ComputerScience/process-calculi/csp-semantic-models/konig-s-lemma-for-inverse-systems.md) yields an infinite coherent sequence $(b_0, b_1, \dots)$ from them under coordinate projection. Every $\psi_k$ is true for it, so $a_i \mapsto b_i$ is an embedding of $\mathcal{A}'$ into $\mathcal{B}$.

## Sources

- L. S. Krapp, "Embedding the prime model of real exponentiation into o-minimal exponential fields", *Bulletin of the London Mathematical Society* 56(3) (2024), 907–913, doi:10.1112/blms.12972 (<https://kops.uni-konstanz.de/handle/123456789/68933>): §2, Theorem 2.1, p. 909. The source uses the finite-branching tree form of Kőnig's lemma, p. 909.
