# First-order rewriting for single-atom queries

Take a database schema with one primary key per relation name, and constants, facts, databases and repairs as in [Blocks and repairs under primary keys](consistent-query-answering-under-primary-keys/blocks-and-repairs-under-primary-keys.md). Let $R$ be a relation name of arity $n$ with primary key $\{1, \dots, k\}$, where $0 \le k \le n$, and let $q$ be the Boolean query that consists of one atom $R(u_1, \dots, u_n)$, where each term $u_i$ is a variable or a constant and all variables are existentially quantified.

For distinct variables $z_1, \dots, z_n$ let $\theta(z_1, \dots, z_n)$ be the conjunction of the equalities $z_i = c$ for every position $i$ at which $u_i$ is a constant $c$, and $z_i = z_j$ for all positions $i < j$ at which $u_i$ and $u_j$ are the same variable. The empty conjunction is true. Then for every database $db$, every repair of $db$ satisfies $q$ if and only if $db$ satisfies the first-order sentence

$$
\exists z_1 \cdots \exists z_k \Bigl(\exists z_{k+1} \cdots \exists z_n\, R(z_1, \dots, z_n) \wedge \forall z_{k+1} \cdots \forall z_n\, \bigl(R(z_1, \dots, z_n) \to \theta(z_1, \dots, z_n)\bigr)\Bigr),
$$

in which the quantifiers range over all constants and each constant stands for itself. For $k = 0$ the key is empty, all facts with relation name $R$, if there are any, form one block, there are no outer quantifiers, and the sentence says that $R$ has a fact and all its facts match the atom. In particular $\mathrm{CERTAINTY}(q)$ is expressible in first-order logic, by a sentence with equality and constants.

## Proof sketch

A fact $R(a_1, \dots, a_n)$ is an instance of the atom exactly when $\theta(a_1, \dots, a_n)$ holds. So the sentence says that some block of facts with relation name $R$ consists only of instances of the atom, and this is the condition for $q$ to hold in every repair.

## Remarks

See [Attack-graph trichotomy for consistent query answering](consistent-query-answering-under-primary-keys/attack-graph-trichotomy-for-consistent-query-answering.md) for self-join-free Boolean conjunctive queries.

## Depends on

- [Blocks and repairs under primary keys](consistent-query-answering-under-primary-keys/blocks-and-repairs-under-primary-keys.md)
- [Certainty of a Boolean query under primary keys](consistent-query-answering-under-primary-keys/certainty-of-a-boolean-query-under-primary-keys.md)
- [Relational calculus and domain independence](../relational-calculus/relational-calculus-and-domain-independence.md)

## Proof depends on

- [Consistent answers to single-atom queries](consistent-answers-to-single-atom-queries.md)

## Sources

- P. Koutris and J. Wijsen, *A trichotomy in the data complexity of certain query answering for conjunctive queries*, arXiv:1501.07864v1, Section 3 (blocks, repairs and CERTAINTY(q)). Background reference. <https://arxiv.org/pdf/1501.07864v1>
