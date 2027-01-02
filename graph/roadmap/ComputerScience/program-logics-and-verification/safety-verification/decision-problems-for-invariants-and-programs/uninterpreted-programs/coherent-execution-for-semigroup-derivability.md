# A coherent execution for derivability of semigroup equations modulo associativity

Fix $k,m\in\mathbb N$ and terms $p_0,\dots,p_m,q_0,\dots,q_m\in T_k$, as on the page on [derivability of semigroup equations](../../../../../Logic/modal-logic/undecidable-modal-logics/products-of-modal-logics/logics-between-the-commutator-of-s5-and-s5n/derivability-of-semigroup-equations.md). Use [executions of uninterpreted programs](uninterpreted-programs-and-their-verification.md) over the signature that has a binary function symbol $f$ and the initial-value constants, and the [associativity axiom](associativity-axiom.md) $\mathcal A_f$.

For $r,s\in T_k$ build the execution $\rho(r,s)$ as follows. Take variables $g_0,\dots,g_k$, and one more variable $x_o$ for every occurrence $o$ of a compound term $(u_1;u_2)$ inside the list $p_0,\dots,p_m,q_0,\dots,q_m,r,s$, all of them different. For an occurrence $o$ of a term let $z(o)$ be $g_j$ if it is the variable $v_j$, and $x_o$ otherwise. Then $\rho(r,s)$ is the word

1. for every compound occurrence $o=(o_1;o_2)$, in an order in which each occurrence comes after the occurrences inside it, the two letters $\mathtt{assume}(x_o=g_0)$ and $x_o:=f(z(o_1),z(o_2))$;
2. then $\mathtt{assume}(z(p_i)=z(q_i))$ for $i=0,\dots,m$, for the occurrences of the whole terms $p_i$ and $q_i$;
3. then $\mathtt{assume}(z(r)\ne z(s))$, for the occurrences of the whole terms $r$ and $s$.

The execution $\rho(r,s)$ can be computed from $(r,s)$, and:

1. $\rho(r,s)$ is [coherent modulo](verification-modulo-axioms.md) $\mathcal A_f$. At no point of $\rho(r,s)$ is a computed term dropped: each one is equal, modulo $\mathcal A_f$ and the assumptions made so far, to the term stored in some variable.
2. $\rho(r,s)$ is feasible modulo $\mathcal A_f$ if and only if $r\approx s$ is not derivable from $p_0\approx q_0,\dots,p_m\approx q_m$ using the associative law.

Item 1 holds for both answers of item 2. The assumption $x_o=g_0$ keeps the initial value of $x_o$ equal to a stored term once $x_o$ is overwritten. It does not restrict the semigroup, as that initial value occurs nowhere else.

## Depends on

- [Uninterpreted programs and their verification problem](uninterpreted-programs-and-their-verification.md)
- [Verification of uninterpreted programs modulo axioms](verification-modulo-axioms.md)
- [The associativity axiom for one function symbol](associativity-axiom.md)
- [Derivability of semigroup equations using the associative law](../../../../../Logic/modal-logic/undecidable-modal-logics/products-of-modal-logics/logics-between-the-commutator-of-s5-and-s5n/derivability-of-semigroup-equations.md)

## Proof depends on

- [Derivability using the associative law is truth in all semigroups](../../../../../Logic/modal-logic/undecidable-modal-logics/products-of-modal-logics/logics-between-the-commutator-of-s5-and-s5n/derivability-is-truth-in-all-semigroups.md)

## Expansion

Compare the execution with the reduction in Appendix C.1 of the arXiv version of the article cited below.

## Sources

- Umang Mathur, P. Madhusudan and Mahesh Viswanathan, *What’s Decidable About Program Verification Modulo Axioms?*, arXiv:1910.10889v2 (2019), Appendix C.1, Theorem 12, pp. 36–38 (not read; unverified): background, for a reduction of this kind.
- The construction and its proof are derived here.
