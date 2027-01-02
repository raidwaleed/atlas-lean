# Truth of universal-existential formulas reduces to containment of conjunctive queries with inequalities

Let $\Phi = \forall x_1 \dots x_n\, \exists y_1 \dots y_m\, \psi$ be an input of the decision problem in
[Truth of universal-existential Boolean formulas is $\Pi_2^p$-complete](forall-exists-boolean-formulas-pi2p-complete.md),
where $n, m \ge 0$ and $\psi$ is a [Boolean formula](../../../../TheoryOfComputation/circuit-complexity/boolean-circuits/boolean-formulas-substitution-depth-and-size/boolean-formula.md)
over $x_1, \dots, x_n, y_1, \dots, y_m$. Pushing negations to the leaves by De Morgan's laws,
$\neg\neg\varphi = \varphi$, $\neg\mathrm{true} = \mathrm{false}$ and $\neg\mathrm{false} = \mathrm{true}$ gives an
equivalent formula $\psi'$ built with binary AND and OR gates from the leaves $x_i$, $\neg x_i$, $y_j$, $\neg y_j$,
true and false, of size linear in the size of $\psi$.

Over a schema with unary relations $T$, $F$ and $V_1, \dots, V_n$, a binary relation $N$ and ternary relations $A$ and
$O$, define two Boolean [conjunctive queries with inequalities](conjunctive-queries-with-inequalities.md), with empty
head tuples.

- $q$ has the variables $t, f, u_1, \dots, u_n$, the single inequality $t \ne f$ and the atoms $T(t)$, $F(f)$,
  $V_i(u_i)$, $N(t, f)$, $N(f, t)$ and $N(u_i, t)$ for $1 \le i \le n$, together with $A(a, b, c)$ and $O(a, b, d)$
  for all $a, b \in \{t, f, u_1, \dots, u_n\}$, where $c = t$ if $a = b = t$ and $c = f$ otherwise, and $d = t$ if
  $a = t$ or $b = t$ and $d = f$ otherwise. Each $u_i$ is thus read as false in the input positions.
- $q'$ has a variable $w_i$ for each $x_i$ and a variable $s_j$ for each $y_j$ occurring in $\psi'$, negated or
  not, and one term $z_\nu$ for each node $\nu$ of $\psi'$: $z_\nu = w_i$ for a leaf $x_i$, $z_\nu = s_j$ for a
  leaf $y_j$, and a fresh variable for every other node. Its atoms are $V_i(w_i)$ for each $x_i$ occurring in
  $\psi'$, negated or not; for a leaf $\nu = \neg x_i$, the atom $N(w_i, z_\nu)$ and the inequality
  $w_i \ne z_\nu$; for a leaf $\nu = \neg y_j$, the atom $N(s_j, z_\nu)$ and the inequality $s_j \ne z_\nu$;
  $T(z_\nu)$ for a leaf true and $F(z_\nu)$ for a leaf false; $A(z_\lambda, z_\rho, z_\nu)$ for a node
  $\nu = \lambda \wedge \rho$ and $O(z_\lambda, z_\rho, z_\nu)$ for a node $\nu = \lambda \vee \rho$; and $T(z_r)$
  for the root $r$.

Then $\Phi$ is true if and only if $q \subseteq q'$. The map sending $\Phi$ to $(q, q')$, and every malformed input
to the pair $\mathrm{Answer}() \mathrel{:-} T(x)$ and $\mathrm{Answer}() \mathrel{:-} F(x)$, in which the first is
not contained in the second, is computable in polynomial time: $q$ has $O(n^2)$ atoms and $q'$ has size linear in
the size of $\psi$. It is therefore a
[polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)
from the truth of universal-existential formulas to containment of conjunctive queries with inequalities.

## Depends on

- [Truth of universal-existential Boolean formulas is $\Pi_2^p$-complete](forall-exists-boolean-formulas-pi2p-complete.md), for the decision problem
- [Boolean formula](../../../../TheoryOfComputation/circuit-complexity/boolean-circuits/boolean-formulas-substitution-depth-and-size/boolean-formula.md)
- [Evaluation of a Boolean formula](../../../../TheoryOfComputation/circuit-complexity/boolean-circuits/boolean-formulas-substitution-depth-and-size/eval.md)
- [Conjunctive queries with inequalities](conjunctive-queries-with-inequalities.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Proof depends on

- [Homomorphism criterion for containment of conjunctive queries with inequalities](containment-of-cqs-with-inequalities-via-homomorphic-images.md)

## Sources

- The construction and the equivalence are derived here, for the hardness half of Theorem 30.10 (p. 278) of
  M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version
  of 19 August 2022 (not read; unverified).
