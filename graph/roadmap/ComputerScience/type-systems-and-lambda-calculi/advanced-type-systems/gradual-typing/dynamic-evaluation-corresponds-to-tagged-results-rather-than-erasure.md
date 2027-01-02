# Dynamic evaluation corresponds to tagged results rather than erasure

Use the dynamic terms and [surface embedding](a-surface-embedding-with-tags-for-dynamic-abstractions-and-primitives.md) $E$ with integer and Boolean literals and total unary primitives
$k:B\to C$ interpreted by $\delta(k,\cdot)$. A dynamic result is a value or a single error
$\mathrm{err}$. Let $\Downarrow_D$ on closed terms be the least relation given by these rules:

- Literals, primitives and abstractions evaluate to themselves.
- For $f\,a$, evaluate $f$ first. An error or a literal gives $\mathrm{err}$ immediately,
  without evaluating $a$.
- If $f$ yields an abstraction or primitive, evaluate $a$. An error gives $\mathrm{err}$.
  For an operand value $u$ and function $\lambda x.\,b$, take the result of evaluating the
  capture-avoiding substitution $b[x:=u]$. For a primitive $k:B\to C$, return $\delta(k,u)$
  if $u$ is a literal of type $B$, and $\mathrm{err}$ otherwise.

To compare results, use $D={?}\to{?}$, the cast notation $[b]_{T,U}$ and the forms $W_T(b)$
and $J_T(b)$ of the surface embedding. Ignore labels and identify bound names up to renaming.
Define the least relation $e\approx f$ between dynamic terms and cast terms, also under
binders, by the following clauses:

- $x\approx x$. If $e_1\approx f_1$ and $e_2\approx f_2$, then
  $e_1\,e_2\approx [f_1]_{?,D}\,[f_2]_{?,?}$.
- Pair a literal or primitive with itself at its declared type $T$. Pair $\lambda x.\,a$
  with $\lambda x{:}?.\,f$ at $T=D$ whenever $a\approx f$. For each such pair $(v,b)$ at
  type $T$, include both $v\approx W_T(b)$ and $v\approx J_T(b)$.

The result relation $\mathcal R$ uses only $v\,\mathcal R\,J_T(b)$ from the value pairs
above and $\mathrm{err}\,\mathcal R\,\mathrm{blame}_{?}\,\ell$ for every label $\ell$.
In particular, an abstraction body may still contain wrapper applications or may contain
tagged values substituted for variables.

For every closed dynamic term $e$, every choice of distinct application labels in $E(e)$
and every dynamic result $r$,

$$
e\Downarrow_D r\quad\Longleftrightarrow\quad
\exists s,\quad E(e)\Downarrow s\ \text{ and }\ r\,\mathcal R\,s.
$$

Here $\Downarrow$ is evaluation by cast insertion and finite reduction. Every result of
$E(e)$ is related to a result of $e$. This comparison concerns finite evaluations and
does not require the operand of a nonfunction to terminate.

## Depends on

- [A surface embedding with tags for dynamic abstractions and primitives](a-surface-embedding-with-tags-for-dynamic-abstractions-and-primitives.md)
- [The gradually typed λ-calculus](the-gradually-typed-lambda-calculus.md)
- [The cast calculus and cast insertion](cast-calculus-and-cast-insertion.md)
- [Signature of function constants](../../syntax-and-consistency-of-gradual-types/const-signature.md)

## Proof depends on

None.

## Sources

- J. G. Siek, M. M. Vitousek, M. Cimini and J. T. Boyland,
  [*Refined criteria for gradual typing*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol032-snapl2015/LIPIcs.SNAPL.2015.274/LIPIcs.SNAPL.2015.274.pdf),
  *1st Summit on Advances in Programming Languages (SNAPL 2015)*, LIPIcs 32, pp. 274–293,
  2015, §4.1, Theorem 2 (not read; unverified), for the dynamic comparison problem only.
- The error order, relation on tagged results and evaluation equivalence are derived here.
