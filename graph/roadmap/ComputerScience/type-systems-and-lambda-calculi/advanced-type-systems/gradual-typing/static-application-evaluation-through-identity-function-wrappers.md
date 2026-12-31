# Static application evaluation through identity function wrappers

Fix integer and Boolean literals and a family of unary primitives $k:B\to C$ between these
base types, with total interpretations $\delta(k,\cdot)$ on literals of type $B$.
The simply typed terms are these constants, variables, abstractions $\lambda x{:}A.\,e$
and applications. Types are built from the base types by arrows, without $?$.
Constants have their declared types and variables their context types. An abstraction has
type $A\to B$ when its body has type $B$ with $x:A$ added to the context. Application of a
term of type $A\to B$ requires an argument of type $A$ and gives type $B$.

On closed terms let $\Downarrow_S$ be the least evaluation relation with these rules:

- A literal, primitive or abstraction is a value and evaluates to itself.
- To evaluate $f\,a$, first evaluate $f$, then $a$ to a value $u$. If the function value is
  $\lambda x{:}A.\,b$, the result is the result of evaluating $b[x:=u]$, with substitution
  avoiding capture. If it is a primitive $k:B\to C$ and $u$ is a literal of type $B$, the
  result is $\delta(k,u)$.

Give the applications of a term $e$ distinct natural-number labels to obtain a term
$e^\ell$ of the gradually typed λ-calculus (GTLC). For every static context $\Gamma$ and
static type $T$,

$$
\Gamma\vdash_S e:T\quad\Longleftrightarrow\quad\Gamma\vdash e^\ell:T.
$$

Cast insertion for such a typing introduces only casts from a static type to itself.
For closed well-typed $e$ and every simply typed value $v$, with $w$ ranging over
cast-calculus values,

$$
e\Downarrow_S v\quad\Longleftrightarrow\quad
\exists w,\quad e^\ell\Downarrow w\ \land\ |w|=v.
$$

Here $\Downarrow$ uses cast insertion and finite reduction. Erasure $|w|$ removes all casts,
including those inside abstraction bodies, and retains binder types. Compare terms up to
renaming of bound variables, without application labels. No evaluation of $e^\ell$ yields blame.

For example, take $A=\mathrm{int}\to\mathrm{int}$ and $I=\lambda x{:}\mathrm{int}.\,x$.
The simply typed result of $(\lambda f{:}A.\,f)\,I$ is $I$. The GTLC result has three
identity function casts around $I$, each from $A$ to $A$.

## Depends on

- [The gradually typed λ-calculus](the-gradually-typed-lambda-calculus.md)
- [The cast calculus and cast insertion](cast-calculus-and-cast-insertion.md)
- [Static gradual types](../../syntax-and-consistency-of-gradual-types/is-static.md)
- [Signature of function constants](../../syntax-and-consistency-of-gradual-types/const-signature.md)
- [Application labels](../../syntax-and-consistency-of-gradual-types/labels.md)

## Proof depends on

- [Consistency is equality on static types](../../syntax-and-consistency-of-gradual-types/iff-eq-of-static.md)

## Sources

- J. G. Siek, M. M. Vitousek, M. Cimini and J. T. Boyland,
  [*Refined criteria for gradual typing*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol032-snapl2015/LIPIcs.SNAPL.2015.274/LIPIcs.SNAPL.2015.274.pdf),
  *1st Summit on Advances in Programming Languages (SNAPL 2015)*, LIPIcs 32, pp. 274–293,
  2015, §4.1, Theorem 1 (not read; unverified), for the static comparison setting.
- The evaluation comparison by erasure and the wrapper count are derived here using the linked cast rules.
