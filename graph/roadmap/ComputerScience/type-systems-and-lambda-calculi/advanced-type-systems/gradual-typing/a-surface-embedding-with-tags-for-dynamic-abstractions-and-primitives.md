# A surface embedding with tags for dynamic abstractions and primitives

Dynamic terms are integer and Boolean literals, unary primitives $k:B\to C$ between those
base types, variables, unannotated abstractions and applications. Each primitive has a total
interpretation on literals of its input type. Values are literals, primitives and abstractions.

Write $D={?}\to{?}$ and $I=\lambda z{:}?.\,z$. Define an embedding $E$ into the surface
language of the gradually typed λ-calculus (GTLC) by

$$
\begin{aligned}
E(x)&=x, & E(f\,a)&=E(f)\,E(a),\\
E(c)&=I\,c, & E(\lambda x.\,b)&=I\,(\lambda x{:}?.\,E(b)),
\end{aligned}
$$

where $c$ ranges over literals and primitives. Use fresh bound names for $I$ and distinct
natural-number labels on all applications, including the new ones. There are no explicit
casts in this surface syntax. In any context giving every variable type $?$ and containing
all free variables of $e$, the term $E(e)$ has type $?$.

For the result of cast insertion, write $[b]_{T,U}$ for a cast of $b$ from $T$ to $U$,
suppressing its label. For a closed dynamic value $v$, define its raw cast term $b$ and type
$T$ as follows:

- For a literal $c:B$, take $b=c$ and $T=B$.
- For a primitive $k:B\to C$, take $b=k$ and $T=B\to C$.
- For $\lambda x.\,a$, take $b=\lambda x{:}?.\,f$ and $T=D$, where $f$ is the cast insertion
  of $E(a)$ with $x:?$ in scope.

Cast insertion for $E(v)$ gives $W_T(b)$ below. Its evaluation yields the tagged value
$J_T(b)$, where the casts introduced by the outer application and its factorization use
that application's label:

$$
W_T(b)=[I]_{D,D}\,[b]_{T,?},\qquad
J_T(b)=\begin{cases}
[b]_{T,?} & T\text{ a base type or }T=D,\\
\bigl[[b]_{T,D}\bigr]_{D,?} & T=B\to C\text{ for base types }B,C.
\end{cases}
$$

In particular, $\lambda x{:}?.\,x$ alone has type $D$, not $?$.
The embedded dynamic identity evaluates to its injection from $D$ to $?$.
Removing that cast leaves the annotated identity, not the application $E(\lambda x.\,x)$.

## Depends on

- [The gradually typed λ-calculus](the-gradually-typed-lambda-calculus.md)
- [The cast calculus and cast insertion](cast-calculus-and-cast-insertion.md)
- [Signature of function constants](../../syntax-and-consistency-of-gradual-types/const-signature.md)
- [Application labels](../../syntax-and-consistency-of-gradual-types/labels.md)

## Proof depends on

- [Function matching](../../syntax-and-consistency-of-gradual-types/fun-match.md)
- [Type consistency](../../syntax-and-consistency-of-gradual-types/consistent.md)

## Sources

- J. G. Siek, M. M. Vitousek, M. Cimini and J. T. Boyland,
  [*Refined criteria for gradual typing*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol032-snapl2015/LIPIcs.SNAPL.2015.274/LIPIcs.SNAPL.2015.274.pdf),
  *1st Summit on Advances in Programming Languages (SNAPL 2015)*, LIPIcs 32, pp. 274–293,
  2015, §4.1, Theorem 2 (not read; unverified), for the dynamic embedding problem only.
- The surface translation that wraps abstractions as well as constants and the tagged value formulas are derived here.
