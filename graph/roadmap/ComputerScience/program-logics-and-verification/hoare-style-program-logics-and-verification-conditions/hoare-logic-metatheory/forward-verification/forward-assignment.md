# Forward assignment with an old-value witness

Let $L$ be any first-order language with equality and fix an $L$-structure
with domain $D$. Let $V$ be a set of variables with decidable equality.
A store is a function $s:V\to D$. For $x\in V$ and $a\in D$, the store
$s[x\mapsto a]$ assigns $a$ to $x$ and agrees with $s$ elsewhere.

Let $P$ be an $L$-formula with free variables in $V$ and $e$ an $L$-term over $V$.
Choose distinct $x,z\in V$ such that $z$ is not free in $P$ and does not occur
in $e$. Bound occurrences of $z$ in $P$ are allowed.

Write $e(s)$ for the value of $e$ in $s$. Here `x := e` denotes the relation
pairing each store $s$ with $s[x\mapsto e(s)]$. This is assignment in regular programs over first-order terms, not an IMP command, whose arithmetic expressions form a separate syntax. Its
[strongest postcondition](final-image.md) $\mathrm{SP}_{x:=e}(P)$ is the image
of the stores satisfying $P$ under this relation. For every store $t$,

$$
t\in\mathrm{SP}_{x:=e}(P)\quad\Longleftrightarrow\quad
t\models\exists z.\,\bigl(P[z/x]\land x=e[z/x]\bigr).
$$

Here $[z/x]$ renames free variables without capture in the
[formula](../../../../../Logic/first-order-logic/first-order-syntax/rename.md) and the
[term](../../../../../Logic/first-order-logic/first-order-syntax/rename-term.md)
by the map $\rho:V\to V$ that sends $x$ to $z$ and fixes every other variable.
The quantified $z$ represents the old value of $x$, whereas the free $x$ in the
equality denotes the final value $t(x)$. The equivalence concerns satisfaction
at each store, not an identity of formulas. If $D$ is empty, there is no such
store since $x\in V$.

## Remarks

This is not part of the formal statement. Over the integers, from $x=4$ the assignment `x := 3` gives $\exists z.\ z=4\land x=3$, true exactly when $x=3$, and `x := x + 1` gives $\exists z.\ z=4\land x=z+1$, true exactly when $x=5$; from $0\le x\le 3$, `x := x + 1` gives $1\le x\le 4$. Substituting $x+1$ for $x$ in $x=4$ would give $x=3$ instead, and keeping $x=4$ while adding $x=3$ would give no store at all. The condition on free variables matters. With $P$ given by $z=0$ and $x\ne z$ as variable names, `x := 1` leaves $z=0$, but $\exists z.\,(z=0\land x=1)$ also accepts a final store with $x=z=1$. Nor can the old-value quantifier always be eliminated: in the language of addition, equality and integer constants, `x := x + x` from the true precondition gives exactly the even integers. Fixing the other variables, each equality of linear terms in $x$ holds everywhere or at most at one integer, so every quantifier-free combination defines a finite or cofinite set of values of $x$. The even integers are neither.

## Proof sketch

For a candidate old value $a\in D$, evaluate the conjunction at $u=t[z\mapsto a]$.
By [the semantics of renaming](../../../../../Logic/first-order-logic/first-order-syntax/realize-rename.md),
$u\models P[z/x]$ exactly when $u\circ\rho\models P$. The stores $u\circ\rho$
and $t[x\mapsto a]$ both give $a$ at $x$ and $t(y)$ at every $y$ distinct from
$x$ and $z$. Since $z$ is not free in $P$, these stores agree on all its free
variables and hence [give $P$ the same truth value](../../../../../Logic/first-order-logic/first-order-syntax/realize-congr.md).

Likewise, $e[z/x]$ at $u$ has value $e(t[x\mapsto a])$. To see this by induction
on $e$, note that the two evaluations agree for each variable in $e$ because
none is $z$. At a function application, the same function acts on equal
argument values. As $x\ne z$, we have $u(x)=t(x)$. Thus $a$ is a witness
exactly when

$$
t[x\mapsto a]\models P\qquad\text{and}\qquad t(x)=e(t[x\mapsto a]).
$$

If $s\models P$ and $t=s[x\mapsto e(s)]$, take $a=s(x)$. Restoring $a$ gives
$t[x\mapsto a]=s$, and $t(x)=e(s)$, so both conditions hold.

Conversely, given such a witness $a$, put $s=t[x\mapsto a]$. Then $s\models P$
and $e(s)=t(x)$, so the assignment sends $s$ to

$$
s[x\mapsto e(s)]=t[x\mapsto a][x\mapsto t(x)]=t.
$$

In both directions, the last update determines the value at $x$ and leaves
every other variable unchanged.

## Sources

- Frank Pfenning, [*Weakest Preconditions and Strongest Postconditions*](https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf), CMU 15-414, lecture 11 (2022), §5, pp. L11.7–L11.8; §6, pp. L11.8–L11.9.
