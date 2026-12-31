# Kahr sentences reduce to a ∀∃ sentence and a universal sentence with one binary predicate

Let $\psi=\forall x\exists y\forall z\,\varphi(x,y,z)$ be a sentence of [Kahr's class](the-prefix-class-forall-exists-forall-is.md): $\varphi$ is quantifier-free, without equality, constants and function symbols, with unary predicates $P_1,\dots,P_m$, $m\ge0$, and one binary predicate $Q$. Put $k=m+4$, let $R$ be a binary predicate, and write

$$
E(u,v)=R(u,v)\wedge\neg R(v,u).
$$

For a tuple $\bar u=(u_0,\dots,u_{k-1})$ of variables let $C(\bar u)$ be the conjunction of $R(u_0,u_0)$ and of the $E(u_i,u_{i+1})$ for $0\le i<k-1$. Let $\varphi^*(\bar x,\bar y,\bar z)$ arise from $\varphi$ by replacing, for $u,v\in\{x,y,z\}$, each atom $P_l(u)$ by $R(u_1,u_{3+l})$ and each atom $Q(u,v)$ by $R(u_1,v_3)$. Let $\beta_0$ be the conjunction of

1. $C(\bar x)\wedge E(x_{k-1},y_0)\to R(y_0,y_0)$;
2. $\bigwedge_{0\le i<k-1}E(x_i,x_{i+1})\to\bigvee_{0\le i<k}R(x_i,x_i)$;
3. $C(\bar x)\wedge E(x_{k-1},y_0)\wedge C(\bar y)\wedge C(\bar z)\to\varphi^*(\bar x,\bar y,\bar z)$.

Then $\psi$ is satisfiable if and only if the conjunction of the two sentences

$$
\forall u\,\exists v\,E(u,v),\qquad \forall\bar x\,\forall\bar y\,\forall\bar z\,\beta_0
$$

is satisfiable, and the same holds for satisfiability in finite structures. All structures are nonempty.

This conjunction is equivalent to the sentence $\forall u\,\forall\bar x\,\forall\bar y\,\forall\bar z\,\exists v\,\bigl(E(u,v)\wedge\beta_0\bigr)$, which has the form $\forall^{3k+1}\exists$ and whose only predicate is $R$. It is computed from $\psi$.

In the model of the two sentences that the proof builds from a model of $\psi$, $R(u,u)$ marks the first element of a chain of $k$ elements along $E$, which stands for one element of the model of $\psi$; the pairs with $R$ in both directions code the predicates of $\psi$, and the last element of a chain is followed by the first element of the chain of a witness. In an arbitrary model of the two sentences $R$ need not hold in both directions on these pairs. There one chain is chosen for each marked element, and the predicates are read from the directed atoms $R(u_1,u_{3+l})$ and $R(u_1,v_3)$ of $\varphi^*$.

## Depends on

- [Prefix-vocabulary classes](prefix-vocabulary-classes.md)

## Proof depends on

None.

## Expansion

Compare the construction with the proof of Theorem 3.1.23 in the cited book, which may code the predicates in another way.

## Sources

- E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, doi:10.1007/978-3-642-59207-2, Theorem 3.1.23, pp. 112–115, and Corollary 3.1.24, p. 113 (not read; unverified): background, for the conjunctions of a $\forall\exists$ sentence and a universal sentence with one binary predicate, and for the prenex class.
- The statement in this form and its proof are derived here.
