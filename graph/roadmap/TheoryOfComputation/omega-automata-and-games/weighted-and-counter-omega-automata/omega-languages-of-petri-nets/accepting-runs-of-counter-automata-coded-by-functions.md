# Accepting runs of real-time counter automata coded by functions

Let $k\ge1$, let $\Gamma=\{\gamma_0,\dots,\gamma_{g-1}\}$ be a finite alphabet, and let $(\mathcal P_z)_{z\in\mathbb N}$ be a computable enumeration of real-time Büchi $k$-counter automata over $\Gamma$, as on the page of [real-time Büchi one-counter automata](../omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md), with the states of $\mathcal P_z$ numbered $0,\dots,|K_z|-1$. A function $\alpha\colon\mathbb N\to\mathbb N$ *codes* the infinite word $\gamma_{\alpha(0)}\gamma_{\alpha(1)}\cdots$ when $\alpha(n)<g$ for every $n$. A function $\rho\colon\mathbb N\to\mathbb N$ *codes* the sequence of tuples $(q_n,c_{1,n},\dots,c_{k,n})$, where $\rho(n)$ is the iterated pair $\langle q_n,\langle c_{1,n},\dots\rangle\rangle$ for the bijective pairing $\langle\cdot,\cdot\rangle$ of the [oracle matrix page](../../../degrees-and-hierarchies/analytical-hierarchy/oracle-matrix.md). Every infinite word over $\Gamma$ and every sequence of configurations has a code.

There are [oracle matrices](../../../degrees-and-hierarchies/analytical-hierarchy/oracle-matrix.md) $\mathrm{Step}$, with function arguments $\alpha,\rho$ and number arguments $z,n$, and $\mathrm{Fin}$, with function argument $\rho$ and number arguments $z,n,m$, such that for all $z$, $\alpha$ and $\rho$: $\alpha$ codes a word $\sigma$ and $\rho$ codes an accepting run of $\mathcal P_z$ on $\sigma$ if and only if

$$
\forall n\ \mathrm{Step}(z,\alpha,\rho,n)=1\quad\text{and}\quad\forall n\ \exists m\ \mathrm{Fin}(z,\rho,n,m)=1 .
$$

Here $\mathrm{Step}(z,\alpha,\rho,n)=1$ says that $\alpha(n)<g$, that $\rho(0)$ codes the initial configuration $(q_0,0,\dots,0)$ of $\mathcal P_z$, that $\rho(n)$ and $\rho(n+1)$ code configurations $(q,c_1,\dots,c_k)$ and $(q',c_1',\dots,c_k')$ of $\mathcal P_z$, with $q,q'$ states of $\mathcal P_z$ and natural counters, and that $\mathcal P_z$ has a transition $(q,\gamma_{\alpha(n)},i_1,\dots,i_k,q',j_1,\dots,j_k)$ whose guard bits match, $i_m=0$ exactly when $c_m=0$, and with $c_m'=c_m+j_m$ for every $m$; as $c_m'$ is a natural number, a decrement of a zero counter is rejected, not truncated. $\mathrm{Fin}(z,\rho,n,m)=1$ says that $m>n$ and that $\rho(m)$ codes a configuration whose state is accepting. Being an accepting run is thus a $\Pi^0_2$ property of the index, the word and the run.

## Depends on

- [Real-time Büchi one-counter automata](../omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md)
- [Oracle-computable Boolean matrices](../../../degrees-and-hierarchies/analytical-hierarchy/oracle-matrix.md)

## Proof depends on

- [Oracle codes](../../../degrees-and-hierarchies/turing-degrees-and-the-turing-jump/oracle-code.md): both tests query finitely many values of $\alpha$ and $\rho$ and decode them with the unpairing functions (Mathlib, `Nat.unpair`, `Nat.pair_unpair`, `Primrec.unpair`). The finite tables of $\mathcal P_z$ are computed from $z$ by the enumeration, which is computable but need not be primitive recursive, so this subroutine may use unbounded search (`Cslib.Decidability.OracleCode.rfind`); it halts on every $z$ as the enumeration is total. The check of the decoded tables against the decoded configurations is a bounded scan. So the tests are built from the basic codes by pairing, composition, primitive recursion and search, with the oracle instruction for each query, and halt with output $0$ or $1$ on every input (plain text).
- A run reads one letter per step and starts in $(q_0,0,\dots,0)$; it is accepting when some accepting state occurs infinitely often. Accepting states at arbitrarily late steps, that is, after every step $n$ at some later step $m$, occur at infinitely many steps ([infinitely many input lengths](../../../circuit-complexity/circuit-lower-bounds-by-failure-frequency/infinitely-many-input-lengths.md)), and as there are finitely many accepting states, one of them occurs at infinitely many steps (Mathlib, `Finite.exists_infinite_fiber`); the converse is clear.

## Expansion

- Formalize the two matrices and the characterization.

## Sources

- The result is derived here.
