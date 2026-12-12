# Doubly exponentially bounded PCP reduces to acyclic subword constraints

There is a polynomial-time transformation from an instance $P=(\Sigma_1,\Sigma_2,f,g,\ell)$ of [doubly exponentially bounded PCP](doubly-exponentially-bounded-pcp-is-2nexptime-complete.md) to an [acyclic subword-order string constraint](acyclic-subword-order-constraints-with-transducers.md) $C_P$ with context-free memberships such that $C_P$ is satisfiable if and only if $P$ is a yes-instance. Here $\Sigma_1$ and $\Sigma_2$ are disjoint finite alphabets, $f,g:\Sigma_1^*\to\Sigma_2^*$ are homomorphisms and $\ell$ is a natural number written in unary; with $N=2^{2^\ell}$, a solution of $P$ is a word $w\in\Sigma_1^+$ with $f(w)=g(w)$ and $|f(w)|=N$, and $P$ is a yes-instance when it has one.

For $\ell=0$ the required common image length is two. Check this case separately by enumerating words of length at most four after dropping letters erased by both maps, and return a fixed satisfiable or unsatisfiable constraint accordingly. For $\ell\ge1$ the construction has variables $x_0,x_1,x_2,x_f,x_g$. For each $i\in\{1,\ldots,\ell\}$, an erasing transducer $T_i$ has an input automaton built, as described below, from the automaton $A_i$ of the [doubly exponential length construction](one-pda-and-small-dfas-enforce-doubly-exponential-length.md), and emits $\varepsilon$ on every transition. Its relational constraints are

$$
x_0\preceq T_i(x_1),\qquad x_0\preceq T_i(x_2)
\quad(1\leq i\leq\ell),
$$

and

$$
x_1\preceq x_f,\qquad x_f\preceq x_g,\qquad x_g\preceq x_2.
$$

Here each displayed relation has a singleton right-hand multiset, with the identity transducer understood in the last three. The dependency edges therefore run from $x_0$ to $x_1$ and $x_2$, and along $x_1\to x_f\to x_g\to x_2$, so the constraint is acyclic and uses no genuine shuffle.

*The tests on the endpoints.* Even an erasing transducer must have an accepting run on its input. So $T_i$ relates a word to $\varepsilon$ when its input automaton accepts the word, and to nothing otherwise, and $x_0\preceq T_i(x_j)$, for $j\in\{1,2\}$, holds exactly when that automaton accepts $x_j$ and $x_0=\varepsilon$. The membership of $x_0$ allows $\varepsilon$. The endpoint membership conditions, together with the erasing-transducer relations for every $1\le i\le\ell$, therefore enforce the simultaneous pushdown and finite-automaton tests on $x_1$ and on $x_2$. This combination fixes a doubly exponential length; the pushdown membership alone does not.

*What the tests fix.* Let $\#$ be a letter outside $\Sigma_1\cup\Sigma_2$, and let $\pi$ delete the letters used for counting: the four letters $0,1,\mathrm{inc},\mathrm{dec}$ of the length construction and a separator $\diamond$, all outside $\Sigma_1\cup\{\#\}\cup\Sigma_2$. The length construction fixes only the number of the other letters in a jointly accepted word. So the tests fix the lengths of the projections $\pi(x_1)$ and $\pi(x_2)$, not of the padded words themselves. The following arrangement of the blocks, with its lengths, is derived here and is not taken from the source. Take the automata $A,A_1,\ldots,A_\ell$ of the length construction for the alphabet $\Sigma_1\cup\{\#\}\cup\Sigma_2$. The membership of $x_1$, and that of $x_2$, is a pushdown automaton for the words $u_1\diamond u_2\diamond u_3$ with $u_1,u_2,u_3\in L(A)$, no letter of $\Sigma_2$ in $u_1$ or $u_2$, and no letter of $\Sigma_1\cup\{\#\}$ in $u_3$. The input automaton of $T_i$ accepts the words $u_1\diamond u_2\diamond u_3$ with $u_1,u_2,u_3\in L(A_i)$. A word passes all the tests exactly when it has this form, with the stated restriction on its letters, and each of its three blocks is jointly accepted by $A,A_1,\ldots,A_\ell$. So the projections of these words are exactly the words of

$$
(\Sigma_1\cup\{\#\})^{2N}\,\Sigma_2^{N}.
$$

In particular $\pi(x_1)$ and $\pi(x_2)$ have the same doubly exponential length $3N$, with exactly $N=2^{2^\ell}$ letters from the output alphabet $\Sigma_2$ of $P$.

*The encodings of the two images.* The other membership conditions place $x_f$ and $x_g$ in the padded languages encoding $f$ and $g$, which the source writes as $\{w\,\#^*f(w^r)\}$ and $\{w\,\#^*g(w^r)\}$ with $w^r$ the reversal of $w$. Here this means $\pi(x_f)=w\,\#^{a}f(w^r)$ and $\pi(x_g)=v\,\#^{b}g(v^r)$ for some $w,v\in\Sigma_1^+$ and $a,b\geq0$. A pushdown automaton of polynomial size tests this: it skips the counting letters, pushes $w$, and pops it letter by letter while it reads the images.

*Every satisfying assignment gives a solution.* Projection preserves subword order, so $\pi(x_1)\preceq\pi(x_f)\preceq\pi(x_g)\preceq\pi(x_2)$. The two ends have equal length, so the four projections are the same word, which lies in $(\Sigma_1\cup\{\#\})^{2N}\Sigma_2^{N}$. The alphabets $\Sigma_1$, $\{\#\}$ and $\Sigma_2$ are disjoint, so comparing the letters of $\Sigma_1$ gives $w=v$, and comparing those of $\Sigma_2$ gives $f(w^r)=g(w^r)$, of length $N$. Thus $w^r$ is a solution of $P$.

*Every solution gives a satisfying assignment.* Let $s\in\Sigma_1^+$ be a solution. Drop the letters that both maps erase, and call the result $s$ again; this changes neither image, and the word stays nonempty because $N>0$. Every remaining letter contributes at least one to $|f(s)|+|g(s)|=2N$, so $|s|\leq2N$. The word $s^r\,\#^{2N-|s|}f(s)$ lies in $(\Sigma_1\cup\{\#\})^{2N}\Sigma_2^{N}$, so it is $\pi(u)$ for a word $u$ that passes all the tests. Since $f(s)=g(s)$, the assignment $x_0=\varepsilon$, $x_1=x_f=x_g=x_2=u$ satisfies $C_P$.

So $C_P$ is satisfiable if and only if $P$ has a solution. The four projections agree in every satisfying assignment; the equivalence with $P$ concerns the existence of such an assignment. The construction takes polynomial time, because $\ell$ is written in unary and all the automata have polynomial size.

The displayed index range in Section 4.4 of both cited versions reads $1<i<\ell$ for the first two families. The same paragraph states that there are $2\ell+3$ relational constraints and that the multiplicities of $x_1$ and $x_2$ are $\ell$, and the proof uses $\bigcap_{i=1}^{\ell}L(A_i)$. The displayed chain also uses $x_2$ once on the right with the identity transducer, in addition to its $\ell$ erasing occurrences. The construction above uses the range $1\leq i\leq\ell$ required by the source's count and proof; the length construction needs all of $A_1,\ldots,A_\ell$ as well.

## Depends on

- [Acyclic subword-order constraints with rational transducers](acyclic-subword-order-constraints-with-transducers.md)
- [Doubly exponentially bounded PCP is 2NEXPTIME-complete](doubly-exponentially-bounded-pcp-is-2nexptime-complete.md)
- [A pushdown automaton and small finite automata enforce doubly exponential length](one-pda-and-small-dfas-enforce-doubly-exponential-length.md)

## Proof depends on

None.

## Sources

- C. Aiswarya, S. Mal and P. Saivasan, "Satisfiability of context-free string constraints with subword-ordering and transducers", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 5, 2024, doi:[10.4230/LIPIcs.STACS.2024.5](https://doi.org/10.4230/LIPIcs.STACS.2024.5): Sections 4.2–4.4, especially Claims 12–16 and the paragraph after Claim 16; full version arXiv:2401.07996v1, <https://arxiv.org/abs/2401.07996v1>, Section 4.4, Claim 19 and its proof.
