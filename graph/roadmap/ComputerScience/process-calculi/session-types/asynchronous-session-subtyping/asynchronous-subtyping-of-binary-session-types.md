# Asynchronous subtyping of binary session types

**Session types.** Over a set $L$ of labels, binary session types are given by

$$
T ::= \oplus\{l_i : T_i\}_{i \in I} \mid \&\{l_i : T_i\}_{i \in I} \mid \mu \mathbf{t}.T \mid \mathbf{t} \mid \mathbf{end},
$$

with output selection $\oplus$, input branching $\&$, recursion $\mu \mathbf{t}.T$ with recursion variable $\mathbf{t}$, and termination $\mathbf{end}$. Each selection and each branching is a finite list of labelled continuations, possibly empty, whose labels are pairwise distinct. Types are finite terms up to renaming of bound variables, substitution avoids capture, and a type may have free variables and unguarded recursion, as in $\mu \mathbf{t}.\mathbf{t}$.

**Unfolding.** $\mathrm{unfold}^0(T) = T$; $\mathrm{unfold}^1$ replaces $\mu \mathbf{t}.T$ by $T\{\mu \mathbf{t}.T / \mathbf{t}\}$ and acts componentwise on $\oplus$ and $\&$, leaving $\mathbf{t}$ and $\mathbf{end}$ unchanged; $\mathrm{unfold}^n(T) = \mathrm{unfold}^1(\mathrm{unfold}^{n-1}(T))$.

**Input contexts.** An input context is a session type with holes, $\mathcal{A} ::= [\,]^n \mid \&\{l_i : \mathcal{A}_i\}_{i \in I}$ with $n \ge 1$; the labels of each $\&$ are again pairwise distinct. It is well formed if for some $m \ge 1$ it contains exactly one hole $[\,]^k$ for each $k$ with $1 \le k \le m$, and no other hole. For well-formed $\mathcal{A}$ with holes $1, \dots, m$, $\mathcal{A}[T_k]^{k \in \{1, \dots, m\}}$ is the type obtained by filling hole $k$ with $T_k$.

**Subtyping.** A relation $\mathcal{R}$ on session types is a subtyping relation if $(T, S) \in \mathcal{R}$ implies:

1. if $T = \mathbf{end}$, then $\mathrm{unfold}^n(S) = \mathbf{end}$ for some $n \ge 0$;
2. if $T = \oplus\{l_i : T_i\}_{i \in I}$, then there are $n \ge 0$ and a well-formed input context $\mathcal{A}$ with holes $1, \dots, m$ such that $\mathrm{unfold}^n(S) = \mathcal{A}[\oplus\{l_j : S_{kj}\}_{j \in J_k}]^{k \in \{1, \dots, m\}}$, $I \subseteq J_k$ for every $k$, and $(T_i, \mathcal{A}[S_{ki}]^{k \in \{1, \dots, m\}}) \in \mathcal{R}$ for every $i \in I$;
3. if $T = \&\{l_i : T_i\}_{i \in I}$, then $\mathrm{unfold}^n(S) = \&\{l_j : S_j\}_{j \in J}$ for some $n \ge 0$ with $J \subseteq I$ and $(T_j, S_j) \in \mathcal{R}$ for every $j \in J$;
4. if $T = \mu \mathbf{t}.T'$, then $(T'\{T / \mathbf{t}\}, S) \in \mathcal{R}$.

Index sets are compared through labels: $I \subseteq J_k$ means that every label $l_i$ with $i \in I$ is a label of the selection in hole $k$, and $S_{ki}$ is the continuation of $l_i$ there; $J \subseteq I$ and $T_j$ in clause 3 are read in the same way. No clause restricts a pair $(T, S)$ in which $T$ is a recursion variable.

$T$ is an asynchronous subtype of $S$, written $T \le S$, if $(T, S) \in \mathcal{R}$ for some subtyping relation $\mathcal{R}$.

See [Asynchronous subtyping is the largest subtyping relation on binary session types](asynchronous-subtyping-is-the-largest-subtyping-relation.md) for the relation $\le$ as a whole.

## Remarks

By clause 2 a subtype may anticipate an output that the supertype performs only after some inputs. This models asynchronous communication, in which outputs are buffered. This is not part of the formal statement.

For labels $l$, $l_1$, $l_2$ with $l_1 \ne l_2$ and session types $T_1$, $T_2$, the type $\oplus\{l : \&\{l_1 : T_1, l_2 : T_2\}\}$ is an asynchronous subtype of $\&\{l_1 : \oplus\{l : T_1\}, l_2 : \oplus\{l : T_2\}\}$; clause 2 is met with $n = 0$ and the input context $\&\{l_1 : [\,]^1, l_2 : [\,]^2\}$. This is not part of the formal statement.

Outputs are covariant ($I \subseteq J_k$ in clause 2) and inputs contravariant ($J \subseteq I$ in clause 3). Requiring $\mathcal{A} = [\,]^1$ in clause 2 forbids the anticipation of outputs. On closed types in which every recursion is guarded, the resulting clauses give synchronous subtyping in the style of Gay and Hole. The relation follows Mostrous and Yoshida, with input contexts as in Chen, Dezani-Ciancaglini and Yoshida (PPDP 2014). This is not part of the formal statement.

## Sources

- Mario Bravetti, Marco Carbone and Gianluigi Zavattaro, "Undecidability of asynchronous session subtyping", *Information and Computation* 256, 300–320, 2017, <https://doi.org/10.1016/j.ic.2017.07.010>; read as arXiv:1611.05026v3, <https://arxiv.org/abs/1611.05026v3>: Definitions 2.1 (session types), 2.2 ($n$-unfolding), 2.3 (input context) and 2.4 (asynchronous subtyping) of that version.
