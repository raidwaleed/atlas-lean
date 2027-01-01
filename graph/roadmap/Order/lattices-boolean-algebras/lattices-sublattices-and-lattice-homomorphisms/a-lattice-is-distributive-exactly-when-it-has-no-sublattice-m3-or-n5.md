# A lattice is distributive exactly when it has no sublattice $M_3$ or $N_5$

Let $M_3$ be
the five-element lattice $\{0, a, b, c, 1\}$ in which $a$, $b$, $c$ are pairwise incomparable, with
$x \wedge y = 0$ and $x \vee y = 1$ for any two distinct $x, y \in \{a, b, c\}$, and let $N_5$ be
the five-element lattice $\{0, a, b, c, 1\}$ with $0 < a < b < 1$ and $0 < c < 1$, where $c$ is
incomparable to $a$ and to $b$, and $a \wedge c = b \wedge c = 0$ and $a \vee c = b \vee c = 1$.
A lattice $K$ embeds into a lattice $L$ when some injective map $K \to L$ preserves binary joins and
meets; such an image is a sublattice of $L$ isomorphic to $K$. For every lattice $L$:

1. $x \wedge (y \vee z) \ne (x \wedge y) \vee (x \wedge z)$ for some $x, y, z \in L$ if and only if
   $M_3$ or $N_5$ embeds into $L$;
2. $x \vee (y \wedge z) \ne (x \vee y) \wedge (x \vee z)$ for some $x, y, z \in L$ if and only if
   $M_3$ or $N_5$ embeds into $L$;
3. $L$ is not modular, that is, $(x \vee y) \wedge z \not\le x \vee (y \wedge z)$ for some
   $x, y, z \in L$ with $x \le z$, if and only if $N_5$ embeds into $L$.

## Proof sketch

*Neither $M_3$ nor $N_5$ is distributive.* In both, $a \vee (b \wedge c) = a \vee 0 = a$, while $(a \vee b) \wedge (a \vee c) = 1 \wedge 1 = 1$ in $M_3$ and $= b \wedge 1 = b$ in $N_5$. In $N_5$, also $a \le b$ but $a \vee (b \wedge c) = a \ne b = b \wedge (a \vee c)$, so $N_5$ is not modular. A sublattice has the operations of $L$, so a lattice with a sublattice isomorphic to $M_3$ or $N_5$ is not distributive, and one with a sublattice isomorphic to $N_5$ is not modular.

*A nonmodular lattice contains $N_5$.* In every lattice $x \le y$ implies $x \vee (y \wedge z) \le y \wedge (x \vee z)$. Suppose that $a \le b$ but $a_1 = a \vee (b \wedge c) < b_1 = b \wedge (a \vee c)$. Then $c \wedge b_1 = c \wedge b$ and $c \vee a_1 = c \vee a$. As $c \wedge b \le a_1 \le b_1$, also $c \wedge a_1 = c \wedge b$, and dually $c \vee b_1 = c \vee a$. The element $c$ is comparable to neither $a_1$ nor $b_1$. If $c \le b_1$, then $c = c \wedge b_1 = c \wedge b \le a_1$, so $c \vee a_1 = a_1$, against $c \vee a_1 = c \vee a \ge b_1 > a_1$. If $c \ge a_1$, then $c = c \vee a_1 = c \vee a \ge b_1$, so $c \wedge b_1 = b_1$, against $c \wedge b_1 = c \wedge b \le a_1 < b_1$. The cases $c \le a_1$ and $c \ge b_1$ reduce to these. Hence $c \wedge b \ne a_1$ and $c \vee a \ne b_1$, and the five elements $c \wedge b < a_1 < b_1 < c \vee a$ and $c$ are distinct, with $c \wedge a_1 = c \wedge b_1 = c \wedge b$ and $c \vee a_1 = c \vee b_1 = c \vee a$: a copy of $N_5$.

*A modular nondistributive lattice contains $M_3$.* Let $L$ be [modular](../ideals-galois-connections-and-modular-lattices/modularity-of-a-lattice/modular-lattice.md) and not distributive. Every lattice satisfies $(a \wedge b) \vee (a \wedge c) \le a \wedge (b \vee c)$, so there are $a, b, c$ with $(a \wedge b) \vee (a \wedge c) < a \wedge (b \vee c)$. Put

$$d = (a \wedge b) \vee (a \wedge c) \vee (b \wedge c), \qquad e = (a \vee b) \wedge (a \vee c) \wedge (b \vee c),$$

$$a_1 = (a \wedge e) \vee d, \qquad b_1 = (b \wedge e) \vee d, \qquad c_1 = (c \wedge e) \vee d.$$

Then $d \le a_1, b_1, c_1 \le e$. Also $a \wedge e = a \wedge (b \vee c)$ and, by modularity, $a \wedge d = (a \wedge b) \vee (a \wedge c)$, so $d < e$. Using modularity at each step marked (M),

$$\begin{aligned} a_1 \wedge b_1 &= ((a \wedge e) \vee d) \wedge ((b \wedge e) \vee d) = ((a \wedge e) \wedge ((b \wedge e) \vee d)) \vee d && \text{(M)} \\ &= ((a \wedge e) \wedge ((b \vee d) \wedge e)) \vee d = ((a \wedge e) \wedge (b \vee d)) \vee d && \text{(M)} \\ &= (a \wedge (b \vee c) \wedge (b \vee (a \wedge c))) \vee d = (a \wedge (b \vee ((b \vee c) \wedge (a \wedge c)))) \vee d && \text{(M)} \\ &= (a \wedge (b \vee (a \wedge c))) \vee d = (a \wedge c) \vee (b \wedge a) \vee d = d, && \text{(M)} \end{aligned}$$

and in the same way the meet of any two of $a_1, b_1, c_1$ is $d$ and, dually, their join is $e$. As $d < e$, the five elements $d, a_1, b_1, c_1, e$ are distinct, and they form a copy of $M_3$.

*Conclusion.* If $L$ is not distributive and contains no copy of $N_5$, it is modular by the second step and contains $M_3$ by the third.

## Sources

- Stanley Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Millennium Edition, online version of 2000 (the authors' pre-2012 PDF), Chapter I. In §2, Definitions 2.1, 2.4 and 2.5 (pp. 10–11) describe isomorphisms, sublattices and embeddings. In §3, Definition 3.1 and Theorem 3.2 (p. 12) give the two equivalent distributive laws. Definition 3.3 and the discussion following it (p. 13) give the modular law $x \le y \Rightarrow x \vee (y \wedge z) = y \wedge (x \vee z)$ and its inequality form. Figure 5 (p. 13) labels the diamond $M_5$ rather than $M_3$. For nonempty lattices (§1, Definition 1.1, p. 5), Theorem 3.6 (Birkhoff, pp. 14–16) gives items 1 and 2, and Theorem 3.5 (Dedekind, p. 14) gives item 3. The Lean theorem also covers the empty lattice. <https://www.math.uwaterloo.ca/~snburris/htdocs/UALG/univ-algebra.pdf>
- Stanley Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Graduate Texts in Mathematics 78, Springer-Verlag, 1981, Chapter I, §3, Theorems 3.5 and 3.6 (not read; unverified).
