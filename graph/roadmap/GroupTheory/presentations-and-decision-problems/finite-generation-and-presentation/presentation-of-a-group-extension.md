# Presentation of a group extension

Let $1 \to N \to E \to G \to 1$ be an exact sequence of
groups, and regard $N$ as a subgroup of $E$. Let $N$ be presented on generators $x_i$ and $G$ on
generators $y_j$, and choose for each $j$ an element $t_j \in E$ that maps to $y_j$. If $s$ is a
relator of $G$, then $s(t) \in N$; choose a word $w_s$ with $w_s(x) = s(t)$. Choose also words
$u_{ij}$ with $u_{ij}(x) = t_j x_i t_j^{-1}$. Then $E$ is presented on the generators $x_i$ and
$y_j$, where $y_j$ now stands for $t_j$, by the relators

* $r(x)$ for each relator $r$ of $N$,
* $s(y) w_s(x)^{-1}$ for each relator $s$ of $G$,
* $y_j x_i y_j^{-1} u_{ij}(x)^{-1}$ for all $i$ and $j$.

There may be infinitely many generators and relators. No relators are needed for the conjugates
$t_j^{-1} x_i t_j$.

See also D. L. Johnson, Presentations of Groups, London Mathematical Society Student Texts 15,
Cambridge University Press (1997) (not read; unverified). This formalization makes no claim of
independence or priority.
