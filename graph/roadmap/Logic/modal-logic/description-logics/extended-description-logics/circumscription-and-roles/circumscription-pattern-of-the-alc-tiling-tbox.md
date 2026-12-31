# The circumscription pattern of the ALC tiling TBox

Let $P=(T,H,V)$ be a quadrant tiling instance, and take the role names $x,y$ and the concept names $A_t$ for $t\in T$, $N$, $B$ and $D$ of [The ALC tiling TBox for role-minimizing circumscription](alc-tiling-tbox-for-role-minimizing-circumscription.md). The [circumscription pattern](../circumscribed-description-logic-knowledge-bases.md) of this TBox is

$$
CP_P=(\varnothing,M,\varnothing,\{B,D\}),\qquad M=\{x,y,N\}\cup\{A_t\mid t\in T\}.
$$

It minimizes the names in $M$, fixes no name and lets $B$ and $D$ vary, and its priority order on $M$ is empty. A pattern with empty priority order is called parallel.

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §6.2, the circumscription pattern stated before Lemma 27, p. 751.
