# Time charged by the preorder walk with an accumulator

Let $F$ be any [rooted forest](forest.md) with vertex labels in a type $\alpha$,
and let $a$ be any list of labels in $\alpha$. The time charged by the
[preorder walk with accumulator](preorder-walk-aux.md) $a$ equals the length
of the [preorder list](preorder.md) of $F$.

The count is one time unit per node of $F$, counting repeated labels separately
and excluding the entries of $a$. For the empty forest the charge is zero,
even when $a$ is nonempty.
