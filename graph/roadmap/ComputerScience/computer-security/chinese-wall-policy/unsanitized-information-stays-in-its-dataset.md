# Flow of unsanitized information under the Chinese Wall $*$-property

In the [Chinese Wall model](chinese-wall-model.md), let the sets of subjects and objects be arbitrary, possibly empty or infinite. Each object $o_c$ has a conflict of interest class $x_c$ and a company dataset $y_c$, and objects of the same company dataset belong to the same class. Fix a company dataset $y_o$ and a class $x_o$ such that, for every object $o_c$, $y_c = y_o$ if and only if $x_c = x_o$. The information in $o_c$ is sanitized when $y_c = y_o$, and unsanitized otherwise. An access matrix is any Boolean matrix indexed by subjects and objects; it need not be reachable from the matrix that is false everywhere.

Say that information may flow in one step from $o_c$ to $o_d$ when there are an access matrix $N$ and a subject $s_u$ such that

- $s_u$ may write to $o_d$ in $N$ under the [$*$-property](sanitized-information-and-the-chinese-wall-star-property.md);
- the request by $s_u$ for $o_d$, whether it is granted or denied, leads from $N$ to a matrix $N'$ in which $N'(u, c)$ and $N'(u, d)$ are true.

If information may flow from $o_a$ to $o_b$ along a chain of zero or more such steps, then $y_a = y_b$ or $y_a = y_o$. So along such chains unsanitized information stays in its own company dataset.

## Remarks

See [A Chinese Wall write needs every readable object in the same dataset or sanitized](company-eq-or-sanitized-of-write-permitt.md) for the case of one step.

Sanitized information may flow freely, if there is at least one subject $s_u$: from an object $o_a$ with $y_a = y_o$, information may flow in one step to every object $o_b$. Take the matrix $N$ whose only true entry is $N(u, a)$. The request by $s_u$ for $o_b$ is granted, since $y_b = y_a$ if $o_b$ is sanitized, and $x_b \ne x_o = x_a$ if it is not. Afterwards $s_u$ can read $o_a$ and $o_b$ only, and the $*$-property allows the write. This is not part of the formal statement.

Theorem 4 of Brewer and Nash is about another notion of flow. There the possible flows are the reflexive transitive closure of the relation that holds between two objects when some subject can read both, minus the pairs $(o_a, o_b)$ that the $*$-property excludes, those with $y_a \ne y_b$ and $y_a \ne y_o$. For the flows that remain, the conclusion holds by definition. This is not part of the formal statement.

## Sources

- D. F. C. Brewer and M. J. Nash, "The Chinese Wall security policy", *Proceedings of the 1989 IEEE Symposium on Security and Privacy*, pp. 206–214, copy at <https://cgi.cse.unsw.edu.au/~meyden/3441/brewernash.pdf>: Annex A, Theorem 4 and its proof, p. 213.
