# Entry formula for the powers of $Q_p$

For natural numbers $p$ and $n$ and indices
$a, b \in \{0, 1, \dots, 2p\}$, the value is the integer $A_p(n + 1 - b)$ if $a = 0$, the integer
$B_p(n - p + 1 + a - b)$ if $1 \le a \le p - 1$, and the integer $-A_p(n - 2p + a - b)$ otherwise,
where $A_p$ and $B_p$ are the two-sided auxiliary sequences of the generalized Leonardo
$p$-numbers.

This is the formula of Theorem 9 of the source for the $(a, b)$ entry of $Q_p^n$, where $p \ge 2$
and $Q_p$ is the $(2p+1) \times (2p+1)$ companion matrix of the source, with two corrections to the printed display. In that display the indices along the first two printed $B_p$ rows run in the wrong direction after the first column, and the $A_p$ entries in rows $p$ through $2p$ lack the minus sign after the second column (not read; unverified). For example, at $p=2$ and $n=0$ the printed bottom-right entry is $A_2(-4)=-1$, while the identity matrix has entry $1$.
