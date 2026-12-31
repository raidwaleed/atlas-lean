# The CRC frame parser accepts exactly the well-formed frames

Run the [fixed-length frame parser](parser.md) for a monic $g$ over $\mathbb F_2$ of degree $r \ge 1$ and payload length $l$,
with the low $r$ coefficients of $g$ as feedback taps, on a finite token sequence, starting in $\mathsf{Idle}$.

A *well-formed frame* is a block $\mathsf{Start}$, $\mathsf{Bit}(w_0), \dots, \mathsf{Bit}(w_{l+r-1})$, $\mathsf{End}$ of $l + r + 2$ consecutive tokens whose [body polynomial](../cyclic-redundancy-checks/message-poly.md) $\sum_j w_j X^{l+r-1-j}$ is divisible by $g$. The payloads that the parser accepts, in output order, are the words $w_0 \dots w_{l-1}$ of the well-formed frames, one for each position at which such a block begins, in increasing order of position. It accepts at no other time; in particular a frame still open at the end of the input gives no payload.

The parser also has the following steps:

- in $\mathsf{Idle}$, a $\mathsf{Bit}$ or $\mathsf{End}$ outputs $\mathsf{reject}$ and leaves the parser in $\mathsf{Idle}$;
- in an open frame, an $\mathsf{End}$ after fewer than $l + r$ body bits, or a further body bit after $l + r$ of them, outputs $\mathsf{reject}$ and returns to $\mathsf{Idle}$;
- in an open frame, a $\mathsf{Start}$ outputs $\mathsf{reject}$ and opens a new frame with count $0$, zero register and empty body.

## Proof sketch

Induct on the remaining token list $s$, treating $\mathsf{Idle}$ and each open state reached by reading $\mathsf{Start}$ followed by a bit string $b$ with $|b| \le l + r$. In such a state the count is $|b|$ and the register holds the remainder of the body polynomial modulo $g$. The accepted payloads on $s$ are those of the well-formed frames in $\mathsf{Start}, b, s$, with $b$ written as $\mathsf{Bit}$ tokens.

## Sources

- A. S. Tanenbaum and D. J. Wetherall, *Computer Networks*, 5th edition, Pearson, 2011, Chapter 3 (framing and cyclic redundancy checks) (not read; unverified).
- W. W. Peterson and D. T. Brown, "Cyclic codes for error detection", *Proceedings of the IRE* 49(1):228–235, 1961 (not read; unverified).
