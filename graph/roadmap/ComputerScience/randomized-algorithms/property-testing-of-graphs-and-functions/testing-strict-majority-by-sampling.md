# Testing strict majority by sampling

Let $L$ be the set of binary strings in which ones form a strict majority. There is a constant $C > 0$ such that for every $0 < \varepsilon \le 1$ there are a sample count $m$ with $1 \le m \le C/\varepsilon^2$ and an integer cutoff $0 \le t \le m$, both independent of the input length, with $t < k$ equivalent to $k/m > 1/2 - \varepsilon/2$ for every integer $0 \le k \le m$. The tester reads $m$ positions of the input drawn independently and uniformly with replacement, and accepts when more than $t$ of the bits read are ones. For every input $x$ of nonzero length $n \ge 4/\varepsilon$, it accepts with probability at least $2/3$ if $x \in L$, and with probability at most $1/3$ if the Hamming distance from $x$ to every string of $L$ is greater than $\varepsilon n$.

In the direct-access cost model, with an ideal uniform-address sampling primitive and $m, t$ precomputed for fixed $\varepsilon$, a run charges five steps per sample (a uniform draw, a direct bit read, a branch, a counter addition and loop control) and one final integer comparison, so exactly $5m + 1$ steps, and its answer agrees with the tester for every input and seed. Charging each step $\lfloor \log_2 n \rfloor + \lfloor \log_2 (m+1) \rfloor + 4$ bit operations, there is a constant $K > 0$, chosen before the input length, such that the total charge is at most $K(\lfloor \log_2 n \rfloor + 1)$ for every such input and seed.

## Proof sketch

Members have density above $1/2$, a margin of $\varepsilon/2$ above the threshold. A string $\varepsilon$-far from $L$ has at most $\lfloor |x|/2 \rfloor - \lfloor \varepsilon|x| \rfloor$ ones (otherwise changing at most $\varepsilon|x|$ zeros to ones reaches a strict majority), so its density is at most $1/2 - \varepsilon + 1/|x| \le 1/2 - 3\varepsilon/4$ when $|x| \ge 4/\varepsilon$, a margin of $\varepsilon/4$ below the threshold. Hoeffding's inequality separates the two cases with $O(1/\varepsilon^2)$ samples.

## Sources

- O. Goldreich, "Computational Complexity: A Conceptual Perspective", Cambridge University Press, 2008.
- O. Goldreich, "Introduction to Property Testing", Cambridge University Press, 2017.
