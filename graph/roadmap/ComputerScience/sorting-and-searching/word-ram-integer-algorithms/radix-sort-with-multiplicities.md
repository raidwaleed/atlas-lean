# Radix sorting with multiplicity extraction in linear time

Fix a natural number $\kappa$. There is a deterministic word-RAM program that, given $n$ natural numbers each below $(n+2)^\kappa$, outputs their run-length multiplicity encoding using $O_\kappa(n + 1)$ instructions at every word size $w \ge c_\kappa \log_2 (n+2)$ and with every memory of $S$ cells, $C_\kappa (n + 1) \le S \le 2^w$, where $c_\kappa$ and $C_\kappa$ depend only on $\kappa$.

## Proof sketch

Sort stably by least significant digit first in base $\Theta(n)$ (counting sort per digit, $O(\kappa)$ passes), then one left-to-right scan over the sorted array emits each maximal run of equal keys with its length.

## Sources

- T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, "Introduction to Algorithms", 3rd ed., MIT Press, 2009.
- D. E. Knuth, "The Art of Computer Programming, Volume 3: Sorting and Searching", 2nd ed., Addison-Wesley, 1998.
