# The three-quarters bound for count profiles

Let $x$, $y$ and $z$ be three count profiles on a finite set $I$ of features, with nonnegative integer entries. If $\sum_{i \in I} \min(x_i, y_i, z_i) = 0$, then their [three-way Czekanowski index](czekanowski.md)

$$C_3(x, y, z) = \frac{\tfrac32 \sum_{i \in I} \big(\min(x_i, y_i) + \min(x_i, z_i) + \min(y_i, z_i) - \min(x_i, y_i, z_i)\big)}{\sum_{i \in I} (x_i + y_i + z_i)},$$

read as $0$ when all counts are zero, satisfies $C_3(x, y, z) \le \tfrac34$.

In particular, an index above $\tfrac34$ requires a feature that is present in all three profiles.

## Proof sketch

If all counts are zero, the index is $0$. Otherwise apply [Overlap at one feature](min-add-min-sub-min-le.md) to the counts of one feature $i$ three times, with each of $x_i$, $y_i$ and $z_i$ in the role of $a$, and add the three inequalities. The numbers $\min(x_i, y_i, z_i)$ are nonnegative with sum $0$, so each of them is $0$, and this gives

$$2 \big(\min(x_i, y_i) + \min(x_i, z_i) + \min(y_i, z_i)\big) \le x_i + y_i + z_i.$$

Sum over $i$, divide by $\sum_i (x_i + y_i + z_i) > 0$ and multiply by $\tfrac34$.

## Sources

- D. A. Weighill and D. A. Jacobson, "3-way networks: application of hypergraphs for modelling increased complexity in comparative genomics", *PLOS Computational Biology* 11 (2015), e1004079, Theorem 2. <https://doi.org/10.1371/journal.pcbi.1004079> (PMC4376783)
