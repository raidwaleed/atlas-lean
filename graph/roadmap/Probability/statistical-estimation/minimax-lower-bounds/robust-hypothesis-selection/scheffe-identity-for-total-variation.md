# Scheffé's identity for total variation on a finite set

Let $q_0$ and $q_1$ be probability distributions on a finite set $X$, let $A=\{x : q_1(x) < q_0(x)\}$ be their Scheffé set, and let $d_{TV}(q_0,q_1)=\max_{B\subseteq X}|q_0(B)-q_1(B)|$ be their [total variation distance](../../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md). Then

$$
d_{TV}(q_0,q_1)=q_0(A)-q_1(A).
$$

See [Robust Scheffé test between two distributions](robust-scheffe-test.md) for a test that compares the frequency of $A$ in a sample with $(q_0(A)+q_1(A))/2$.

## Remarks

If $q_0=q_1$, then $A=\varnothing$ and both sides are $0$. This is not part of the formal statement.

## Sources

- Luc Devroye and Gábor Lugosi, "Combinatorial Methods in Density Estimation", Springer, 2001.

## Related topics

- [Total variation is attained at a Hahn set](../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/total-variation-dist-eq-of-is-hahn-decom.md)
