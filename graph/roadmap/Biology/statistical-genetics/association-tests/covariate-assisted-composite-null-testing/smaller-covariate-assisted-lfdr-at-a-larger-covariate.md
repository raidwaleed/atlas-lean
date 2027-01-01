# Example of a smaller covariate-assisted local FDR at a larger covariate

Take the weights $\xi_{000}=0.3$, $\xi_{001}=0.4$, $\xi_{110}=0.29$, $\xi_{111}=0.01$ and $\xi_{klr}=0$ for the other four $(k,l,r)\in\{0,1\}^3$, and the functions $f_{11}(u)=f_{21}(u)=f_{31}(u)=2(1-u)$. Then the [covariate-assisted local FDR](covariate-assisted-replicability-lfdr.md) at $p_1=p_2=0.05$ satisfies

$$0.4935<\mathrm{Lfdr}(0.05,\,0.05,\,0.01)<0.4945,\qquad 0.2265<\mathrm{Lfdr}(0.05,\,0.05,\,0.99)<0.2275.$$

See [Dependence of the covariate-assisted local FDR on the covariate](dependence-of-the-covariate-assisted-lfdr-on-the-covariate.md) for a condition on the weights under which it is non-decreasing in the covariate on $(0,1)$.

## Remarks

The weights are nonnegative with sum $1$, and $2(1-u)$ is a non-increasing probability density on $(0,1)$. The condition of the linked page fails here for $(k,l)=(0,0)$, since $\xi_{001}\xi_{110}=0.116$ and $\xi_{000}\xi_{111}=0.003$. This is not part of the formal statement.
