# The standard interpretation of PCF with the parallel conditional

Let $M$ be a term of type $\sigma$ of [PCF with the parallel conditional](../pcf-with-the-parallel-conditional.md), and let $x_1, \dots, x_n$ be variables of types $\tau_1, \dots, \tau_n$, among them all the free variables of $M$. An *environment* $\rho$ gives each $x_i$ a value $\rho(x_i)$ in the [domain](standard-model-domains.md) $D_{\tau_i}$. Environments are ordered componentwise. The denotation $\mathcal{A}_{PA}[\![M]\!]$ of $M$ in the standard model is the [ω-Scott-continuous map](../../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/omega-scott-continuous.md) from environments to $D_\sigma$ defined by recursion on $M$ as follows, where $\rho[d/x]$ gives $x$ the value $d$ and every other variable its value in $\rho$:

- $\mathcal{A}_{PA}[\![x]\!](\rho) = \rho(x)$;
- $\mathcal{A}_{PA}[\![\lambda x.\,M]\!](\rho)(d) = \mathcal{A}_{PA}[\![M]\!](\rho[d/x])$;
- $\mathcal{A}_{PA}[\![M\,N]\!](\rho) = \mathcal{A}_{PA}[\![M]\!](\rho)\bigl(\mathcal{A}_{PA}[\![N]\!](\rho)\bigr)$;
- the constants $\mathit{tt}$, $\mathit{ff}$ and $k_n$ denote the truth values $\mathit{tt}$ and $\mathit{ff}$ and the number $n$;
- $(+1)$ denotes the function with $\bot \mapsto \bot$ and $n \mapsto n + 1$;
- $(-1)$ denotes the function with $\bot \mapsto \bot$, $0 \mapsto \bot$ and $n + 1 \mapsto n$;
- $Z$ denotes the function with $\bot \mapsto \bot$, $0 \mapsto \mathit{tt}$ and $n + 1 \mapsto \mathit{ff}$;
- $\supset_\sigma$ denotes the function that sends $p$, $x$ and $y$ to $x$ if $p = \mathit{tt}$, to $y$ if $p = \mathit{ff}$ and to $\bot$ if $p = \bot$;
- $:\supset_\sigma$ denotes the [parallel conditional](parallel-conditional-function.md) on $D_\sigma$;
- $Y_\sigma$ denotes the [least-fixed-point operator](../../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/lfp-hom.md), which sends each $f \in D_{\sigma \to \sigma}$ to its [least fixed point](../../../../Order/fixed-points-domain-theory/scott-continuous-maps-and-least-fixed-points/lfp.md).

A constant denotes the same element in every environment. A closed term $M$ needs no variables ($n = 0$). Then there is exactly one environment, and the denotation of $M$ is identified with its value there, an element of $D_\sigma$.

## Sources

- G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer Science* 5(3):223–255, 1977: Section 2 (the standard model) and Section 4, pages 236–237 ($\mathcal{A}_{PA}$).
