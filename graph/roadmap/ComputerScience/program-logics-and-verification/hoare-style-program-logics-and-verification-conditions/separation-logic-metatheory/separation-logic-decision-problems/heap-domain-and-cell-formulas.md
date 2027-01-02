# Separation-logic formulas for the domain of a heap and the value of a cell

Let $k\ge1$. Separation logic with $k$ record fields is interpreted over structures $(U,s,h)$ with a countable universe $U$, a store $s$ mapping variables to $U$ and a heap $h$, a finite partial map $U\rightharpoonup U^k$. The atom $x\mapsto(y_1,\dots,y_k)$ holds when $h$ is the single cell $s(x)\mapsto(s(y_1),\dots,s(y_k))$; $\varphi_1*\varphi_2$ holds when $h$ is the union of two heaps with disjoint domains, the first satisfying $\varphi_1$ and the second $\varphi_2$; and $\varphi_1-\!\!*\,\varphi_2$ holds when, for every heap $h'$ whose domain is disjoint from that of $h$ and which satisfies $\varphi_1$ with the same store, $h\cup h'$ satisfies $\varphi_2$. The formula $\top$ always holds and $\bot$ never.

For a variable $u$ put $\mathsf{dom}(u)=(u\mapsto(u,\dots,u))-\!\!*\,\bot$. For every structure $(U,s,h)$:

1. $(U,s,h)\models\mathsf{dom}(u)$ if and only if $s(u)$ is in the domain of $h$;
2. $(U,s,h)\models(x\mapsto(y_1,\dots,y_k))*\top$ if and only if $s(x)$ is in the domain of $h$ and $h(s(x))=(s(y_1),\dots,s(y_k))$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

The statement and its proof are derived here.
