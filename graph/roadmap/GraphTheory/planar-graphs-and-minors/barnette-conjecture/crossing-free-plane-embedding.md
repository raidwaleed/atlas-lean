# Crossing-free plane embedding and planar graphs

Let $G$ be a simple graph with vertex set $V$. A **crossing-free plane embedding** of $G$ consists of

- an injective map $p\colon V\to\mathbb R^2$, the positions of the vertices, and
- for every ordered pair $(v,w)$ of adjacent vertices, a continuous path $a_{v,w}\colon[0,1]\to\mathbb R^2$ from $p(v)$ to $p(w)$ that is injective as a map on $[0,1]$,

such that:

1. opposite orientations of an edge are reversals of each other: $a_{w,v}(t)=a_{v,w}(1-t)$ for every $t\in[0,1]$;
2. an arc meets a vertex position only at its own ends: if $a_{v,w}(t)=p(z)$, then either $t=0$ and $z=v$, or $t=1$ and $z=w$;
3. the interiors of distinct edges are disjoint: if $a_{v,w}(t)=a_{x,y}(s)$ with $t,s\in(0,1)$, then $(v,w)=(x,y)$ or $(v,w)=(y,x)$.

The graph $G$ is **planar** when it has a crossing-free plane embedding.

## Sources

- OpenAI's formal statement of Barnette's conjecture is credited for defining planarity by the existence of such an embedding (not read; unverified).
