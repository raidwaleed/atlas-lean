# Direction of frequency change under maternal transmission

Let $F$ be the maternal-transmission map with $w_I,w_U>0$ and
$0\le\mu<1$. Write $A=(1-\mu)w_I$ and $B=w_I-w_U$. One generation takes
the female infection frequency $c$ to $F(c)$, which compares with $c$ as
follows.

- If $\mu>0$ and $A>w_U$, then $B>0$ and $c_*=(A-w_U)/B$ lies in $(0,1)$.
  The frequency increases, $F(c)>c$, for $0<c<c_*$ and decreases,
  $F(c)<c$, for $c_*<c\le 1$.
- If $\mu>0$ and $A\le w_U$, then $F(c)<c$ for every $0<c\le 1$. This
  includes $A=w_U$ and holds whether $B$ is positive, zero or negative.
- If $\mu=0$, then $F(c)>c$ for every $0<c<1$ when $w_I>w_U$, and
  $F(c)<c$ for every $0<c<1$ when $w_I<w_U$. When $w_I=w_U$, the map $F$
  is the identity on $[0,1]$.

## Depends on

- [Female infection frequency under maternal transmission](maternal-transmission-map.md)

## Proof depends on

- [Frequency bounds and endpoints under maternal transmission](maternal-transmission-bounds.md)
- [Fixed points and frequency change under maternal transmission](maternal-transmission-fixed-points.md), for the change formula

## Sources

- [Female infection frequency under maternal transmission](maternal-transmission-map.md)
  defines the update rule. The direction of the change is derived here.
