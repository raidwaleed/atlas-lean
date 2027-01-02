# One outer variable and two final witnesses for bounded polynomial positivity

Let $B\in\mathbb Z[b,c]$ and $W\in\mathbb Z[b,c,f]$ satisfy $W(b,c,f)\ge 0$
for all integers $b,c$ and every integer $f$ with $f<0$ or $f>B(b,c)$, and
$W(b,c,f)>0$ whenever moreover $b,c\ge 0$. Let $K\in\mathbb Z[u]$,
$U\in\mathbb Z[u]$, and $h\in\mathbb Z[u,x,y,z]$ be the computable
polynomials from the
[bounding-polynomial lemma](one-outer-variable-bounding-polynomial.md).

Then $U(u)\ge 0$ for all $u\in\mathbb N=\{0,1,\ldots\}$, and the following
two sentences are equivalent:

1. $\exists b,c\in\mathbb N\ \forall f\in\mathbb N:\ f\le B(b,c)\implies W(b,c,f)>0$.
2. $\exists u\in\mathbb N\ \forall x\in\mathbb N\cap[0,U(u)]$
   $\exists y,z\in\mathbb N:\ h(u,x,y,z)=0$.

The proof uses Cantor pairing $u=\frac12(b+c)(b+c+1)+b$ and division of $x$
by $K(u)$:

- For $(1)\Rightarrow(2)$, set $y_0=b+c$ and $u=\frac12 y_0(y_0+1)+b$. For any
  $x\in[0,U(u)]$, write $x=yK(u)+f$ with $0\le y\le u$ and $0\le f<K(u)$, so
  $\alpha=(f+1)(K(u)-f)\ge 1$. If $b'=u-\frac12 y(y+1)$ and $c'=y-b'$ are
  both nonnegative, injectivity of Cantor pairing gives $(b',c')=(b,c)$, so
  $W(b',c',f)\ge 1$ and the second factor vanishes for $z=\alpha W(b',c',f)-1$.
  Otherwise $(b'+1)(c'+1)\le 0$, so the first factor vanishes for
  $z=\alpha(1-(b'+1)(c'+1))-1\in\mathbb N$.
- For $(2)\Rightarrow(1)$, let $(b,c)\in\mathbb N^2$ be the unique pair with
  $y_0=b+c$ and $u=\frac12 y_0(y_0+1)+b$. Then $y_0\le u$ and
  $|b|,|c|\le u\le(u+1)^2$, so $B(b,c)<K(u)$. Given $f\in\mathbb N$ with
  $f\le B(b,c)$, set $x=y_0K(u)+f\le U(u)$ and pick $y,z\in\mathbb N$ with
  $h(u,x,y,z)=0$. If $y\ne y_0$, then $f'=x-yK(u)$ satisfies either $f'<0$
  (if $y>y_0$) or $y<y_0\le u$ and $f'\ge K(u)>B(b',c')$ (since
  $|b'|,|c'|\le(u+1)^2$ for $0\le y\le u$). In either case $\alpha\le 0$ and
  $W(b',c',f')\ge 0$, making both $\alpha(1-(b'+1)(c'+1))-1$ (when
  $b'<0$ or $c'<0$) and $\alpha W(b',c',f')-1$ strictly negative. Thus
  $y=y_0$ (or $(b',c')=(b,c)$) is forced, giving $W(b,c,f)>0$.

## Depends on

- [Bounded-universal Diophantine inputs over the natural numbers](bounded-universal-diophantine-inputs.md)
- [Computable bounding polynomial for the one-outer-variable encoding](one-outer-variable-bounding-polynomial.md)

## Proof depends on

- [Computable bounding polynomial for the one-outer-variable encoding](one-outer-variable-bounding-polynomial.md)

## Sources

- Yu. V. Matiyasevich, Arithmetical representations of enumerable sets with a
  small number of quantifiers, Zap. Nauchn. Sem. LOMI 32 (1972), 77--84
  (not read; unverified);
  [English translation](https://doi.org/10.1007/BF01084081),
  J. Soviet Math. 6 (1976), 410--416 (not read; unverified).
- The encoding and proof presented here are derived here.
