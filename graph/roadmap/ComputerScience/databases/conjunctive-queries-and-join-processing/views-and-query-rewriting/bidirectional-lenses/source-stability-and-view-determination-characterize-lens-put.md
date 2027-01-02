# Source stability and view determination characterize lens puts

Let $S$ be a set of sources, $V$ a set of views and $p : S \to V \to S$ a total put function.
Fischer, Hu and Pacheco characterize when $p$ admits a well-behaved get:
there is at most one total $g : S \to V$ satisfying GetPut and PutGet (not read; unverified),

$$p(s,g(s))=s \quad (s\in S), \qquad g(p(s,v))=v \quad (s\in S,\ v\in V).$$

There is such a $g$ exactly when every $s \in S$ is fixed by some $v \in V$
(SourceStability) and $p(s,v)=p(t,w)$ implies $v=w$ for all $s,t \in S$ and
$v,w \in V$ (ViewDetermination). In that case, for each $s \in S$, $g(s)$
is the unique $v \in V$ with $p(s,v)=s$.

If $S$ is empty, the unique get is the empty function. If $S$ is nonempty
and $V$ is empty, SourceStability fails and there is no get.

## Proof sketch

Uniqueness: if $g_1$ and $g_2$ both satisfy GetPut and PutGet with $p$, then for
every $s \in S$, by GetPut for $g_2$ and PutGet for $g_1$,

$$g_1(s) = g_1(p(s,g_2(s))) = g_2(s).$$

Existence: assume SourceStability and ViewDetermination. By the first, each
$s \in S$ has some $v \in V$ with $p(s,v)=s$; by the second, this $v$ is unique.
Set $g(s)=v$. GetPut then holds by the definition of $g$. For PutGet, $g(p(s,v))$
is the view $w$ with $p(p(s,v),w)=p(s,v)$, and ViewDetermination gives $w=v$.

Conversely, if some $g$ satisfies GetPut and PutGet, then $p$ is source-stable
[by GetPut](lens-getput-implies-source-stability.md) and view-determining
[by PutGet](lens-putget-implies-view-determination.md).

## Remarks

The source's claims beyond the statement above.

- The get need not determine the put (Section 1, Example 1). For any sets $X$ and
  $Y$, reading the first entry of a pair, $g(x,y)=x$ (the paper's getFirst), and
  replacing it, $p((x,y),v)=(v,y)$ (its putFirst), make a well-behaved lens with
  sources $X \times Y$ and views $X$. When both entries are positive real numbers,
  the same $g$ is also well behaved together with another put,
  $q((x,y),v)=(v,\,v \cdot y/x)$ (its putScaled).
- Hence the get alone does not say which (very) well-behaved lens is meant: several
  puts may go with it (Section 1).

## Depends on

- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)
- [Source stability of a lens put](lens-put-source-stability.md)
- [View determination for a lens put](lens-put-view-determination.md)

## Proof depends on

- [GetPut implies source stability](lens-getput-implies-source-stability.md)
- [PutGet implies view determination](lens-putget-implies-view-determination.md)

## Sources

Source: [S. Fischer, Z. Hu and H. Pacheco, *A clear picture of lens laws (functional pearl)*, in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223 (Section 1, Example 1 (two puts for one get); Section 3 and Proposition 1; Section 4, Theorem 1 with proof)][fischer2015lenslaws].

[fischer2015lenslaws]: https://doi.org/10.1007/978-3-319-19797-5_10
