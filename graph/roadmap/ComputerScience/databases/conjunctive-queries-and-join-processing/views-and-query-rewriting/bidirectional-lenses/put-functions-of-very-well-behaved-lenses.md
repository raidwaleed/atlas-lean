# Put functions of very well-behaved lenses

Let $S$ be a set of sources, $V$ a set of views and $p : S \to V \to S$ a total put function.
Fischer, Hu and Pacheco characterize the put functions of very well-behaved
lenses by adding PutPut to either of the two equivalent criteria below (not read; unverified).

Specifically, there is a total $g : S \to V$ with $p(s,g(s))=s$ for each
$s \in S$, $g(p(s,v))=v$ for all $s \in S$ and $v \in V$, and

$$p(p(s,v),w)=p(s,w) \quad (s\in S,\ v,w\in V)$$

if and only if $p$ satisfies the displayed PutPut law and either of the
following equivalent conditions:

1. Each source is fixed by some view (SourceStability), and equal output
   sources imply equal input views (ViewDetermination).
2. Every source is the output of some update (PutSurjectivity), the map
   $v \mapsto p(s,v)$ is injective for each $s \in S$ (PutInjectivity), and
   $p(p(s,v),v)=p(s,v)$ for all $s \in S$ and $v \in V$ (PutTwice).

No nonemptiness assumption is made on $S$ or $V$.

## Proof sketch

PutPut mentions only $p$. A very well-behaved lens is well behaved, so its put
satisfies condition 1
([source stability and view determination characterize lens puts](source-stability-and-view-determination-characterize-lens-put.md)).
Under condition 1, the same result gives a $g$ with which $p$ is well behaved, and
PutPut makes this lens very well behaved. Conditions 1 and 2 are
[equivalent](equivalent-criteria-for-well-behaved-lens-put.md), and PutPut is added
to both.

## Remarks

The source's claims beyond the statement above.

- Under PutPut, the outcome of an update never depends on the update before it.
  PutTwice asks for this only when both use the same view, so it is the weaker law
  (Section 3). In the paper's putChanges, a source $(x,c)$ consists of a value $x$ and
  a counter $c$, the views are values, and $p((x,c),v)$ is $(v,c)$ if $x=v$ and
  $(v,c+1)$ otherwise. The first entry is always the latest view, and the second goes
  up whenever the value really changes; in this way one could record how many times a
  picture was resized. PutTwice holds for this $p$, but PutPut fails as soon as there
  are two different values.
- With the get $g(x,c)=x$, this $p$ still makes a well-behaved lens. But no get makes
  it very well behaved, because PutPut fails whatever the get is (Section 3).

## Depends on

- [Well-behaved and very well-behaved lenses](well-behaved-and-very-well-behaved-lenses.md)
- [Source stability of a lens put](lens-put-source-stability.md)
- [View determination for a lens put](lens-put-view-determination.md)
- [Surjectivity of a lens put](lens-put-surjectivity.md)
- [Injectivity of a lens put in the view](lens-put-injectivity.md)
- [PutTwice law for lenses](lens-put-twice.md)

## Proof depends on

- [Source stability and view determination characterize lens puts](source-stability-and-view-determination-characterize-lens-put.md)
- [Equivalent criteria for a well-behaved lens put](equivalent-criteria-for-well-behaved-lens-put.md)

## Sources

Source: [S. Fischer, Z. Hu and H. Pacheco, *A clear picture of lens laws (functional pearl)*, in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223 (Section 3 (the putChanges example); Section 5, Theorem 2 with proof and the remark after it adding PutPut)][fischer2015lenslaws].

[fischer2015lenslaws]: https://doi.org/10.1007/978-3-319-19797-5_10
