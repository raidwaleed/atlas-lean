# Equivalent criteria for a well-behaved lens put

Let $S$ be a set of sources, $V$ a set of views and $p : S \to V \to S$ a total put function.
Fischer, Hu and Pacheco state that the following two conditions on $p$
are equivalent (not read; unverified):

1. Each source is fixed by some view (SourceStability), and any two updates
   with the same output source used the same view (ViewDetermination).
2. Every source is the output of some update (PutSurjectivity), the update
   map $v \mapsto p(s,v)$ is injective at each $s \in S$ (PutInjectivity),
   and $p(p(s,v),v)=p(s,v)$ for every $s \in S$ and $v \in V$ (PutTwice).

Neither set is required to be nonempty.

## Proof sketch

Assume condition 1. SourceStability gives PutSurjectivity, since every source $s$
is then the output of an update of $s$ itself. ViewDetermination gives
PutInjectivity, which is its case of two updates of the same source. Moreover, $p$
has a get with which it is well behaved
([source stability and view determination characterize lens puts](source-stability-and-view-determination-characterize-lens-put.md)),
and [a well-behaved lens satisfies PutTwice](well-behaved-lens-satisfies-put-twice.md).

Assume condition 2. Then
[PutSurjectivity and PutTwice give SourceStability](lens-put-surjectivity-and-put-twice-imply-source-stability.md),
and [PutInjectivity and PutTwice give ViewDetermination](lens-put-injectivity-and-put-twice-imply-view-determination.md).

## Remarks

The source's claims beyond the statement above.

- The put of a well-behaved lens satisfies all five conditions: SourceStability,
  ViewDetermination, PutSurjectivity, PutInjectivity and PutTwice (Section 3 and
  Proposition 1).
- SourceStability alone implies PutSurjectivity, but not the other way round
  (Section 3). Take pairs of integers, say, as sources, integers as views, and the
  paper's putShift, $p((x,y),v)=(v,x)$: the view becomes the new first entry, and the
  old first entry slides into second place. Every pair is an output of $p$, but no
  view fixes $(1,2)$, because $p((1,2),v)=(v,1)$.
- ViewDetermination alone implies PutInjectivity, but not the other way round
  (Section 3). Take integers, say, both as sources and as views, and the paper's
  putSum, $p(m,n)=m+n$. From each source $m$, different views lead to different sums,
  but $p(2,3)=p(1,4)$ although $3 \ne 4$.
- So condition 2, too, picks out exactly the puts of well-behaved lenses. By
  themselves, PutSurjectivity and PutInjectivity say less than SourceStability and
  ViewDetermination; PutTwice is exactly what they lack (Section 5).

## Depends on

- [Source stability of a lens put](lens-put-source-stability.md)
- [View determination for a lens put](lens-put-view-determination.md)
- [Surjectivity of a lens put](lens-put-surjectivity.md)
- [Injectivity of a lens put in the view](lens-put-injectivity.md)
- [PutTwice law for lenses](lens-put-twice.md)

## Proof depends on

- [Source stability and view determination characterize lens puts](source-stability-and-view-determination-characterize-lens-put.md)
- [A well-behaved lens satisfies PutTwice](well-behaved-lens-satisfies-put-twice.md)
- [Put surjectivity and PutTwice imply source stability](lens-put-surjectivity-and-put-twice-imply-source-stability.md)
- [Put injectivity and PutTwice imply view determination](lens-put-injectivity-and-put-twice-imply-view-determination.md)

## Sources

Source: [S. Fischer, Z. Hu and H. Pacheco, *A clear picture of lens laws (functional pearl)*, in *Mathematics of Program Construction (MPC 2015)*, Lecture Notes in Computer Science 9129, Springer, 2015, pp. 215–223 (Section 2 (surjectivity and injectivity); Section 3 (the putShift and putSum examples) and Proposition 1; Section 5, Theorem 2 with proof)][fischer2015lenslaws].

[fischer2015lenslaws]: https://doi.org/10.1007/978-3-319-19797-5_10
