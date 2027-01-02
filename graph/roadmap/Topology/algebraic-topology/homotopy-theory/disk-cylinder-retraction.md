# Deformation retraction of the disk cylinder

Let $E$ be a real normed vector space, $D=\{x\in E:\|x\|\leq 1\}$ its
closed unit ball and $S=\{x\in D:\|x\|=1\}$ its unit sphere. Write
$I=[0,1]$ and give

$$
B=(\{0\}\times D)\cup(I\times S)
$$

the subspace topology from $I\times D$. There is a continuous map
$r:I\times D\to B$ fixing $B$ pointwise. If $j:B\hookrightarrow I\times D$
is the inclusion, the identity on $I\times D$ is
[homotopic relative to $B$](homotopy-relative-to-a-subspace.md) to $j\circ r$.
This includes the zero space, for which $S$ is empty.

## Sources

- ATLAS, `Metric.UnitBallCylinder.exists_deformationRetraction` in `MathlibExt.Topology.Homotopy.DiskCylinderRetraction`.
