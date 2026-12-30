# Products of modal logics

Products and δ-products of modal logics, including products of linear orders with difference frames, whose satisfiability problems are undecidable or highly undecidable.

Marx’s reduction uses a formula imposed as a global axiom: it constrains every point of the product, rather than one designated point. Ordinary validity in $\mathbf K\times\mathbf K$ is decidable by Gabbay and Shehtman, but not in elementary time. Global consequence for $\mathbf K\times\mathbf{S5}$ is decidable in co2NEXPTIME. See Hampson, Kikot and Kurucz, [*The decision problem of modal product logics with a diagonal, and faulty counter machines*](https://kuag19.github.io/homepage/diagundec.pdf), authors’ open-access copy, §1, pp. 2–4 (especially Table 1), and §3, p. 9.

**Product frames.** For unimodal frames $\mathfrak{F}_i = \langle W_i, R_i\rangle$, $i = 1, \dots, n$ with $n \geq 2$, the [product](../frame-2.md) $\mathfrak{F}_1 \times \cdots \times \mathfrak{F}_n$ is the $n$-frame $\langle W_1 \times \cdots \times W_n, \bar{R}_1, \dots, \bar{R}_n\rangle$ with $\langle u_1, \dots, u_n\rangle \bar{R}_i \langle v_1, \dots, v_n\rangle$ iff $u_i R_i v_i$ and $u_k = v_k$ for all $k \neq i$ ([one step in the $i$-th coordinate](../step.md)).

**Product logics.** [$n$-modal formulas](../formula-3.md), built from a countably infinite set of propositional variables, have boxes $\Box_1, \dots, \Box_n$, interpreted in $n$-frames as usual; $\mathrm{Log}\,\mathcal{C}$ is the set of formulas valid in all frames of a class $\mathcal{C}$, and $\mathrm{Fr}\,L$ the class of frames for a logic $L$. For Kripke complete unimodal logics $L_1, \dots, L_n$, the [*product*](../product-logic.md) is

$$
L_1 \times \cdots \times L_n = \mathrm{Log}\{\mathfrak{F}_1 \times \cdots \times \mathfrak{F}_n : \mathfrak{F}_i \in \mathrm{Fr}\,L_i\}.
$$

$\mathbf{K}^n$ is the logic of all $n$-dimensional product frames and $\mathbf{S5}^n$ the logic of products of $n$ equivalence frames.

**Commutators.** With $\Diamond_i = \neg\Box_i\neg$, let $\mathrm{com}_{ij} = (\Diamond_j\Diamond_i p \to \Diamond_i\Diamond_j p) \wedge (\Diamond_i\Diamond_j p \to \Diamond_j\Diamond_i p)$ ([commutation](../commutation.md)) and $\mathrm{chr}_{ij} = \Diamond_i\Box_j p \to \Box_j\Diamond_i p$ ([Church–Rosser](../church-rosser.md)). The [*commutator*](../commutator.md) $[L_1, \dots, L_n]$ is the smallest $n$-modal logic containing $L_1, \dots, L_n$ (each with its own box) and all $\mathrm{com}_{ij}$ and $\mathrm{chr}_{ij}$ for $i \neq j$. Always $[L_1, \dots, L_n] \subseteq L_1 \times \cdots \times L_n$, and the commutator of finitely axiomatizable logics is finitely axiomatizable. Product frames validate $\mathrm{com}_{ij}$ and $\mathrm{chr}_{ij}$, which express [left and right commutativity](../step-commute.md) and the [Church–Rosser property](../step-church-rosser.md). When $L_1 \times L_2 = [L_1, L_2]$ the pair is called product-matching; this holds for Kripke complete Horn axiomatizable logics (Kurucz, Theorem 21), for example $\mathbf{K4} \times \mathbf{K4} = [\mathbf{K4}, \mathbf{K4}]$.

**Depth.** For a transitive frame, a point has *cluster-depth* $n$ if the longest path starting from it through points of distinct clusters has $n$ steps, and cluster-depth $\infty$ if there are such paths of every finite length; the cluster-depth of a frame is the supremum over its points, and that of a bimodal frame with transitive relations is the minimum over its two relations.

**Global consequence.** The *global consequence relation* of a logic $L$ holds between $\varphi$ and $\psi$ when $\psi$ is true throughout every model, based on a frame for $L$, in which $\varphi$ is true throughout.

- [Delta-products of modal logics](delta-products-of-modal-logics.md)
- [δ-products over finite frames are not recursively enumerable](delta-products-over-finite-frames-are-not.md)
- [A formula for reaching a terminal state in finite δ-products](reachability-formula-for-finite-delta-products.md)
- [Satisfiability in δ-products with a finite component expresses the reachability of a terminal state](reachability-by-satisfiability-in-finite-delta-products.md)
- [δ-products with a discrete linear component are Π¹₁-hard](delta-products-with-a-discrete-linear-component.md)
- [δ-products with a K component](delta-products-with-a-k-component/README.md)
- [δ-products with a linear component are undecidable](delta-products-with-a-linear-component-are.md)
- [Products of linear orders and difference frames](products-of-linear-orders-and-difference-frames.md)
- [Satisfiability over finite linear orders times difference frames is undecidable](finite-linear-orders-times-difference.md)
- [Satisfiability over products of ω with difference frames](omega-times-difference-satisfiability/README.md)
- [Modal logics between K × K × K and S5 × S5 × S5](modal-logics-between-k-k-k-and-s5-s5-s5/README.md)
- [Global consequence for bimodal logics and frame classes](global-consequence-for-bimodal-logics.md)
- [Global satisfiability over bimodal product frames](global-satisfiability-over-product-frames.md)
- [Global satisfiability is non-entailment of falsity](global-satisfiability-iff-not-entails-falsity.md)
- [Global Kripke completeness of K × K over products](global-kripke-completeness-of-k-times-k.md)
- [Alt² product models](alt-squared-product-models.md)
- [Marx’s quadrant-tiling formula](marx-quadrant-tiling-formula.md)
- [Marx’s tiling formula characterizes quadrant tilings in Alt²](marx-quadrant-tiling-in-alt-squared.md)
- [Functional submodel for Marx’s tiling formula](functional-submodel-for-marx-s-tiling-formula/README.md)
- [Marx’s tiling formula is globally satisfiable in Alt² iff in K²](marx-tiling-in-alt-squared-iff-k-squared.md)
- [Global satisfiability for K × K is undecidable](global-satisfiability-for-k-times-k-is-undecidable.md)
- [Undecidability of global K × K consequence](undecidability-of-global-k-times-k-consequence.md)
- [Logics between the commutator of n copies of S5 and S5ⁿ](logics-between-the-commutator-of-s5-and-s5n/README.md)
- [Bimodal validity passes to point-generated subframes](point-generated-bimodal-validity.md)
- [Validity on the rooted frames for a bimodal logic](validity-on-rooted-frames.md)
- [Commuting frames with the Church–Rosser property are covered by products](commuting-church-rosser-frames-are-covered-by-products.md)
- [A step can be lifted along a tree in a commuting Church–Rosser frame](lifting-a-step-along-a-tree.md)
- [Undecidability with unbounded cluster-depth in product frames](unbounded-cluster-depth-product-frames.md)
- [Horizontal and vertical ranks in a bimodal model](bimodal-model-ranks.md)
- [Bimodal chessboards](bimodal-chessboards.md)
- [Rooted transitive factors of depth at least k give a k-chessboard](rooted-products-are-chessboards.md)
- [The rank relations preserve the K4 commutator frame conditions](rank-relations-preserve-commutator.md)
- [Perfect k-chessboard models](perfect-k-chessboard-models.md)
- [Every k-chessboard admits a perfect k-chessboard model](perfect-model-on-a-k-chessboard.md)
- [Diagonal enumeration of the quadrant grid](diagonal-enumeration-of-the-quadrant-grid.md)
- [Undecidability with an infinite chessboard frame](infinite-chessboard-modal-undecidability.md)
- [Non-enumerability with every finite chessboard rank but no infinite chessboard](no-infinite-chessboard-non-enumerability.md)

## Sources

- A. Kurucz, "Combining modal logics", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Studies in Logic and Practical Reasoning 3, Elsevier, 2007, pp. 869–924, doi:10.1016/S1570-2464(07)80018-8; numbering of the author's open-access copy at <https://kuag19.github.io/homepage/combi.pdf>: Definitions 10, 11 and 18 (products and commutators), Theorem 21, the definition of cluster-depth before Theorem 34, and Section 3.
