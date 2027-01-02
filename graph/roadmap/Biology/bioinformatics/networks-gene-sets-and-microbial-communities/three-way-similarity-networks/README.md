# Three-way similarity networks

Hypergraph models of comparative-genomic data in which each edge joins three genomes and is weighted by a three-way similarity index of their gene-family profiles, with a principled lower threshold that removes triplets lacking any shared feature.

A 3-way network is a hypergraph whose edges are sets of three distinct nodes. All nodes share one finite set of features. Each node stands for an object, for instance a genome, with its vector of nonnegative integer counts, one for each feature, for instance gene-family copy numbers. An edge is weighted by the three-way Czekanowski index of the three vectors, or by the three-way Sørensen index of the three sets of features present. Keeping only the edges of weight above $\tfrac34$ keeps only triplets with a feature common to all three objects, by the three-quarters bounds.

- [Pairwise Czekanowski index](pairwise-czekanowski-index.md)
- [Three-way Czekanowski index](czekanowski.md)
- [Three-way Sørensen index](sorensen.md)
- [Overlap at one feature](min-add-min-sub-min-le.md)
- [The three-quarters bound for count profiles](czekanowski-le-three-quarters.md)
- [The three-quarters bound for finite sets](sorensen-le-three-quarters.md)
- [Equality at three quarters for finite sets](sorensen-eq-three-quarters-iff.md)
- [The three-way Sørensen score is the binary Czekanowski score](sorensen-eq-czekanowski.md)

## Sources

- D. A. Weighill and D. A. Jacobson, "3-way networks: application of hypergraphs for modelling increased complexity in comparative genomics", *PLOS Computational Biology* 11 (2015), e1004079. <https://doi.org/10.1371/journal.pcbi.1004079> (PMC4376783)
