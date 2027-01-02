# Slice Precomposition

Precomposition fixes every native Hom simplex of every source-fixed frame. The closedness
`_hd` of `d` is not used by any field; it is kept so that existing callers (`CotangentDifferential`,
`MappingPartialDifferential`, `native_initial_slice_precomposition`) keep their signatures.
