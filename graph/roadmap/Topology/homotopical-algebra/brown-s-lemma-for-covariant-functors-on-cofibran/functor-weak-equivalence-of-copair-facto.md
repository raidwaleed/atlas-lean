# Brown's lemma for a covariant functor with a supplied copair factorization

Let `C` be a model category and `F : C ⥤ D` a functor. If `F` sends every trivial cofibration with
cofibrant source to a weak equivalence, then `F.map f` is a weak equivalence for every weak
equivalence `f : X ⟶ Y` between cofibrant objects. The supplied cofibration/trivial-fibration
factorization `d` of `coprod.desc f (𝟙 Y)` gives the legs `coprod.inl ≫ d.i` and `coprod.inr ≫ d.i`.
The target `D` need only be a category with weak equivalences satisfying two-out-of-three and
containing the identities.
