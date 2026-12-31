# Dimension formula for flat morphisms

Let `f : X ⟶ Y` be flat and `x` a point of `X` with
noetherian local ring at `x`. Then
`dim 𝒪_{X,x} = dim 𝒪_{Y,f x} + dim 𝒪_{X,x} / m_{f x} 𝒪_{X,x}`, where `𝒪_{X,x} / m_{f x} 𝒪_{X,x}`
is the local ring of the fibre over `f x` at `x`. The local ring at `f x` is then noetherian too:
the flat local map `𝒪_{Y,f x} → 𝒪_{X,x}` is faithfully flat. The flat case follows from the
going-down dimension formula after Noetherian descent (Stacks Tag 00ON assumes both local rings
noetherian).
