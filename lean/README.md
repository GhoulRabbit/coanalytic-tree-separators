# Coanalytic tree separators and invariant properties

The development works directly with Baire reals, predicates on finite lists of naturals and prefix neighbourhoods. The tree space allows terminal nodes and the empty tree. A coanalytic set is specified by the complement of a closed projection.

## Statements

- [SepClassical.lean](SepClassical.lean) gives TreeSep.goh and TreeSep.parametric. The construction compares two trees, stores the least successful responses and realizes a closed set with one digit of delay. [SepPair.lean](SepPair.lean) gives the exact empty and singleton cases of the complete-pair theorem.
- [SepBaire.lean](SepBaire.lean) gives TreeSep.separator_homeomorphism and TreeSep.exact_fibres. These yield the uniform separator result with the entire negative branch space parametrized by Baire space and the countable rank theorem. [SepGaps.lean](SepGaps.lean) bounds the supremum of all finite successors using ordinal ranks from mathlib. [SepMain.lean](SepMain.lean) includes the output tree itself in the bound.
- [SepPrescribe.lean](SepPrescribe.lean) realizes any specified closed branch space on acceptance and a copy of Baire space otherwise. The demand may depend on the output. [SepInvariant.lean](SepInvariant.lean) proves the two-sided hardness alternative, omission of the Baire type and coanalytic completeness for every nonempty proper coanalytic invariant class. Charts use a common parameter set with continuous bijections and continuous inverses in prefix neighbourhoods.

The [paper](../paper.pdf) gives the additional compact-body argument for analyticity of the Baire class, the representation of abstract zero-dimensional Polish spaces, arbitrary countable ordinal padding, simultaneous prescription of countably many branch types, the abstract complete-sequence argument and the complexity of valid codes. These are outside this development.

## Reproduction

The toolchain is Lean 4.19.0. The Lake configuration pins mathlib to the commit for v4.19.0. From this directory, with Lean installed through elan and Python 3.10 or later, run

```sh
lake update
lake exe cache get
lake build
lake env python verify.py
```

The final command rebuilds every local module in a fresh object directory with warnings as errors, records SHA-256 hashes and checks the axioms reported for 193 declarations. The [record](verification.txt) allows only propositional extensionality, classical choice and quotient soundness. Neither a prebuilt project object nor an additional mathematical axiom is needed.

