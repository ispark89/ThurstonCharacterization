# Thurston Characterization

A Lean formalization of the existence criterion and rigidity in Theorem 1 of A. Douady and J. H. Hubbard, [A proof of Thurston’s topological characterization of rational functions](https://pi.math.cornell.edu/~hubbard/ThurstonRatMaps.pdf), Acta Mathematica 171 (1993), 263–297.

For an orientation-preserving postcritically finite branched self-cover of the sphere of degree at least two with hyperbolic orbifold, rational realization is equivalent to the absence of a stable multicurve with Thurston matrix of spectral radius at least one. Equivalence uses orientation-preserving markings isotopic relative to the postcritical set. The rational representative is unique up to Möbius conjugacy.

## Entry points

- `DouadyHubbard/Main.lean` proves `DouadyHubbard.theorem_1`.
- `TeichmullerSpace/ThurstonMap.lean` defines the map, orbifold and rational realization.
- `TeichmullerSpace/Obstruction.lean` defines the matrix, obstruction, characterization and rigidity.

## Build and verify

Open the directory containing `lakefile.toml`. Use elan and Git with Lean and mathlib pinned to v4.37.1. Run each command from this directory.

```powershell
lake exe cache get
lake build TeichmullerSpace DouadyHubbard Foundations CyclicCover Schoenflies +Foundations.SurfaceTopology.Curves.SphereBaer +TeichmullerSpace.Example +TeichmullerSpace.Basilica
lake env lean Checks/MainDependencies.lean
lake env lean Checks/Uniformization.lean
lake env lean Checks/SemanticAudit.lean
```

The first check traverses the proof dependencies of the main theorem. The second prints the axioms used by uniformization and related results. The third verifies translations of definitions, the matrix formula, the criterion and rigidity, and checks two examples. The expected axioms for the main theorem are `propext`, `Classical.choice` and `Quot.sound`. This dependency result concerns the main theorem. Some independent results in the library have additional assumptions.

## Complete library build

To compile all 1,217 library modules, including modules outside the five root import trees, run the following in place of the build command above.

```powershell
lake build TeichmullerSpace DouadyHubbard Foundations CyclicCover Schoenflies +Foundations.Quasiconformal.Principal.PrincipalModulus +Foundations.Quasiconformal.Principal.RingCompatibility +Foundations.TeichmullerSpaces.Gardiner.CellularRelativeLimit +Foundations.TeichmullerSpaces.Gardiner.SkeletonRelativeLimit +Foundations.SurfaceTopology.Disk.AnnularControl +Foundations.TeichmullerSpaces.Gardiner +Foundations.SurfaceTopology.Disk.VertexCorrection +Foundations.Quasiconformal.Principal.SmoothStrip +Foundations.Quasiconformal.AhlforsBers +Foundations.TeichmullerSpaces.Gardiner.RayWeakEquation
```

## License

Copyright (c) 2026 Insung Park.

This project is licensed under the [Apache License 2.0](LICENSE).
The [Schoenflies](Schoenflies/) sources retain their original copyright
notices (2026, Álvaro Begué) and are also distributed under the
[Apache License 2.0](Schoenflies/LICENSE).
