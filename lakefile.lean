import Lake
open Lake DSL

package "scale-invariant-thermodynamics" where
  version := v!"0.1.0"
  keywords := #["thermodynamics", "information-theory", "lean4", "cybernetics"]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git"

@[default_target]
lean_lib «ScaleInvariant» where
  roots := #[`ScaleInvariant.Basic, `ScaleInvariant.Divergence, `ScaleInvariant.Dissipation]
