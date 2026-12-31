import Lake
open Lake DSL

package «scale-invariant-thermodynamics»

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.8.0"

@[default_target]
lean_lib «ScaleInvariant» where
  roots := #[`ScaleInvariant.Basic, `ScaleInvariant.Divergence, `ScaleInvariant.Dissipation, `ScaleInvariant.AxiomAudit]
