import Lake
open Lake DSL

package orthogonal_zero_patterns where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib OrthogonalZeroPatterns where
  roots := #[`OrthogonalZeroPatterns]

lean_lib AuditAxioms where
  roots := #[`AuditAxioms]
