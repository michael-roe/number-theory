import Lake
open Lake DSL

package gcd_sum_diff

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib my_project where
  globs := #[.submodules `my_project]

