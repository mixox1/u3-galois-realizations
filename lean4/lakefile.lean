import Lake
open Lake DSL

package «u3_galois» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib «U3Galois» where
  roots := #[`U3Galois]
