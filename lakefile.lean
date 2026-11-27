import Lake
open Lake DSL

package leanwrite where
  backend := .c

lean_lib LeanWrite

@[default_target]
lean_exe leanwriteCore where
  root := `Main

lean_exe leanwriteTests where
  root := `Tests
