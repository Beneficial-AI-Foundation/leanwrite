import Lake
open Lake DSL

package leanword where
  backend := .c

lean_lib LeanWord

@[default_target]
lean_exe leanwordCore where
  root := `Main

lean_exe leanwordTests where
  root := `Tests
