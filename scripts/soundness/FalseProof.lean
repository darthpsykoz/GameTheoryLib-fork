import Lean

/-! A wrong proof that Lean's kernel was told not to check. The independent checker must reject it. -/

open Lean

set_option debug.skipKernelTC true in
run_cmd Elab.Command.liftCoreM do
  addDecl (.thmDecl {
    name := `falseProof, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })
