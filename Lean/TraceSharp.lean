import SharpResult

/-!
This file is a diagnostic. No proof module imports it.
Walk declaration bodies independently of the axiom summaries in imported modules.
-/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let kernel := env.checked.get
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut pending : List Name := [`Bounty.uniform_sixteenth]
  let mut ours : Nat := 0
  let mut oai : Nat := 0
  let mut total : Nat := 0
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    if seen.contains n then continue
    seen := seen.insert n
    total := total + 1
    if (`Bounty).isPrefixOf n then ours := ours + 1
    if (`OAI).isPrefixOf n then oai := oai + 1
    if n == `Erdos455.erdos_455 then throwError "Source theorem used as an input"
    let some info := kernel.find? n | throwError "Unavailable kernel declaration {n}"
    if info.isUnsafe then throwError "Unsafe dependency {n}"
    match info with
    | .axiomInfo _ =>
      axioms := axioms.insert n
      unless #[`propext, `Classical.choice, `Quot.sound].contains n do
        throwError "Unexpected axiom {n}"
    | .inductInfo v => pending := v.ctors ++ pending
    | _ => pure ()
    for c in info.type.getUsedConstants do
      if !seen.contains c then pending := c :: pending
    if let some body := info.value? true then
      for c in body.getUsedConstants do
        if !seen.contains c then pending := c :: pending
  logInfo m!"Reachable kernel declarations = {total}, Bounty = {ours}, OAI = {oai}"
  logInfo m!"Axioms by body traversal = {axioms.toArray.qsort Name.lt}"
  logInfo m!"No use of the source theorem, missing constants or unsafe declarations"

