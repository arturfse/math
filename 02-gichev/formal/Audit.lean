module

public meta import Lean

/- Run after building the library. Inspect declarations by their defining file,
   including private constants and names outside the project namespaces. -/

open Lean

private meta def kind : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"

/-- Run from a non-module driver so that Lean loads private declarations and proof bodies. -/
public meta def auditGichev : Elab.Command.CommandElabM Unit := do
  let header := (← getEnv).header
  let mut sources := #[`ForgetDB, `Gichev, `Solution]
  for folder in ["ForgetDB", "Gichev"] do
    for file in ← System.FilePath.walkDir folder do
      if file.extension == some "lean" then
        sources := sources.push (String.intercalate "." (file.withExtension "").components).toName
  if header.moduleNames.contains `Challenge then
    throwError "The specification must not enter the proof import tree"
  for source in sources do
    unless header.moduleNames.contains source do
      throwError "Source module {source} is missing from the Gichev import tree"
  let mut count := 0
  let mut thms := 0
  for mod in header.moduleNames, data in header.moduleData do
    unless #[`Gichev, `ForgetDB, `Solution].any (fun n => n.isPrefixOf mod) do continue
    unless sources.contains mod do
      throwError "No source for loaded module {mod}"
    IO.println s!"\n{mod} ({data.constants.size} declarations)"
    for decl in data.constants do
      let name := decl.name
      if decl.isUnsafe || decl.isPartial then
        unless name.toString.endsWith "._unsafe_rec" do
          throwError "Unexpected compiler declaration in {mod}: {name}"
      if decl.isAxiom then
        throwError "Forbidden declaration in {mod}: {name}"
      let axs ← collectAxioms name
      for ax in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Forbidden axiom in {mod}: {name} depends on {ax}"
      IO.println s!"  {kind decl} {name}  {axs.toList}"
      count := count + 1
      if decl.isTheorem then thms := thms + 1
  if thms == 0 then throwError "No theorems found in Gichev"
  IO.println s!"\nAxiom check passed for {count} declarations ({thms} theorems) in {sources.size} modules."
