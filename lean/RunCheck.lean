module

public import KeranenAdditive.Check

public section
open KeranenAdditive
def step (name : String) (f : Unit → Bool) : IO Unit := do
  let t ← IO.monoMsNow
  let r := f ()
  IO.println s!"{name}: {r}  ({(← IO.monoMsNow) - t} ms)"
  (← IO.getStdout).flush
def main (args : List String) : IO Unit := do
  let want (s : String) := args.contains s || args.contains "all"
  if want "qt" then step "qtOK" fun _ => qtOK
  if want "qtsum" then step "qtSumOK" fun _ => qtSumOK
  if want "corr" then step "corrOK" fun _ => corrOK
  if want "class" then step "classDataOK" fun _ => classDataOK
  if want "nonempty" then step "nonemptyOK" fun _ => nonemptyOK
  if want "base" then step "baseOK" fun _ => baseOK
  if want "closure" then step "closureOK" fun _ => closureOK
  if want "middle" then step "middleOK" fun _ => middleOK
