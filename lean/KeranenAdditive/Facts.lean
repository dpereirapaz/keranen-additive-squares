module

public import KeranenAdditive.Check
public meta import KeranenAdditive.Check

@[expose] public section

/-
  The finite checks, evaluated as compiled code (`native_decide`; trusts the Lean compiler,
  recorded as the axiom `Lean.ofReduceBool`).
-/
namespace KeranenAdditive
theorem qtOK_t : qtOK = true := by native_decide
theorem qtSumOK_t : qtSumOK = true := by native_decide
theorem corrOK_t : corrOK = true := by native_decide
theorem classDataOK_t : classDataOK = true := by native_decide
theorem nonemptyOK_t : nonemptyOK = true := by native_decide
theorem baseOK_t : baseOK = true := by native_decide
theorem closureOK_t : closureOK = true := by native_decide
theorem middleOK_t : middleOK = true := by native_decide
end KeranenAdditive
