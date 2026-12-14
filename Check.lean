import Balandraud

/-! Checks that `Balandraud.balandraud` proves `Balandraud.statement` and prints the axioms the
proof depends on. -/

theorem check : Balandraud.statement := Balandraud.balandraud

#print axioms check
