import Balandraud

/-! Checks that `Balandraud.balandraud` proves `Balandraud.statement`, that
`Balandraud.Addition.addition_nonempty` and `Balandraud.Addition.addition` prove
`Balandraud.Addition.statement_nonempty` and `Balandraud.Addition.statement`, and prints the axioms
each proof depends on. -/

theorem check : Balandraud.statement := Balandraud.balandraud

theorem check_addition_nonempty : Balandraud.Addition.statement_nonempty :=
  Balandraud.Addition.addition_nonempty

theorem check_addition : Balandraud.Addition.statement := Balandraud.Addition.addition

#print axioms check
#print axioms check_addition_nonempty
#print axioms check_addition
