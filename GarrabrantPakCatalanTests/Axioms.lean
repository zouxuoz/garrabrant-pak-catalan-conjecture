import GarrabrantPakCatalan

/-!
# Regression Checks and Axiom Snapshots

Build-time verification (`lake --wfail test`) checking small values of our combinatorial
sequences and recording exact `#print axioms` output for every main public theorem.
-/

set_option linter.hashCommand false
set_option linter.style.longLine false

open GarrabrantPakCatalan

-- Sanity checks on sequence values
example : fussCatalan 2 0 = 1 := by decide
example : fussCatalan 2 1 = 1 := by decide
example : fussCatalan 2 2 = 2 := by decide
example : fussCatalan 2 3 = 5 := by decide
example : fussCatalan 2 4 = 14 := by decide
example : fussCatalan 3 0 = 1 := by decide
example : fussCatalan 3 1 = 1 := by decide
example : fussCatalan 3 2 = 3 := by decide
example : fussCatalan 3 3 = 12 := by decide
example : fussCatalan 3 4 = 55 := by decide

example : ballot 1 3 = 5 := by decide
example : ballot 2 3 = 14 := by decide
example : ballot 2 4 = 42 := by decide

example : motzkin 0 = 1 := by simp only [motzkin, ← fussCatalan_two_eq_catalan]; decide
example : motzkin 1 = 1 := by simp only [motzkin, ← fussCatalan_two_eq_catalan]; decide
example : motzkin 2 = 2 := by simp only [motzkin, ← fussCatalan_two_eq_catalan]; decide
example : motzkin 3 = 4 := by simp only [motzkin, ← fussCatalan_two_eq_catalan]; decide
example : motzkin 4 = 9 := by simp only [motzkin, ← fussCatalan_two_eq_catalan]; decide
example : motzkin 5 = 21 := by simp only [motzkin, ← fussCatalan_two_eq_catalan]; decide
example : centralTrinomial 4 = 19 := by decide
example : centralTrinomial 5 = 51 := by decide

/-- info: 'GarrabrantPakCatalan.isNRational_iff_exists_unitAutomaton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GarrabrantPakCatalan.isNRational_iff_exists_unitAutomaton

/-- info: 'GarrabrantPakCatalan.numerator_lifting_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GarrabrantPakCatalan.numerator_lifting_lemma

/-- info: 'GarrabrantPakCatalan.macMahon_balancedQueue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GarrabrantPakCatalan.macMahon_balancedQueue

/-- info: 'GarrabrantPakCatalan.last_exit_queue_injection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GarrabrantPakCatalan.last_exit_queue_injection

/-- info: 'GarrabrantPakCatalan.not_eventually_nrational_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GarrabrantPakCatalan.not_eventually_nrational_diagonal

/-- info: 'GarrabrantPakCatalan.not_nrational_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GarrabrantPakCatalan.not_nrational_diagonal

/--
info: 'GarrabrantPakCatalan.fussCatalan_not_eventually_nrational_diagonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GarrabrantPakCatalan.fussCatalan_not_eventually_nrational_diagonal

/--
info: 'GarrabrantPakCatalan.catalan_not_eventually_nrational_diagonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GarrabrantPakCatalan.catalan_not_eventually_nrational_diagonal

/-- info: 'GarrabrantPakCatalan.catalan_not_nrational_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GarrabrantPakCatalan.catalan_not_nrational_diagonal

/--
info: 'GarrabrantPakCatalan.ballot_not_eventually_nrational_diagonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GarrabrantPakCatalan.ballot_not_eventually_nrational_diagonal

/--
info: 'GarrabrantPakCatalan.motzkin_not_eventually_nrational_diagonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms GarrabrantPakCatalan.motzkin_not_eventually_nrational_diagonal
