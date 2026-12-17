import SubK.Examples

/-!
# Axiom audit

The build fails if any main result depends on an axiom other than the three standard ones
(in particular on `sorryAx`).
-/

/-- info: 'SubK.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SubK.main

/-- info: 'SubK.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SubK.restrict

/-- info: 'SubK.terminals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SubK.terminals

/-- info: 'SubK.minPartition_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SubK.minPartition_spec

/-- info: 'SubK.brute_isSFM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SubK.brute_isSFM
