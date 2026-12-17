import SubK.Main
import SubK.Terminals

/-!
# Sanity checks

* `brute` is a (slow) submodular minimization program satisfying `IsSFM`, so the hypotheses of
  `minPartition_spec` and `terminals` are satisfiable.
* The programs are executable. `evalZ` runs them on integer-valued functions, and the `#guard`
  commands compare their output with exhaustive search on small instances.
-/

namespace SubK

open Finset Prog

/-- All subsets of the vertex set. -/
def allSubsets (n : ℕ) : List (Finset (Fin n)) := (List.finRange n).sublists.map List.toFinset

/-- Submodular (in fact arbitrary) minimization by exhaustive search. -/
def brute (n : ℕ) : Prog (Finset (Fin n)) (Finset (Fin n)) := do
  let h ← queryH ∅
  best queryH (allSubsets n) ∅ h

theorem brute_isSFM (n : ℕ) : IsSFM (brute n) (1 + 2 ^ n * 2) := by
  intro g _
  have key : Spec g (brute n) [] (1 + (allSubsets n).length * (1 + 1)) fun S _ =>
      ∀ S', g S ≤ g S' := by
    refine (spec_queryH ∅).bind fun h τ _ hh => ?_
    refine (best_spec (c := 1) (x := g) (σ₀ := τ) (fun S _ _ => spec_queryH S) _ ∅ h τ
      List.prefix_rfl hh).weaken le_rfl fun R _ _ hR S' => hR.2.2 S' ?_
    exact List.mem_map.2 ⟨(List.finRange n).filter (· ∈ S'),
      List.mem_sublists.2 List.filter_sublist, by ext; simp⟩
  refine ⟨key.2.2, key.2.1.trans ?_⟩
  simp [allSubsets]

/-- Run a program on an integer-valued oracle. -/
def evalZ {Q α : Type} (O : Q → ℤ) : Prog Q α → Array ℤ → ℕ → α × ℕ
  | .ret a, _, c => (a, c)
  | .query q k, σ, c => evalZ O (k σ.size) (σ.push (O q)) (c + 1)
  | .add i j k, σ, c => evalZ O (k σ.size) (σ.push (σ.getD i 0 + σ.getD j 0)) (c + 1)
  | .sub i j k, σ, c => evalZ O (k σ.size) (σ.push (σ.getD i 0 - σ.getD j 0)) (c + 1)
  | .le i j k, σ, c => evalZ O (k (decide (σ.getD i 0 ≤ σ.getD j 0))) σ (c + 1)

/-- The cut function of a weighted directed graph plus a modular function: submodular, and in
general neither symmetric nor monotone nor nonnegative. -/
def cutZ {n : ℕ} (w : Fin n → Fin n → ℤ) (m : Fin n → ℤ) (S : Finset (Fin n)) : ℤ :=
  ∑ u ∈ S, ∑ v ∈ univ \ S, w u v + ∑ u ∈ S, m u

/-- A concave function of the size, plus a directed cut function. -/
def testFn (n seed : ℕ) (S : Finset (Fin n)) : ℤ :=
  cutZ (fun u v => ((seed * (7 * u.val + 3 * v.val + 1) + u.val * v.val) % 11 : ℕ))
    (fun u => ((seed * (u.val + 2)) % 7 : ℕ) - 3) S + 2 * (S.card * (n - S.card) : ℕ) + 5

/-- All labeled `k`-partitions. -/
def allParts (n k : ℕ) : List (Fin k → Finset (Fin n)) :=
  ((List.finRange (k ^ n)).map fun c => finFunctionFinEquiv.symm c).filterMap
    fun (l : Fin n → Fin k) =>
      if Function.Surjective l then some fun i => univ.filter fun v => l v = i else none

/-- The cost for an integer-valued function. -/
def costZ {n k : ℕ} (f : Finset (Fin n) → ℤ) (P : Fin k → Finset (Fin n)) : ℤ := ∑ i, f (P i)

/-- `MinPartition` returns a `k`-partition as cheap as the one found by exhaustive search. -/
def checkMin (n k seed : ℕ) : Bool :=
  let f := testFn n seed
  let P := (evalZ f (minPartition (brute n) k) #[] 0).1
  (∀ i, (P i).Nonempty) ∧ (∀ v, ((List.finRange k).filter fun i => v ∈ P i).length = 1) ∧
    some (costZ f P) = ((allParts n k).map (costZ f)).min?

/-- `Separate` returns a separating `3`-partition as cheap as the one found by exhaustive
search. -/
def checkSep (n seed : ℕ) (s t : Fin n) : Bool :=
  let f := testFn n seed
  let P := (evalZ f (separate (brute n) s t) #[] 0).1
  (∀ i, (P i).Nonempty) ∧ (∀ v, ((List.finRange 3).filter fun i => v ∈ P i).length = 1) ∧
    s ∈ P 0 ∧ t ∈ P 1 ∧
    some (costZ f P) = (((allParts n 3).filter fun P => s ∈ P 0 ∧ t ∈ P 1).map (costZ f)).min?

#guard (List.range 4).all fun seed => checkMin 4 2 seed
#guard (List.range 3).all fun seed => checkMin 3 3 seed
#guard checkMin 4 3 1
#guard (List.range 3).all fun seed => checkSep 4 seed 0 1

end SubK
