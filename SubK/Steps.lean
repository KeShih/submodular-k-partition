import SubK.Growth

/-!
# The two branching steps

Assigning a label to a vertex and resolving an overlap (Section 3.1), sequences of steps, and
the fact that at most `k(k-1)/2` overlaps are resolved along any sequence.
-/

namespace SubK

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {k : ℕ}

/-- The two kinds of steps. -/
inductive Op (V : Type*) (k : ℕ)
  /-- Assign the label `i` to the vertex `v`. -/
  | assign (i : Fin k) (v : V)
  /-- Resolve the overlap of the labels `i < j`. -/
  | resolve (i j : Fin k)

/-- Assigning `i` to `v` deletes all other labels at `v`. -/
def assignU (U : Fin k → Finset V) (i : Fin k) (v : V) : Fin k → Finset V :=
  fun l => if l = i then U l else (U l).erase v

/-- Delete `j` at the vertices of `U_i ∩ U_j` in `W`, and `i` at the other ones. -/
def resolveU (U : Fin k → Finset V) (i j : Fin k) (W : Finset V) : Fin k → Finset V :=
  fun l => if l = i then U l \ ((U i ∩ U j) \ W) else if l = j then U l \ (U i ∩ U j ∩ W) else U l

/-- The vertices of the overlap at which the assignment cost of `i` is at most that of `j`. -/
noncomputable def cheaper (f : Finset V → ℝ) (U : Fin k → Finset V) (i j : Fin k) : Finset V :=
  (U i ∩ U j).filter fun v => delta f U i v ≤ delta f U j v

/-- The profile after a step. -/
noncomputable def applyOp (f : Finset V → ℝ) (U : Fin k → Finset V) : Op V k → Fin k → Finset V
  | .assign i v => assignU U i v
  | .resolve i j => resolveU U i j (cheaper f U i j)

/-- The steps available at a profile. -/
def Legal (U : Fin k → Finset V) : Op V k → Prop
  | .assign i v => v ∈ U i \ low U i
  | .resolve i j => i < j ∧ ¬ Disjoint (U i) (U j)

/-- The profile reached by a sequence of steps. -/
noncomputable def run (f : Finset V → ℝ) (U : Fin k → Finset V) :
    List (Op V k) → Fin k → Finset V
  | [] => U
  | op :: ops => run f (applyOp f U op) ops

/-- A sequence of available steps which keeps `Y` feasible throughout. -/
def Keeps (f : Finset V → ℝ) (Y : Fin k → Finset V) :
    (Fin k → Finset V) → List (Op V k) → Prop
  | U, [] => Feasible U Y
  | U, op :: ops => Feasible U Y ∧ Legal U op ∧ Keeps f Y (applyOp f U op) ops

/-- Is the step an assignment? -/
def Op.isAssign : Op V k → Bool
  | .assign _ _ => true
  | .resolve _ _ => false

/-- Is the step an assignment of the label `i`? -/
def Op.isAssignOf (i : Fin k) : Op V k → Bool
  | .assign j _ => decide (j = i)
  | .resolve _ _ => false

variable {f : Finset V → ℝ} {Y U U' : Fin k → Finset V} {i j : Fin k} {v : V}

lemma assignU_le (U : Fin k → Finset V) (i : Fin k) (v : V) (l : Fin k) :
    assignU U i v l ⊆ U l := by
  unfold assignU; split_ifs
  exacts [Subset.refl _, erase_subset _ _]

lemma resolveU_le (U : Fin k → Finset V) (i j : Fin k) (W : Finset V) (l : Fin k) :
    resolveU U i j W l ⊆ U l := by
  unfold resolveU; split_ifs
  exacts [sdiff_subset, sdiff_subset, Subset.refl _]

lemma applyOp_le (f : Finset V → ℝ) (U : Fin k → Finset V) (op : Op V k) (l : Fin k) :
    applyOp f U op l ⊆ U l := by
  cases op
  exacts [assignU_le _ _ _ _, resolveU_le _ _ _ _ _]

lemma mem_low_assignU (U : Fin k → Finset V) (i : Fin k) (v : V) : v ∈ low (assignU U i v) i := by
  rw [mem_low]; intro j hj; simp [assignU, hj]

lemma feasible_assignU (hF : Feasible U Y) (hY : IsKPart Y) (hv : v ∈ Y i) :
    Feasible (assignU U i v) Y := by
  intro l w hw
  unfold assignU
  split_ifs with h
  · exact hF l hw
  · exact mem_erase.2 ⟨fun hwv => h (hY.eq_of_mem hw (hwv ▸ hv)), hF l hw⟩

lemma resolveU_disjoint (hij : i ≠ j) (W : Finset V) :
    Disjoint (resolveU U i j W i) (resolveU U i j W j) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  simp only [resolveU, if_true, hij.symm, if_false, mem_sdiff, mem_inter] at h1 h2
  tauto

/-- If resolving the overlap of `i` and `j` discards `Y`, then the alternatives in `Stuck`
hold. -/
lemma stuck_of_not_feasible (hF : Feasible U Y) (hij : i ≠ j)
    (h : ¬ Feasible (resolveU U i j (cheaper f U i j)) Y) :
    (∃ v ∈ Y i, v ∈ U j ∧ delta f U j v ≤ delta f U i v) ∨
    (∃ v ∈ Y j, v ∈ U i ∧ delta f U i v ≤ delta f U j v) := by
  unfold Feasible at h
  push Not at h
  obtain ⟨l, hl⟩ := h
  obtain ⟨v, hv, hvn⟩ := Finset.not_subset.1 hl
  have hvU := hF l hv
  unfold resolveU at hvn
  split_ifs at hvn with h1 h2
  · subst h1
    simp only [mem_sdiff, mem_inter, cheaper, mem_filter] at hvn
    have hvj : v ∈ U j := by tauto
    have hc : ¬ delta f U l v ≤ delta f U j v := by tauto
    exact Or.inl ⟨v, hv, hvj, le_of_lt (not_le.1 hc)⟩
  · subst h2
    simp only [mem_sdiff, mem_inter, cheaper, mem_filter] at hvn
    have hvi : v ∈ U i := by tauto
    have hc : delta f U i v ≤ delta f U l v := by tauto
    exact Or.inr ⟨v, hv, hvi, hc⟩
  · exact absurd hvU hvn

/-- Every available step deletes a label. -/
lemma Legal.card_lt (f : Finset V → ℝ) {op : Op V k} (h : Legal U op) :
    ∑ l, (applyOp f U op l).card < ∑ l, (U l).card := by
  refine sum_lt_sum (fun l _ => card_le_card (applyOp_le f U op l)) ?_
  cases op with
  | assign i v =>
    obtain ⟨_, hl⟩ := mem_sdiff.1 h
    rw [mem_low] at hl
    push Not at hl
    obtain ⟨j, hj, hvj⟩ := hl
    refine ⟨j, mem_univ _, card_lt_card ⟨applyOp_le f U _ j, fun hs => ?_⟩⟩
    have := hs hvj
    simp [applyOp, assignU, hj] at this
  | resolve i j =>
    obtain ⟨hij, hd⟩ := h
    obtain ⟨v, hvi, hvj⟩ := Finset.not_disjoint_iff.1 hd
    have hdis := resolveU_disjoint (U := U) hij.ne (cheaper f U i j)
    by_cases hv : v ∈ resolveU U i j (cheaper f U i j) i
    · exact ⟨j, mem_univ _, card_lt_card ⟨applyOp_le f U _ j, fun hs =>
        Finset.disjoint_left.1 hdis hv (hs hvj)⟩⟩
    · exact ⟨i, mem_univ _, card_lt_card ⟨applyOp_le f U _ i, fun hs => hv (hs hvi)⟩⟩

lemma run_append (f : Finset V → ℝ) (U : Fin k → Finset V) (l₁ l₂ : List (Op V k)) :
    run f U (l₁ ++ l₂) = run f (run f U l₁) l₂ := by
  induction l₁ generalizing U with
  | nil => rfl
  | cons op ops ih => exact ih _

lemma run_le (f : Finset V → ℝ) (U : Fin k → Finset V) (ops : List (Op V k)) (l : Fin k) :
    run f U ops l ⊆ U l := by
  induction ops generalizing U with
  | nil => exact Subset.refl _
  | cons op ops ih => exact (ih _).trans (applyOp_le f U op l)

lemma Keeps.feasible {ops : List (Op V k)} (h : Keeps f Y U ops) : Feasible U Y := by
  cases ops with
  | nil => exact h
  | cons => exact h.1

lemma Keeps.append {l₁ l₂ : List (Op V k)} (h₁ : Keeps f Y U l₁)
    (h₂ : Keeps f Y (run f U l₁) l₂) : Keeps f Y U (l₁ ++ l₂) := by
  induction l₁ generalizing U with
  | nil => exact h₂
  | cons op ops ih => exact ⟨h₁.1, h₁.2.1, ih h₁.2.2 h₂⟩

/-! ### Counting resolved overlaps -/

/-- The pairs `i < j` of overlapping labels. -/
def overlaps (U : Fin k → Finset V) : Finset (Fin k × Fin k) :=
  univ.filter fun p => p.1 < p.2 ∧ ¬ Disjoint (U p.1) (U p.2)

lemma overlaps_mono (hle : ∀ i, U' i ⊆ U i) : overlaps U' ⊆ overlaps U := by
  intro p hp
  simp only [overlaps, mem_filter, mem_univ, true_and] at *
  exact ⟨hp.1, fun h => hp.2 (h.mono (hle _) (hle _))⟩

lemma overlaps_card_le (U : Fin k → Finset V) : (overlaps U).card ≤ k.choose 2 := by
  have h1 : overlaps U ⊆ univ.filter fun p : Fin k × Fin k => p.1 < p.2 := by
    intro p hp
    simp only [overlaps, mem_filter, mem_univ, true_and] at *
    exact hp.1
  refine (card_le_card h1).trans ?_
  have h2 : ((univ : Finset (Fin k)).powersetCard 2).card = k.choose 2 := by simp
  rw [← h2]
  refine card_le_card_of_injOn (fun p => {p.1, p.2}) ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
    simp [mem_powersetCard, card_pair hp.ne]
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hq h
    have ha : a ∈ ({c, d} : Finset (Fin k)) := h ▸ mem_insert_self _ _
    have hb : b ∈ ({c, d} : Finset (Fin k)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd hp (lt_irrefl _)
    · rfl
    · exact absurd hp (not_lt.2 hq.le)
    · exact absurd hp (lt_irrefl _)

/-- Every resolved overlap disappears for good, so few overlaps are resolved. -/
lemma Keeps.countP_resolve_le {ops : List (Op V k)} (h : Keeps f Y U ops) :
    ops.countP (fun op => !op.isAssign) ≤ (overlaps U).card := by
  induction ops generalizing U with
  | nil => simp
  | cons op ops ih =>
    have ih := ih h.2.2
    have hm := overlaps_mono (applyOp_le f U op)
    rw [List.countP_cons]
    cases op with
    | assign i v => simpa [Op.isAssign] using ih.trans (card_le_card hm)
    | resolve i j =>
      obtain ⟨hij, hd⟩ := h.2.1
      have hlt : (overlaps (applyOp f U (.resolve i j))).card < (overlaps U).card := by
        refine card_lt_card ⟨hm, fun hs => ?_⟩
        have hmem : (i, j) ∈ overlaps U := by simp [overlaps, hij, hd]
        have := hs hmem
        simp only [overlaps, mem_filter] at this
        exact this.2.2 (resolveU_disjoint hij.ne _)
      have : (!(Op.resolve i j : Op V k).isAssign) = true := rfl
      rw [if_pos this]
      omega

end SubK
