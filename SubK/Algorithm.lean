import SubK.Count
import SubK.Prog
import SubK.TieBreak

/-!
# The algorithm `MinPartition`

Figure 3.1 of the paper as an explicit oracle program, its correctness, and its running time.
The program is parametrized by a program `sfm` for unconstrained submodular function
minimization.
-/

namespace SubK

open Finset Prog

variable {n k : ℕ}

/-- `sfm` minimizes every submodular function on `n` vertices within `T` operations. -/
def IsSFM {n : ℕ} (sfm : Prog (Finset (Fin n)) (Finset (Fin n))) (T : ℕ) : Prop :=
  ∀ g : Finset (Fin n) → ℝ, Submodular g →
    (∀ S, g (sfm.result g) ≤ g S) ∧ sfm.time g ≤ T

/-! ### The program -/

/-- The members of `𝒜_i`, as a list without repetitions. -/
def famList (U : Fin k → Finset (Fin n)) (i : Fin k) : List (Finset (Fin n)) :=
  (((List.finRange k).filter (· ≠ i)).map (comp U i)).dedup

/-- Evaluate `h_i(Q)`. The handle `z` holds `0`. -/
def evalH (z : ℕ) (U : Fin k → Finset (Fin n)) (i : Fin k) (Q : Finset (Fin n)) :
    Prog (Finset (Fin n)) ℕ :=
  sumQ (Q :: (famList U i).map (· \ Q)) z

/-- Minimize `h_i` over `L ⊆ Q ⊆ U_i`; returns a minimizer and a handle of the minimum. -/
def minH (sfm : Prog (Finset (Fin n)) (Finset (Fin n))) (z : ℕ) (U : Fin k → Finset (Fin n))
    (i : Fin k) (L : Finset (Fin n)) : Prog (Finset (Fin n)) (Finset (Fin n) × ℕ) := do
  let X ← sim (fun X => evalH z U i (L ∪ (X ∩ U i))) z sfm []
  let h ← evalH z U i (L ∪ (X ∩ U i))
  pure (L ∪ (X ∩ U i), h)

/-- The pairs `(i, v)` with `v ∈ U_i \ L_i`. -/
def freePairs (U : Fin k → Finset (Fin n)) : List (Fin k × Fin n) :=
  (List.finRange k ×ˢ List.finRange n).filter fun p => p.2 ∈ U p.1 \ low U p.1

/-- The edges `i < j` of the overlap graph. -/
def edges (U : Fin k → Finset (Fin n)) : List (Fin k × Fin k) :=
  (List.finRange k ×ˢ List.finRange k).filter fun p => p.1 < p.2 ∧ ¬ Disjoint (U p.1) (U p.2)

/-- Compute handles of the assignment costs `Δ_i(v)` for all `v ∈ U_i \ L_i`. -/
def deltas (sfm : Prog (Finset (Fin n)) (Finset (Fin n))) (z : ℕ) (U : Fin k → Finset (Fin n)) :
    Prog (Finset (Fin n)) (Fin k × Fin n → ℕ) := do
  let l ← tab (fun i => do
    let r ← minH sfm z U i (low U i)
    pure r.2) (List.finRange k)
  tab (fun p => do
    let r ← minH sfm z U p.1 (insert p.2 (low U p.1))
    subH r.2 (l p.1)) (freePairs U)

/-- Explore the search tree below a node with profile `U` to the given depth, recording a
minimum feasible `k`-partition at every base case. -/
def explore (sfm : Prog (Finset (Fin n)) (Finset (Fin n))) (z : ℕ) :
    ℕ → (Fin k → Finset (Fin n)) → Prog (Finset (Fin n)) (List (Fin k → Finset (Fin n)))
  | depth, U =>
    match (List.finRange k).find? (fun i => BaseAt U i) with
    | some i => do
      let r ← minH sfm z U i (low U i)
      pure [basePart U i r.1]
    | none =>
      match depth with
      | 0 => pure []
      | depth + 1 => do
        let d ← deltas sfm z U
        let r₁ ← collect (fun p => explore sfm z depth (assignU U p.1 p.2)) (freePairs U)
        let r₂ ← collect (fun p => do
          let W ← select (fun v => leH (d (p.1, v)) (d (p.2, v)))
            ((List.finRange n).filter fun v => v ∈ U p.1 ∩ U p.2)
          explore sfm z depth (resolveU U p.1 p.2 W.toFinset)) (edges U)
        pure (r₁ ++ r₂)

/-- The root for the tuple `(v_1, …, v_k)`. -/
def root (v : Fin k → Fin n) : Fin k → Finset (Fin n) :=
  fun i => univ \ (univ.erase i).image v

/-- All `k`-tuples of distinct vertices. -/
def tuples (n k : ℕ) : List (Fin k → Fin n) :=
  ((List.finRange (n ^ k)).map finFunctionFinEquiv.symm).filter fun v => Function.Injective v

/-- The cost of a `k`-partition. -/
def evalCost (z : ℕ) (P : Fin k → Finset (Fin n)) : Prog (Finset (Fin n)) ℕ :=
  sumQ ((List.finRange k).map P) z

/-- The search for a normalized function with a unique minimum `k`-partition. -/
def search (sfm : Prog (Finset (Fin n)) (Finset (Fin n))) (k : ℕ) :
    Prog (Finset (Fin n)) (Fin k → Finset (Fin n)) := do
  let z ← zero ∅
  let r ← collect (fun v => explore sfm z (5 * k ^ 2) (root v)) (tuples n k)
  match r with
  | [] => pure fun _ => ∅
  | P :: r => do
    let h ← evalCost z P
    best (evalCost z) r P h

/-- Run a program on `f(S) - f(∅)`. -/
def normalize {α : Type} (p : Prog (Finset (Fin n)) α) : Prog (Finset (Fin n)) α := do
  let e ← queryH ∅
  let z ← subH e e
  sim (fun S => do
    let a ← queryH S
    subH a e) z p []

/-- **The algorithm `MinPartition`** of Figure 3.1. -/
def minPartition (sfm : Prog (Finset (Fin n)) (Finset (Fin n))) (k : ℕ) :
    Prog (Finset (Fin n)) (Fin k → Finset (Fin n)) :=
  if k = 1 then pure fun _ => univ
  else perturb psi (normalize (search sfm k)) []

/-! ### Correctness and cost of the subroutines -/

variable {f : Finset (Fin n) → ℝ} {U : Fin k → Finset (Fin n)} {i : Fin k}
  {sfm : Prog (Finset (Fin n)) (Finset (Fin n))} {T z : ℕ} {σ : List ℝ}

lemma famList_toFinset (U : Fin k → Finset (Fin n)) (i : Fin k) :
    (famList U i).toFinset = fam U i := by
  ext A
  simp [famList, mem_fam]

lemma famList_length (U : Fin k → Finset (Fin n)) (i : Fin k) :
    (famList U i).length = (fam U i).card := by
  have h : (famList U i).Nodup := List.nodup_dedup _
  rw [← famList_toFinset, List.toFinset_card_of_nodup h]

lemma famList_sum (g : Finset (Fin n) → ℝ) (U : Fin k → Finset (Fin n)) (i : Fin k) :
    ((famList U i).map g).sum = ∑ A ∈ fam U i, g A := by
  have h : (famList U i).Nodup := List.nodup_dedup _
  rw [← famList_toFinset, List.sum_toFinset _ h]

lemma evalH_spec (hz : Holds σ z 0) (U : Fin k → Finset (Fin n)) (i : Fin k)
    (Q : Finset (Fin n)) :
    Spec f (evalH z U i Q) σ (2 * k) fun h τ => Holds τ h (hfun f U i Q) := by
  refine (sumQ_spec (O := f) _ σ z 0 hz).weaken ?_ fun h τ _ hh => ?_
  · have := card_fam_le U i
    have := i.2
    simp only [List.length_cons, List.length_map, famList_length]; omega
  · have e : 0 + ((Q :: (famList U i).map (· \ Q)).map f).sum = hfun f U i Q := by
      rw [hfun, ← famList_sum]
      simp [Function.comp_def]
    rwa [e] at hh

/-- The number of operations of one constrained minimization. -/
def Mcost (k T : ℕ) : ℕ := 2 * k * T + 2 * k

lemma minH_spec (hsfm : IsSFM sfm T) (hf : Submodular f) (hz : Holds σ z 0)
    (U : Fin k → Finset (Fin n)) (i : Fin k) {L : Finset (Fin n)} (hL : L ⊆ U i) :
    Spec f (minH sfm z U i L) σ (Mcost k T) fun r τ =>
      r.1 ∈ Icc L (U i) ∧ hfun f U i r.1 = minOn (Icc L (U i)) (hfun f U i) ∧
        Holds τ r.2 (minOn (Icc L (U i)) (hfun f U i)) := by
  set g : Finset (Fin n) → ℝ := fun X => hfun f U i (L ∪ (X ∩ U i)) with hg
  have hgs : Submodular g := by
    intro S T
    have := hfun_submodular hf U i (L ∪ (S ∩ U i)) (L ∪ (T ∩ U i))
    rw [show (L ∪ S ∩ U i) ∩ (L ∪ T ∩ U i) = L ∪ (S ∩ T) ∩ U i by
        ext; simp only [mem_inter, mem_union]; tauto,
      show (L ∪ S ∩ U i) ∪ (L ∪ T ∩ U i) = L ∪ (S ∪ T) ∩ U i by
        ext; simp only [mem_inter, mem_union]; tauto] at this
    exact this
  obtain ⟨hmin, htime⟩ := hsfm g hgs
  have hk := i.2
  unfold minH
  refine Spec.weaken (c₁ := 2 * k * T + (2 * k + 0)) ?_ (by simp [Mcost]) fun _ _ _ h => h
  refine Spec.bind (P := fun X _ => X = sfm.result g) ?_ fun X τ hτ hX => ?_
  · refine (sim_spec (c := 2 * k) (g := g) (σ₀ := σ) (by omega)
      (fun X σ' hσ' => evalH_spec (hz.mono hσ') U i _) sfm σ List.prefix_rfl [] []
      (rep_nil hz)).weaken (Nat.mul_le_mul_left _ htime) fun _ _ _ h => h
  · subst hX
    have hmem : L ∪ (sfm.result g ∩ U i) ∈ Icc L (U i) :=
      mem_Icc.2 ⟨subset_union_left, union_subset hL inter_subset_right⟩
    have hval : hfun f U i (L ∪ (sfm.result g ∩ U i)) =
        minOn (Icc L (U i)) (hfun f U i) := by
      refine (minOn_eq _ hmem fun Q hQ => ?_).symm
      rw [mem_Icc] at hQ
      have e : g Q = hfun f U i Q := by
        simp only [hg]; rw [inter_eq_left.2 hQ.2, union_eq_right.2 hQ.1]
      exact (hmin Q).trans_eq e
    refine (evalH_spec (hz.mono hτ) U i _).bind fun h τ' _ hh => spec_ret ⟨hmem, hval, ?_⟩
    rwa [hval] at hh

lemma mem_freePairs {p : Fin k × Fin n} : p ∈ freePairs U ↔ p.2 ∈ U p.1 \ low U p.1 := by
  obtain ⟨i, v⟩ := p
  simp [freePairs, List.mem_product]

lemma mem_edges {p : Fin k × Fin k} :
    p ∈ edges U ↔ p.1 < p.2 ∧ ¬ Disjoint (U p.1) (U p.2) := by
  obtain ⟨i, j⟩ := p
  simp [edges, List.mem_product]

lemma freePairs_length (U : Fin k → Finset (Fin n)) : (freePairs U).length ≤ k * n := by
  refine (List.length_filter_le _ _).trans ?_
  simp [List.length_product]

lemma edges_length (U : Fin k → Finset (Fin n)) : (edges U).length ≤ k * k := by
  refine (List.length_filter_le _ _).trans ?_
  simp [List.length_product]

lemma deltas_spec (hsfm : IsSFM sfm T) (hf : Submodular f) (hU : IsProfile U)
    (hz : Holds σ z 0) :
    Spec f (deltas sfm z U) σ (k * Mcost k T + k * n * (Mcost k T + 1)) fun d τ =>
      ∀ p ∈ freePairs U, Holds τ (d p) (delta f U p.1 p.2) := by
  unfold deltas
  refine Spec.bind (P := fun l τ => ∀ i ∈ List.finRange k, Holds τ (l i) (lam f U i)) ?_
    fun l τ hτ hl => ?_
  · refine (tab_spec (c := Mcost k T) (x := lam f U) (σ₀ := σ) (List.finRange k) ?_ σ
      List.prefix_rfl).weaken (by simp) fun _ _ _ h => h
    intro i _ σ' hσ'
    exact (minH_spec hsfm hf (hz.mono hσ') U i (hU.low_subset i)).bind (c₂ := 0)
      fun r τ _ hr => spec_ret hr.2.2
  · refine (tab_spec (c := Mcost k T + 1) (x := fun p : Fin k × Fin n => delta f U p.1 p.2)
      (σ₀ := τ) (freePairs U) ?_ τ List.prefix_rfl).weaken
      (Nat.mul_le_mul_right _ (freePairs_length U)) fun _ _ _ h => h
    intro p hp σ' hσ'
    have hp := mem_sdiff.1 (mem_freePairs.1 hp)
    refine (minH_spec hsfm hf (hz.mono (hτ.trans hσ')) U p.1
      (insert_subset hp.1 (hU.low_subset p.1))).bind fun r τ' hτ' hr => ?_
    exact spec_subH hr.2.2 ((hl p.1 (List.mem_finRange _)).mono (hσ'.trans hτ'))

/-! ### The operations preserve profiles -/

lemma IsProfile.assignU (hU : IsProfile U) {v : Fin n} (hv : v ∈ U i) :
    IsProfile (assignU U i v) := by
  refine ⟨fun w => ?_, fun j => (hU.low_nonempty j).mono (low_mono (assignU_le U i v) j)⟩
  by_cases hw : w = v
  · exact ⟨i, by simp [SubK.assignU, hw, hv]⟩
  · obtain ⟨j, hj⟩ := hU.cover w
    refine ⟨j, ?_⟩
    unfold SubK.assignU; split_ifs
    exacts [hj, mem_erase.2 ⟨hw, hj⟩]

lemma IsProfile.resolveU (hU : IsProfile U) {i j : Fin k} (hij : i ≠ j) (W : Finset (Fin n)) :
    IsProfile (resolveU U i j W) := by
  refine ⟨fun w => ?_, fun l => (hU.low_nonempty l).mono (low_mono (resolveU_le U i j W) l)⟩
  obtain ⟨l, hl⟩ := hU.cover w
  by_cases hb : w ∈ U i ∧ w ∈ U j
  · by_cases hw : w ∈ W
    · exact ⟨i, by simp [SubK.resolveU, hb.1, hb.2, hw]⟩
    · exact ⟨j, by simp [SubK.resolveU, hij.symm, hb.1, hb.2, hw]⟩
  · refine ⟨l, ?_⟩
    unfold SubK.resolveU
    split_ifs with h1 h2
    · subst h1; simp only [mem_sdiff, mem_inter]; tauto
    · subst h2; simp only [mem_sdiff, mem_inter]; tauto
    · exact hl

/-! ### The search tree -/

/-- Bound on the number of children of a node. -/
def deg (n k : ℕ) : ℕ := k * n + k * k

/-- Bound on the operations at a single node. -/
def nodeCost (n k T : ℕ) : ℕ :=
  Mcost k T + (k * Mcost k T + k * n * (Mcost k T + 1) + k * k * n)

/-- What it means that the list `r` is good for the profile `U` explored to the given depth. -/
def Found (f : Finset (Fin n) → ℝ) (Y U : Fin k → Finset (Fin n)) (depth : ℕ)
    (r : List (Fin k → Finset (Fin n))) : Prop :=
  ∀ ops W, Path f Y U ops W → Base W → ops.length ≤ depth → ∃ P ∈ r, cost f P ≤ cost f Y

lemma explore_spec (hsfm : IsSFM sfm T) (hf : Submodular f) (h0 : f ∅ = 0)
    {Y : Fin k → Finset (Fin n)} (hY : IsKPart Y) (depth : ℕ) (U : Fin k → Finset (Fin n))
    (hU : IsProfile U) (σ : List ℝ) (hz : Holds σ z 0) :
    Spec f (explore sfm z depth U) σ (nodeCost n k T * (deg n k + 1) ^ depth) fun r _ =>
      r.length ≤ (deg n k + 1) ^ depth ∧ (∀ P ∈ r, IsKPart P) ∧ Found f Y U depth r := by
  induction depth generalizing U σ with
  | zero =>
    unfold explore
    rcases hfind : (List.finRange k).find? (fun i => BaseAt U i) with _ | i
    · simp only
      refine (spec_ret ⟨by simp, by simp, ?_⟩).weaken (Nat.zero_le _) fun _ _ _ h => h
      intro ops W hp hB hlen
      have hnil : ops = [] := List.length_eq_zero_iff.1 (by omega)
      subst hnil
      cases hp with
      | nil _ =>
        obtain ⟨i, hi⟩ := hB
        have := List.find?_eq_none.1 hfind i (List.mem_finRange _)
        simp [hi] at this
    · simp only
      have hi : BaseAt U i := by simpa using List.find?_some hfind
      refine Spec.weaken (c₁ := Mcost k T + 0) ((minH_spec hsfm hf hz U i
        (hU.low_subset i)).bind fun r τ _ hr => spec_ret (P := fun r _ => r.length ≤ 1 ∧
          (∀ P ∈ r, IsKPart P) ∧ Found f Y U 0 r) ⟨by simp, ?_, ?_⟩)
        (by simp [nodeCost]) fun _ _ _ h => by simpa using h
      · have hr1 := mem_Icc.1 hr.1
        simpa using hU.basePart_isKPart hi hr1.1 hr1.2
      · intro ops W hp _ _
        refine ⟨_, List.mem_singleton_self _, ?_⟩
        rw [hU.cost_basePart hi, hr.2.1]
        exact lam_le_cost hf h0 hY hp.keeps.feasible i
  | succ depth ih =>
    have hpow : 1 ≤ (deg n k + 1) ^ depth := Nat.one_le_pow _ _ (Nat.succ_pos _)
    unfold explore
    rcases hfind : (List.finRange k).find? (fun i => BaseAt U i) with _ | i
    · simp only
      have hnB : ¬ Base U := by
        rintro ⟨i, hi⟩
        have := List.find?_eq_none.1 hfind i (List.mem_finRange _)
        simp [hi] at this
      set N := nodeCost n k T * (deg n k + 1) ^ depth with hN
      set m := (deg n k + 1) ^ depth with hm
      have hcost : (k * Mcost k T + k * n * (Mcost k T + 1)) +
          (k * n * N + (k * k * (n * 1 + N) + 0)) ≤
          nodeCost n k T * (deg n k + 1) ^ (depth + 1) := by
        have e1 : nodeCost n k T * (deg n k + 1) ^ (depth + 1) = N * deg n k + N := by
          rw [pow_succ, hN]; ring
        have e2 : nodeCost n k T ≤ N := Nat.le_mul_of_pos_right _ hpow
        have e3 : N * deg n k = k * n * N + k * k * N := by unfold deg; ring
        rw [e1, e3]
        unfold nodeCost at e2
        have e4 : k * k * (n * 1 + N) = k * k * n + k * k * N := by ring
        rw [e4]; omega
      refine Spec.weaken ?_ hcost fun _ _ _ h => h
      refine (deltas_spec hsfm hf hU hz).bind fun d τ hτ hd => ?_
      refine Spec.bind (P := fun r _ => r.length ≤ k * n * m ∧ (∀ P ∈ r, IsKPart P) ∧
        ∀ p ∈ freePairs U, Found f Y (assignU U p.1 p.2) depth r) ?_ fun r₁ τ₁ hτ₁ hr₁ => ?_
      · refine (collect_spec (c := N) (m := m) (good := IsKPart)
          (found := fun p r => Found f Y (assignU U p.1 p.2) depth r) ?_ (σ₀ := τ) (freePairs U)
          ?_ τ List.prefix_rfl).weaken (Nat.mul_le_mul_right _ (freePairs_length U))
          fun r _ _ h => ⟨h.1.trans (Nat.mul_le_mul_right _ (freePairs_length U)), h.2⟩
        · intro p r r' h hs ops W hp hB hl
          obtain ⟨P, hP, hc⟩ := h ops W hp hB hl
          exact ⟨P, hs hP, hc⟩
        · intro p hp σ' hσ'
          exact ih _ (hU.assignU (mem_sdiff.1 (mem_freePairs.1 hp)).1) σ'
            (hz.mono (hτ.trans hσ'))
      refine Spec.bind (P := fun r _ => r.length ≤ k * k * m ∧ (∀ P ∈ r, IsKPart P) ∧
        ∀ p ∈ edges U, Found f Y (resolveU U p.1 p.2 (cheaper f U p.1 p.2)) depth r) ?_
        fun r₂ τ₂ _ hr₂ => spec_ret ⟨?_, ?_, ?_⟩
      · refine (collect_spec (c := n * 1 + N) (m := m) (good := IsKPart)
          (found := fun p r => Found f Y (resolveU U p.1 p.2 (cheaper f U p.1 p.2)) depth r) ?_
          (σ₀ := τ₁) (edges U) ?_ τ₁ List.prefix_rfl).weaken
          (Nat.mul_le_mul_right _ (edges_length U))
          fun r _ _ h => ⟨h.1.trans (Nat.mul_le_mul_right _ (edges_length U)), h.2⟩
        · intro p r r' h hs ops W hp hB hl
          obtain ⟨P, hP, hc⟩ := h ops W hp hB hl
          exact ⟨P, hs hP, hc⟩
        · intro p hp σ' hσ'
          obtain ⟨hlt, _⟩ := mem_edges.1 hp
          refine Spec.bind (P := fun W _ => W.toFinset = cheaper f U p.1 p.2) ?_
            fun W τ' hτ' hW => ?_
          · refine (select_spec (c := 1)
              (good := fun v => delta f U p.1 v ≤ delta f U p.2 v) (σ₀ := σ') _ ?_ σ'
              List.prefix_rfl).weaken ?_ fun W _ _ hW => ?_
            · intro v hv σ'' hσ''
              have hv : v ∈ U p.1 ∧ v ∈ U p.2 := by simpa using hv
              have h1 : (p.1, v) ∈ freePairs U := mem_freePairs.2
                (mem_sdiff.2 ⟨hv.1, fun h => mem_low.1 h p.2 hlt.ne' hv.2⟩)
              have h2 : (p.2, v) ∈ freePairs U := mem_freePairs.2
                (mem_sdiff.2 ⟨hv.2, fun h => mem_low.1 h p.1 hlt.ne hv.1⟩)
              have hpre := hτ₁.trans (hσ'.trans hσ'')
              exact spec_leH ((hd _ h1).mono hpre) ((hd _ h2).mono hpre)
            · refine Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans ?_)
              simp
            · ext v
              rw [List.mem_toFinset, hW]
              simp [cheaper]
          · rw [hW]
            exact ih _ (hU.resolveU hlt.ne _) τ'
              (hz.mono (hτ.trans (hτ₁.trans (hσ'.trans hτ'))))
      · rw [List.length_append, pow_succ, ← hm]
        have := hr₁.1
        have := hr₂.1
        have e : m * (deg n k + 1) = k * n * m + k * k * m + m := by unfold deg; ring
        omega
      · intro P hP
        rcases List.mem_append.1 hP with h | h
        exacts [hr₁.2.1 P h, hr₂.2.1 P h]
      · intro ops W hp hB hlen
        cases hp with
        | nil _ => exact absurd hB hnB
        | @cons _ _ op ops hF hB' hL hp =>
          rw [List.length_cons] at hlen
          cases op with
          | assign i v =>
            obtain ⟨P, hP, hc⟩ := hr₁.2.2 (i, v) (mem_freePairs.2 hL) ops W hp hB (by omega)
            exact ⟨P, List.mem_append_left _ hP, hc⟩
          | resolve i j =>
            obtain ⟨P, hP, hc⟩ := hr₂.2.2 (i, j) (mem_edges.2 hL) ops W hp hB (by omega)
            exact ⟨P, List.mem_append_right _ hP, hc⟩
    · simp only
      have hi : BaseAt U i := by simpa using List.find?_some hfind
      have hpow' : 1 ≤ (deg n k + 1) ^ (depth + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      refine Spec.weaken (c₁ := Mcost k T + 0) ((minH_spec hsfm hf hz U i
        (hU.low_subset i)).bind fun r τ _ hr => spec_ret (P := fun r _ => r.length ≤ 1 ∧
          (∀ P ∈ r, IsKPart P) ∧ Found f Y U (depth + 1) r) ⟨by simp, ?_, ?_⟩)
        ?_ fun _ _ _ h => ⟨h.1.trans hpow', h.2⟩
      · have hr1 := mem_Icc.1 hr.1
        simpa using hU.basePart_isKPart hi hr1.1 hr1.2
      · intro ops W hp _ _
        refine ⟨_, List.mem_singleton_self _, ?_⟩
        rw [hU.cost_basePart hi, hr.2.1]
        exact lam_le_cost hf h0 hY hp.keeps.feasible i
      · refine le_trans ?_ (Nat.le_mul_of_pos_right _ hpow')
        unfold nodeCost; omega

/-! ### The roots -/

lemma mem_tuples {v : Fin k → Fin n} : v ∈ tuples n k ↔ Function.Injective v := by
  simp only [tuples, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
    decide_eq_true_eq, and_iff_right_iff_imp]
  exact fun _ => ⟨finFunctionFinEquiv v, by simp⟩

lemma tuples_length (n k : ℕ) : (tuples n k).length ≤ n ^ k := by
  refine (List.length_filter_le _ _).trans ?_
  simp

lemma mem_root {v : Fin k → Fin n} {w : Fin n} : w ∈ root v i ↔ ∀ j, j ≠ i → v j ≠ w := by
  simp [root]

lemma root_isProfile (hk : 0 < k) {v : Fin k → Fin n} (hv : Function.Injective v) :
    IsProfile (root v) := by
  refine ⟨fun w => ?_, fun i => ⟨v i, ?_⟩⟩
  · by_cases h : ∃ i, v i = w
    · obtain ⟨i, rfl⟩ := h
      exact ⟨i, mem_root.2 fun j hj h => hj (hv h)⟩
    · push Not at h
      exact ⟨⟨0, hk⟩, mem_root.2 fun j _ => h j⟩
  · rw [mem_low]
    intro j hj h
    exact mem_root.1 h i hj.symm rfl

lemma root_feasible {Y : Fin k → Finset (Fin n)} (hY : IsKPart Y) {v : Fin k → Fin n}
    (hv : ∀ i, v i ∈ Y i) : Feasible (root v) Y := by
  intro i w hw
  rw [mem_root]
  rintro j hj rfl
  exact hj (hY.eq_of_mem (hv j) hw)

lemma evalCost_spec (hz : Holds σ z 0) (P : Fin k → Finset (Fin n)) :
    Spec f (evalCost z P) σ (2 * k) fun h τ => Holds τ h (cost f P) := by
  refine (sumQ_spec (O := f) _ σ z 0 hz).weaken (by simp) fun h τ _ hh => ?_
  have e : 0 + (((List.finRange k).map P).map f).sum = cost f P := by
    rw [cost, zero_add, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]; rfl
  rwa [e] at hh

/-- Bound on the number of operations of the search. -/
def searchCost (n k T : ℕ) : ℕ :=
  2 + (n ^ k * (nodeCost n k T * (deg n k + 1) ^ (5 * k ^ 2)) +
    (2 * k + n ^ k * (deg n k + 1) ^ (5 * k ^ 2) * (2 * k + 1)))

/-- The search returns a minimum `k`-partition if the minimum is unique. -/
lemma search_spec (hk : 0 < k) (hsfm : IsSFM sfm T) (hf : Submodular f) (h0 : f ∅ = 0)
    {Y : Fin k → Finset (Fin n)} (hY : IsUniqueMin f Y) :
    Spec f (search sfm k) [] (searchCost n k T) fun P _ => IsMinKPart f P := by
  unfold search
  refine (zero_spec ∅).bind fun z σ _ hz => ?_
  set m := (deg n k + 1) ^ (5 * k ^ 2) with hm
  refine Spec.bind (P := fun r _ => r.length ≤ n ^ k * m ∧ (∀ P ∈ r, IsKPart P) ∧
    ∀ v ∈ tuples n k, Found f Y (root v) (5 * k ^ 2) r) ?_ fun r τ hτ hr => ?_
  · refine (collect_spec (c := nodeCost n k T * m) (m := m) (good := IsKPart)
      (found := fun v r => Found f Y (root v) (5 * k ^ 2) r) ?_ (σ₀ := σ) (tuples n k) ?_ σ
      List.prefix_rfl).weaken (Nat.mul_le_mul_right _ (tuples_length n k))
      fun r _ _ h => ⟨h.1.trans (Nat.mul_le_mul_right _ (tuples_length n k)), h.2⟩
    · intro p r r' h hs ops W hp hB hl
      obtain ⟨P, hP, hc⟩ := h ops W hp hB hl
      exact ⟨P, hs hP, hc⟩
    · intro v hv σ' hσ'
      exact explore_spec hsfm hf h0 hY.1 _ _ (root_isProfile hk (mem_tuples.1 hv)) σ'
        (hz.mono hσ')
  · -- the root given by one vertex of each part of `Y` leads to `Y`
    obtain ⟨hlen, hgood, hfound⟩ := hr
    choose v hv using hY.1.nonempty
    have hvi : Function.Injective v := fun a b h => hY.1.eq_of_mem (hv a) (h ▸ hv b)
    obtain ⟨ops, W, hp, hB, _, hl⟩ := restrict hk hf h0 (root_isProfile hk hvi) hY
      (root_feasible hY.1 hv)
    obtain ⟨P₀, hP₀, hc₀⟩ := hfound v (mem_tuples.2 hvi) ops W hp hB hl.le
    have hmin : ∀ P, IsKPart P → cost f P ≤ cost f P₀ → IsMinKPart f P := fun P hP hc =>
      ⟨hP, fun P' hP' => (hc.trans hc₀).trans (hY.isMin.2 P' hP')⟩
    cases r with
    | nil => simp at hP₀
    | cons P r =>
      simp only
      have hz' := hz.mono hτ
      refine (evalCost_spec hz' P).bind fun h τ' hτ' hh => ?_
      refine (best_spec (c := 2 * k) (x := cost f) (σ₀ := τ')
        (fun P σ' hσ' => evalCost_spec (hz'.mono (hτ'.trans hσ')) P) r P h τ' List.prefix_rfl
        hh).weaken (Nat.mul_le_mul_right _ ?_) fun R _ _ hR => ?_
      · rw [List.length_cons] at hlen; omega
      · refine hmin R ?_ ?_
        · rcases hR.1 with h | h
          · exact h ▸ hgood P List.mem_cons_self
          · exact hgood R (List.mem_cons_of_mem _ h)
        · rcases List.mem_cons.1 hP₀ with h | h
          · exact h ▸ hR.2.1
          · exact hR.2.2 _ h

/-- Normalization runs the program on `f - f(∅)`. -/
lemma normalize_spec {α : Type} (p : Prog (Finset (Fin n)) α) (f : Finset (Fin n) → ℝ) :
    Spec f (normalize p) [] (2 + 2 * p.time fun S => f S - f ∅) fun a _ =>
      a = p.result fun S => f S - f ∅ := by
  unfold normalize
  refine Spec.weaken (c₁ := 1 + (1 + 2 * p.time fun S => f S - f ∅)) ?_ (by omega)
    fun _ _ _ h => h
  refine (spec_queryH ∅).bind fun e σ _ he => ?_
  refine (spec_subH he he).bind fun z τ hτ hz => ?_
  rw [sub_self] at hz
  refine sim_spec (c := 2) (g := fun S => f S - f ∅) (σ₀ := τ) (by omega) ?_ p τ
    List.prefix_rfl [] [] (rep_nil hz)
  intro S σ' hσ'
  exact (spec_queryH S).bind (c₂ := 1) fun a τ' hτ' ha =>
    spec_subH ha (he.mono (hτ.trans (hσ'.trans hτ')))

lemma exists_isKPart (hkn : k ≤ n) (hk : 0 < k) :
    ∃ P : Fin k → Finset (Fin n), IsKPart P := by
  refine ⟨fun i => univ.filter fun v => min v.val (k - 1) = i.val, fun i => ?_, fun i j hij => ?_,
    fun v => ⟨⟨min v.val (k - 1), by omega⟩, by simp⟩⟩
  · refine ⟨⟨i.val, by omega⟩, ?_⟩
    have := i.2
    simp only [mem_filter, mem_univ, true_and]; omega
  · rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact hij (Fin.ext (h1.symm.trans h2))

/-- Correctness and cost of `MinPartition`, for any submodular function minimization program. -/
theorem minPartition_spec (hsfm : IsSFM sfm T) (hf : Submodular f) (hk : 0 < k) (hkn : k ≤ n) :
    IsMinKPart f ((minPartition sfm k).result f) ∧
      (minPartition sfm k).time f ≤ if k = 1 then 0 else 2 * (2 + 2 * searchCost n k T) := by
  unfold minPartition
  split_ifs with h1
  · subst h1
    have hone : ∀ P : Fin 1 → Finset (Fin n), IsKPart P → P = fun _ => univ := by
      intro P hP
      funext i
      ext v
      obtain ⟨j, hj⟩ := hP.cover v
      simpa [Subsingleton.elim i j] using hj
    refine ⟨⟨⟨fun _ => ⟨⟨0, by omega⟩, mem_univ _⟩,
      fun i j hij => absurd (Subsingleton.elim i j) hij, fun v => ⟨0, mem_univ _⟩⟩,
      fun P hP => ?_⟩, le_rfl⟩
    rw [hone P hP]; exact le_rfl
  · -- choose `ε` small enough for the program and for all pairs of partitions
    obtain ⟨ε, ⟨hres, htime⟩, huniq, hε⟩ := ((perturb_spec f psi (normalize (search sfm k))
      [] [] rfl).and ((eventually_unique f k).and
        self_mem_nhdsWithin)).exists
    have hε : 0 < ε := hε
    set g := pert f ε with hg
    have hgs : Submodular g := pert_submodular hf hε
    set g' : Finset (Fin n) → ℝ := fun S => g S - g ∅ with hg'
    have hgs' : Submodular g' := by
      simpa [hg', sub_eq_add_neg] using hgs.add_const (-g ∅)
    have hcost : ∀ P : Fin k → Finset (Fin n), cost g' P = cost g P - k * g ∅ :=
      fun P => cost_sub_const g _ P
    -- the perturbed, normalized function has a unique minimum `k`-partition
    obtain ⟨Y, hY⟩ : ∃ Y : Fin k → Finset (Fin n), IsUniqueMin g' Y := by
      classical
      obtain ⟨P₀, hP₀⟩ := exists_isKPart hkn hk
      obtain ⟨Y, hY, hmin⟩ := (univ.filter fun P : Fin k → Finset (Fin n) => IsKPart P)
        |>.exists_min_image (cost g') ⟨P₀, by simpa using hP₀⟩
      have hY : IsKPart Y := by simpa using hY
      refine ⟨Y, hY, fun P hP hle => (huniq P Y hP hY).1 ?_⟩
      have := hmin P (by simpa using hP)
      have e := le_antisymm hle this
      rw [hcost, hcost] at e
      linarith
    obtain ⟨_, hc, hr⟩ := search_spec hk hsfm hgs' (by simp [hg']) hY
    obtain ⟨_, nc, nr⟩ := normalize_spec (search sfm k) g
    have hmix : mix ε [] [] = [] := rfl
    rw [hmix] at hres htime
    have hfg : (fun S => f S + ε * ((psi S : ℤ) : ℝ)) = g := rfl
    rw [hfg] at hres htime
    refine ⟨?_, ?_⟩
    · have hR : (perturb psi (normalize (search sfm k)) []).result f =
          (search sfm k).result g' := hres.trans nr
      rw [hR]
      have hr' : IsMinKPart g' ((search sfm k).result g') := hr
      refine ⟨hr'.1, fun P hP => (huniq _ P hr'.1 hP).2 ?_⟩
      have := hr'.2 P hP
      rw [hcost, hcost] at this
      linarith
    · refine htime.trans (Nat.mul_le_mul_left _ (nc.trans ?_))
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _

end SubK
