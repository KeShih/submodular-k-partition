import SubK.Steps

/-!
# Bounding the number of assignments

Section 6 of the paper. `exists_forest` and `meets_neighbor` are the forest argument of
Lemma 6.1, `label_count` is the counting of Phase 2 for one label, and `restrict` is
Theorem 1.2.
-/

namespace SubK

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {k : ℕ}
variable {f : Finset V → ℝ} {Y U U' : Fin k → Finset V} {i j : Fin k} {v : V}

/-! ### The forest of Lemma 6.1 -/

/-- The overlap graph `G(U)`. -/
def fullG (U : Fin k → Finset V) : SimpleGraph (Fin k) where
  Adj a b := a ≠ b ∧ ¬ Disjoint (U a) (U b)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hd => h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma fullG_mono (hle : ∀ i, U' i ⊆ U i) : fullG U' ≤ fullG U :=
  fun a b h => ⟨h.1, fun hd => h.2 (hd.mono (hle a) (hle b))⟩

/-- `F ∩ G(U)` spans every component of `G(U)`. -/
def SpansAt (F : SimpleGraph (Fin k)) (U : Fin k → Finset V) : Prop :=
  ∀ a b, (fullG U).Reachable a b → (F ⊓ fullG U).Reachable a b

/-- `F` spans at every profile of a sequence of steps. -/
def Spans (f : Finset V → ℝ) (F : SimpleGraph (Fin k)) :
    (Fin k → Finset V) → List (Op V k) → Prop
  | U, [] => SpansAt F U
  | U, op :: ops => SpansAt F U ∧ Spans f F (applyOp f U op) ops

lemma SpansAt.mono {F F' : SimpleGraph (Fin k)} (h : SpansAt F U) (hF : F ≤ F') :
    SpansAt F' U := fun a b hab => (h a b hab).mono (inf_le_inf_right _ hF)

lemma Spans.mono {F F' : SimpleGraph (Fin k)} {ops : List (Op V k)} (h : Spans f F U ops)
    (hF : F ≤ F') : Spans f F' U ops := by
  induction ops generalizing U with
  | nil => exact SpansAt.mono h hF
  | cons op ops ih => exact ⟨h.1.mono hF, ih h.2⟩

/-- Working backwards, one forest spans all the graphs of the sequence. -/
lemma exists_forest (f : Finset V → ℝ) (U : Fin k → Finset V) (ops : List (Op V k)) :
    ∃ F ≤ fullG U, F.IsAcyclic ∧ Spans f F U ops := by
  induction ops generalizing U with
  | nil =>
    obtain ⟨F, h1, h2, h3⟩ := (fullG U).exists_isAcyclic_reachable_eq_le
    refine ⟨F, h1, h2, fun a b hab => ?_⟩
    rw [inf_eq_left.2 h1, h3]; exact hab
  | cons op ops ih =>
    obtain ⟨F', g1, g2, g3⟩ := ih (applyOp f U op)
    obtain ⟨F, h0, h1, h2, h3⟩ := (fullG U).exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic
      (g1.trans (fullG_mono (applyOp_le f U op))) g2
    refine ⟨F, h1, h2, fun a b hab => ?_, g3.mono h0⟩
    rw [inf_eq_left.2 h1, h3]; exact hab

/-- A walk of `G(U)` avoiding `i` is a walk of `G(U) - i`. -/
lemma reach_of_walk {G : SimpleGraph (Fin k)} (hG : G ≤ fullG U) {a b : Fin k}
    (p : G.Walk a b) (hp : i ∉ p.support) : (ovG U i).Reachable a b := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj p ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hp
    have h := hG hadj
    refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) (ih hp.2)
    exact ⟨h.1, fun h' => hp.1 h'.symm, fun h' => hp.2 (h' ▸ p.start_mem_support), h.2⟩

/-- A member of `𝒜_i` meeting `U_i` contains a neighbour of `i` in the forest. -/
lemma meets_neighbor {F : SimpleGraph (Fin k)} (hF : SpansAt F U) {B : Finset V}
    (hB : B ∈ fam U i) (hd : ¬ Disjoint B (U i)) : ∃ j, F.Adj i j ∧ comp U i j = B := by
  obtain ⟨v, hvB, hvi⟩ := Finset.not_disjoint_iff.1 hd
  have hB' := hvB
  rw [eq_biUnion_labs hB, mem_biUnion] at hB'
  obtain ⟨l, hl, hvl⟩ := hB'
  have hli := (mem_labs.1 hl).1
  have hadj : (fullG U).Adj i l := ⟨hli.symm, fun h => Finset.disjoint_left.1 h hvi hvl⟩
  obtain ⟨p, hp⟩ := (hF i l hadj.reachable).exists_isPath
  cases p with
  | nil => exact absurd rfl hli
  | cons h q =>
    rename_i j
    have hq := (SimpleGraph.Walk.cons_isPath_iff _ _).1 hp
    exact ⟨j, h.1, (comp_congr (reach_of_walk inf_le_right q hq.2)).trans (mem_labs.1 hl).2⟩

open Classical in
/-- The neighbours of `i` in the forest. -/
noncomputable def nbr (F : SimpleGraph (Fin k)) (i : Fin k) : Finset (Fin k) :=
  univ.filter fun j => F.Adj i j

/-- The number of components of `G(U) - i` meeting the forest neighbours of `i`. -/
noncomputable def cnt (F : SimpleGraph (Fin k)) (U : Fin k → Finset V) (i : Fin k) : ℕ :=
  ((nbr F i).image (comp U i)).card

lemma mem_nbr {F : SimpleGraph (Fin k)} : j ∈ nbr F i ↔ F.Adj i j := by simp [nbr]

lemma cnt_le (F : SimpleGraph (Fin k)) (U : Fin k → Finset V) (i : Fin k) :
    cnt F U i ≤ (nbr F i).card := card_image_le

lemma card_image_refine {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (s : Finset α)
    (g : α → β) (g' : α → γ) (h : ∀ a ∈ s, ∀ b ∈ s, g' a = g' b → g a = g b) :
    (s.image g).card ≤ (s.image g').card ∧
      (∀ a ∈ s, ∀ b ∈ s, g a = g b → g' a ≠ g' b → (s.image g).card < (s.image g').card) := by
  classical
  have key : ∃ φ : γ → Option β, ∀ a ∈ s, φ (g' a) = some (g a) := by
    refine ⟨fun c => if h : ∃ a ∈ s, g' a = c then some (g h.choose) else none, fun a ha => ?_⟩
    have hex : ∃ b ∈ s, g' b = g' a := ⟨a, ha, rfl⟩
    simp only
    rw [dif_pos hex]
    exact congrArg some (h _ hex.choose_spec.1 _ ha hex.choose_spec.2)
  obtain ⟨φ, hφ⟩ := key
  have e : (s.image g).card = ((s.image g').image φ).card := by
    rw [← card_image_of_injective (s.image g) (Option.some_injective β), image_image, image_image]
    congr 1
    exact image_congr fun a ha => (hφ a ha).symm
  refine ⟨e ▸ card_image_le, fun a ha b hb hab hne => ?_⟩
  refine lt_of_le_of_ne (e ▸ card_image_le) fun heq => hne ?_
  rw [e] at heq
  refine card_image_iff.1 heq (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) ?_
  rw [hφ a ha, hφ b hb, hab]

lemma comp_eq_of_comp_eq (hU' : IsProfile U') (hle : ∀ i, U' i ⊆ U i) {a b : Fin k}
    (ha : a ≠ i) (hb : b ≠ i) (h : comp U' i a = comp U' i b) : comp U i a = comp U i b :=
  comp_congr (((hU'.comp_eq_iff ha hb).1 h).mono (ovG_mono hle i))

lemma nbr_ne {F : SimpleGraph (Fin k)} (h : j ∈ nbr F i) : j ≠ i := (mem_nbr.1 h).ne'

lemma cnt_mono (hU' : IsProfile U') (hle : ∀ i, U' i ⊆ U i) (F : SimpleGraph (Fin k))
    (i : Fin k) : cnt F U i ≤ cnt F U' i :=
  (card_image_refine _ _ _ fun _ ha _ hb h =>
    comp_eq_of_comp_eq hU' hle (nbr_ne ha) (nbr_ne hb) h).1

/-- Lemma 6.1: if the count does not increase, no component splits into two meeting `U'_i`. -/
lemma no_split (hU' : IsProfile U') (hle : ∀ i, U' i ⊆ U i) {F : SimpleGraph (Fin k)}
    (hF' : SpansAt F U') (hc : ¬ cnt F U i < cnt F U' i) :
    ∀ A ∈ fam U i, ∀ B ∈ sub U' i A, ∀ B' ∈ sub U' i A,
      ¬ Disjoint B (U' i) → ¬ Disjoint B' (U' i) → B = B' := by
  intro A hA B hB B' hB' hd hd'
  obtain ⟨a, ha, rfl⟩ := meets_neighbor hF' (mem_sub.1 hB).1 hd
  obtain ⟨b, hb, rfl⟩ := meets_neighbor hF' (mem_sub.1 hB').1 hd'
  by_contra hne
  refine hc ((card_image_refine (nbr F i) (comp U i) (comp U' i) fun _ ha _ hb h =>
    comp_eq_of_comp_eq hU' hle (nbr_ne ha) (nbr_ne hb) h).2 a (mem_nbr.2 ha) b (mem_nbr.2 hb)
      ?_ hne)
  rw [(hU'.comp_subset_iff hle hA ha.ne').1 (mem_sub.1 hB).2,
    (hU'.comp_subset_iff hle hA hb.ne').1 (mem_sub.1 hB').2]

lemma cnt_pos {F : SimpleGraph (Fin k)} (hF : SpansAt F U) (hv : v ∈ U i \ low U i) :
    0 < cnt F U i := by
  rw [mem_sdiff, not_mem_low_iff] at hv
  obtain ⟨hvi, A, hA, hvA⟩ := hv
  obtain ⟨j, hj, _⟩ := meets_neighbor hF hA fun h => Finset.disjoint_left.1 h hvA hvi
  exact card_pos.2 ⟨_, mem_image_of_mem _ (mem_nbr.2 hj)⟩

/-- A forest on `k ≥ 1` labels has degree sum at most `2(k-1)`. -/
lemma sum_nbr_le {F : SimpleGraph (Fin k)} (hF : F.IsAcyclic) (hk : 0 < k) :
    ∑ i, (nbr F i).card ≤ 2 * (k - 1) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨T, hFT, _, hT⟩ :=
    (SimpleGraph.connected_top (V := Fin k)).exists_isTree_le_of_le_of_isAcyclic le_top hF
  have h1 : ∑ i, (nbr F i).card ≤ ∑ i, T.degree i := by
    refine sum_le_sum fun i _ => ?_
    rw [← T.card_neighborFinset_eq_degree]
    exact card_le_card fun j hj => by
      rw [SimpleGraph.mem_neighborFinset]; exact hFT (mem_nbr.1 hj)
  have h2 := hT.card_edgeFinset
  rw [Fintype.card_fin] at h2
  rw [T.sum_degrees_eq_twice_card_edges] at h1
  omega

/-! ### Phase 1 -/

/-- Phase 1: assign the labels of a set of pairs `(i, v)` with `v ∈ Y_i`. -/
lemma phase_one (f : Finset V → ℝ) (hY : IsKPart Y) (S : Finset (Fin k × V))
    (hS : ∀ p ∈ S, p.2 ∈ Y p.1) (U : Fin k → Finset V) (hF : Feasible U Y) :
    ∃ ops : List (Op V k), Keeps f Y U ops ∧
      ops.countP Op.isAssign ≤ (S.filter fun p => p.2 ∉ low U p.1).card ∧
      ∀ p ∈ S, p.2 ∈ low (run f U ops) p.1 := by
  induction S using Finset.induction_on generalizing U with
  | empty => exact ⟨[], hF, by simp, by simp⟩
  | insert a S ha ih =>
    have hS' := fun p hp => hS p (mem_insert_of_mem hp)
    by_cases hl : a.2 ∈ low U a.1
    · obtain ⟨ops, h1, h2, h3⟩ := ih hS' U hF
      refine ⟨ops, h1, h2.trans (card_le_card (filter_subset_filter _ (subset_insert _ _))), ?_⟩
      intro p hp
      rcases mem_insert.1 hp with rfl | hp
      · exact low_mono (run_le f U ops) _ hl
      · exact h3 p hp
    · have haY := hS a (mem_insert_self _ _)
      obtain ⟨ops, h1, h2, h3⟩ := ih hS' (applyOp f U (.assign a.1 a.2))
        (feasible_assignU hF hY haY)
      refine ⟨.assign a.1 a.2 :: ops, ⟨hF, mem_sdiff.2 ⟨hF _ haY, hl⟩, h1⟩, ?_, ?_⟩
      · rw [List.countP_cons, filter_insert, if_pos hl, card_insert_of_notMem]
        · have : (S.filter fun p => p.2 ∉ low (applyOp f U (.assign a.1 a.2)) p.1) ⊆
              S.filter fun p => p.2 ∉ low U p.1 := by
            intro p hp
            rw [mem_filter] at *
            exact ⟨hp.1, fun h => hp.2 (low_mono (applyOp_le f U _) _ h)⟩
          have := card_le_card this
          simp only [Op.isAssign, if_true]
          omega
        · exact fun h => ha (mem_filter.1 h).1
      · intro p hp
        rcases mem_insert.1 hp with rfl | hp
        · exact low_mono (run_le f _ ops) _ (mem_low_assignU U _ _)
        · exact h3 p hp

/-! ### Phase 2 -/

/-- The sequences of steps produced by Phase 2: labels are only assigned when resolving any
overlap would discard `Y`, and the assignment attains `σ`. -/
def Phase2 (f : Finset V → ℝ) (Y : Fin k → Finset V) :
    (Fin k → Finset V) → List (Op V k) → Prop
  | U, [] => Feasible U Y ∧ Base U
  | U, op :: ops => Feasible U Y ∧ ¬ Base U ∧ Legal U op ∧
      (∀ i v, op = .assign i v → Stuck f Y U ∧ v ∈ Y i \ low U i ∧
        sigma f Y U = sCost f Y U i - delta f U i v) ∧
      Phase2 f Y (applyOp f U op) ops

lemma Phase2.feasible {ops : List (Op V k)} (h : Phase2 f Y U ops) : Feasible U Y := by
  cases ops with
  | nil => exact h.1
  | cons => exact h.1

lemma Phase2.keeps {ops : List (Op V k)} (h : Phase2 f Y U ops) : Keeps f Y U ops := by
  induction ops generalizing U with
  | nil => exact h.1
  | cons op ops ih => exact ⟨h.1, h.2.2.1, ih h.2.2.2.2⟩

lemma Phase2.base {ops : List (Op V k)} (h : Phase2 f Y U ops) : Base (run f U ops) := by
  induction ops generalizing U with
  | nil => exact h.2
  | cons op ops ih => exact ih h.2.2.2.2

/-- Phase 2 can always be carried out, and it terminates. -/
lemma exists_phase2 (f : Finset V → ℝ) (hY : IsKPart Y) (hk : 0 < k) (U : Fin k → Finset V)
    (hF : Feasible U Y) : ∃ ops, Phase2 f Y U ops := by
  induction hn : ∑ l, (U l).card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    by_cases hB : Base U
    · exact ⟨[], hF, hB⟩
    by_cases hR : ∃ i j, i < j ∧ ¬ Disjoint (U i) (U j) ∧
        Feasible (resolveU U i j (cheaper f U i j)) Y
    · obtain ⟨i, j, hij, hd, hF'⟩ := hR
      have hL : Legal U (.resolve i j) := ⟨hij, hd⟩
      obtain ⟨ops, h⟩ := ih _ (hn ▸ hL.card_lt f) _ hF' rfl
      exact ⟨.resolve i j :: ops, hF, hB, hL, by simp, h⟩
    · push Not at hR
      have hS : Stuck f Y U := by
        intro i j hij hd
        rcases lt_or_gt_of_ne hij with h | h
        · exact stuck_of_not_feasible hF hij (hR i j h hd)
        · exact (stuck_of_not_feasible hF hij.symm (hR j i h fun h' => hd h'.symm)).symm
      obtain ⟨⟨i, v⟩, hp, hmin⟩ := exists_minOn
        (fun p : Fin k × V => sCost f Y U p.1 - delta f U p.1 p.2) (pairs_nonempty hY hk hB)
      have hp := mem_pairs.1 hp
      simp only at hp hmin
      have hL : Legal U (.assign i v) :=
        mem_sdiff.2 ⟨hF i (mem_sdiff.1 hp).1, (mem_sdiff.1 hp).2⟩
      obtain ⟨ops, h⟩ := ih _ (hn ▸ hL.card_lt f) _
        (feasible_assignU hF hY (mem_sdiff.1 hp).1) rfl
      refine ⟨.assign i v :: ops, hF, hB, hL, ?_, h⟩
      rintro i' v' h'
      cases h'
      exact ⟨hS, hp, hmin.symm⟩

/-- The strict upper bound (5), required at every later profile. -/
def UpperAt (f : Finset V → ℝ) (Y U₀ : Fin k → Finset V) : Prop :=
  ∀ U, IsProfile U → Feasible U Y → (∀ l, U l ⊆ U₀ l) → ∀ i, low U i ≠ Y i →
    0 < deficit U i → cost f Y - lam f U i < deficit U i * sCost f Y U i

/-- The state of the backward induction at the profile `W` just before an assignment of `i`,
with `r` assignments of `i` remaining. The natural number `p` counts consecutive pairs of
assignments in the current sublist with the same deficit. -/
def CountState (f : Finset V → ℝ) (Y : Fin k → Finset V) (F : SimpleGraph (Fin k))
    (i : Fin k) (U : Fin k → Finset V) (r : ℕ) : Prop :=
  ∃ (W : Fin k → Finset V) (p : ℕ), IsProfile W ∧ Feasible W Y ∧ (∀ l, W l ⊆ U l) ∧
    SpansAt F W ∧ 0 < cnt F W i ∧ (Y i \ low W i).Nonempty ∧ p < deficit W i ∧
    r + cnt F W i * (k - 2) ≤ (nbr F i).card * (k - 2) + p + deficit W i ∧
    p * sCost f Y W i + ((deficit W i : ℝ) - p) * sigma f Y W ≤ cost f Y - lam f W i

/-- The backward induction of Section 6 for a fixed label `i`. -/
lemma label_count (hf : Submodular f) (h0 : f ∅ = 0) (hY : IsMinKPart f Y)
    {U₀ : Fin k → Finset V} (hup : UpperAt f Y U₀) {F : SimpleGraph (Fin k)} (i : Fin k)
    (ops : List (Op V k)) (U : Fin k → Finset V) (hU : IsProfile U) (hle₀ : ∀ l, U l ⊆ U₀ l)
    (h : Phase2 f Y U ops) (hF : Spans f F U ops) :
    ops.countP (Op.isAssignOf i) = 0 ∨
      CountState f Y F i U (ops.countP (Op.isAssignOf i)) := by
  induction ops generalizing U with
  | nil => simp
  | cons op ops ih =>
    obtain ⟨hfe, hB, hL, hop, hrest⟩ := h
    have hle := applyOp_le f U op
    have hU' : IsProfile (applyOp f U op) := hU.of_feasible hY.1 hle hrest.feasible
    have ih := ih _ hU' (fun l => (hle l).trans (hle₀ l)) hrest hF.2
    rw [List.countP_cons]
    by_cases hi : op.isAssignOf i = true
    · -- the current step assigns `i`
      rw [if_pos hi]
      obtain ⟨v, rfl⟩ : ∃ v, op = .assign i v := by
        cases op with
        | assign j v =>
          have : j = i := by simpa [Op.isAssignOf] using hi
          exact ⟨v, by rw [this]⟩
        | resolve a b => simp [Op.isAssignOf] at hi
      obtain ⟨hS, hv, hσ⟩ := hop i v rfl
      right
      have hBi : ¬ BaseAt U i := fun h => hB ⟨i, h⟩
      have hd := deficit_pos hBi
      have hdk := deficit_le U i
      have hg := gap hf h0 hY hU hfe hS i
      have hc := cnt_pos hF.1 hL
      have hcD := cnt_le F U i
      have hne : low U i ≠ Y i := fun h => by
        rw [h, sdiff_self] at hv; simp at hv
      have hupU := hup U hU hfe hle₀ i hne hd
      rcases ih with hr | ⟨W, p', hW, hWF, hWle, hWS, hWc, hWne, hp', hr', hgap'⟩
      · -- last assignment of `i`
        refine ⟨U, 0, hU, hfe, fun _ => Subset.refl _, hF.1, hc, ⟨v, hv⟩, hd, ?_, ?_⟩
        · rw [hr]
          have := Nat.mul_le_mul_right (k - 2) hcD
          omega
        · simpa using hg
      · have hWU : ∀ l, W l ⊆ U l := fun l => (hWle l).trans (hle l)
        have hcm := cnt_mono hW hWU F i
        have hdm := hW.deficit_mono hWU i
        by_cases hcc : cnt F U i < cnt F W i
        · -- a new sublist starts at the next assignment of `i`
          refine ⟨U, 0, hU, hfe, fun _ => Subset.refl _, hF.1, hc, ⟨v, hv⟩, hd, ?_, ?_⟩
          · have h1 : (cnt F U i + 1) * (k - 2) ≤ cnt F W i * (k - 2) :=
              Nat.mul_le_mul_right _ hcc
            rw [add_mul, one_mul] at h1
            omega
          · simpa using hg
        · have hcE : cnt F U i = cnt F W i := le_antisymm hcm (not_lt.1 hcc)
          have hs := sCost_mono (f := f) hWU hWne
          obtain ⟨w, hw⟩ := hWne
          have hσm := sigma_mono hf h0 hY hU hW hWU hWF ⟨(i, w), mem_pairs.2 hw⟩
          have hp'R : (p' : ℝ) + 1 ≤ deficit W i := by exact_mod_cast hp'
          have hgap : p' * sCost f Y U i + ((deficit W i : ℝ) - p') * sigma f Y U ≤
              cost f Y - lam f W i := by
            refine le_trans (add_le_add ?_ ?_) hgap'
            · exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
            · exact mul_le_mul_of_nonneg_left hσm (by linarith)
          by_cases hdd : deficit U i = deficit W i
          · -- the deficit is unchanged
            have hvW : v ∈ low W i := low_mono hWle i (mem_low_assignU U i v)
            have hst := lam_step hf h0 hW hWU hvW
            rw [← hdd] at hgap hp' hr' hp'R
            have hnew : ((p' + 1 : ℕ) : ℝ) * sCost f Y U i +
                ((deficit U i : ℝ) - (p' + 1 : ℕ)) * sigma f Y U ≤ cost f Y - lam f U i := by
              push_cast; linarith
            refine ⟨U, p' + 1, hU, hfe, fun _ => Subset.refl _, hF.1, hc, ⟨v, hv⟩, ?_, ?_, hnew⟩
            · -- strictness of the upper bound
              rcases lt_or_eq_of_le (Nat.succ_le_of_lt hp') with h | h
              · exact h
              · exfalso
                rw [Nat.succ_eq_add_one] at h
                rw [h] at hnew
                linarith
            · rw [hcE]; omega
          · -- the deficit drops
            have hlt : deficit W i < deficit U i := lt_of_le_of_ne hdm (Ne.symm hdd)
            have hgr := growth hf h0 hY hU hW hWU hWF i (sigma f Y U)
              (fun j l hjl _ _ hd => hS.exists_set hf h0 hY hU hfe hjl hd)
              (no_split hW hWU hWS hcc)
            refine ⟨U, p', hU, hfe, fun _ => Subset.refl _, hF.1, hc, ⟨v, hv⟩, by omega, ?_, ?_⟩
            · rw [hcE]; omega
            · linarith
    · rw [if_neg hi, add_zero]
      rcases ih with h | ⟨W, p, hW, hWF, hWle, hrest'⟩
      · exact Or.inl h
      · exact Or.inr ⟨W, p, hW, hWF, fun l => (hWle l).trans (hle l), hrest'⟩

lemma sum_countP_isAssignOf (ops : List (Op V k)) :
    ∑ i, ops.countP (Op.isAssignOf i) = ops.countP Op.isAssign := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    simp only [List.countP_cons, sum_add_distrib, ih]
    congr 1
    cases op <;> simp [Op.isAssignOf, Op.isAssign]

/-- Phase 2 makes at most `2(k-1)(k-2) + k(k-2)` assignments. -/
lemma phase2_count (hf : Submodular f) (h0 : f ∅ = 0) (hY : IsMinKPart f Y) (hk : 0 < k)
    (hU : IsProfile U) (hup : UpperAt f Y U) {ops : List (Op V k)} (h : Phase2 f Y U ops) :
    ops.countP Op.isAssign ≤ 2 * (k - 1) * (k - 2) + k * (k - 2) := by
  obtain ⟨F, _, hac, hF⟩ := exists_forest f U ops
  have h1 : ∀ i, ops.countP (Op.isAssignOf i) ≤ (nbr F i).card * (k - 2) + (k - 2) := by
    intro i
    rcases label_count hf h0 hY hup i ops U hU (fun _ => Subset.refl _) h hF with h | h
    · omega
    · obtain ⟨W, p, _, _, _, _, hc, _, hp, hr, _⟩ := h
      have hd := deficit_le W i
      have : 1 * (k - 2) ≤ cnt F W i * (k - 2) := Nat.mul_le_mul_right _ hc
      omega
  rw [← sum_countP_isAssignOf]
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [sum_add_distrib, ← sum_mul]
  refine Nat.add_le_add (Nat.mul_le_mul_right _ (sum_nbr_le hac hk)) ?_
  simp

/-! ### Theorem 1.2 -/

/-- A path of the search tree: available steps from non-base profiles, all keeping `Y`
feasible. -/
inductive Path (f : Finset V → ℝ) (Y : Fin k → Finset V) :
    (Fin k → Finset V) → List (Op V k) → (Fin k → Finset V) → Prop
  | nil {U₁ : Fin k → Finset V} (hF : Feasible U₁ Y) : Path f Y U₁ [] U₁
  | cons {U₁ W : Fin k → Finset V} {op : Op V k} {ops : List (Op V k)} (hF : Feasible U₁ Y)
      (hB : ¬ Base U₁) (hL : Legal U₁ op) (h : Path f Y (applyOp f U₁ op) ops W) :
      Path f Y U₁ (op :: ops) W

/-- Cut a sequence of steps at the first base case. -/
lemma Keeps.truncate {ops : List (Op V k)} (h : Keeps f Y U ops) (hB : Base (run f U ops)) :
    ∃ ops' W, Path f Y U ops' W ∧ Base W ∧ ops'.countP Op.isAssign ≤ ops.countP Op.isAssign := by
  induction ops generalizing U with
  | nil => exact ⟨[], U, .nil h, hB, le_rfl⟩
  | cons op ops ih =>
    by_cases hBU : Base U
    · exact ⟨[], U, .nil h.1, hBU, by simp⟩
    · obtain ⟨ops', W, h1, h2, h3⟩ := ih h.2.2 hB
      refine ⟨op :: ops', W, .cons h.1 hBU h.2.1 h1, h2, ?_⟩
      rw [List.countP_cons, List.countP_cons]; omega

lemma Path.keeps {ops : List (Op V k)} {W : Fin k → Finset V} (h : Path f Y U ops W) :
    Keeps f Y U ops := by
  induction h with
  | nil hF => exact hF
  | cons hF _ hL _ ih => exact ⟨hF, hL, ih⟩

/-- **Theorem 1.2.** Let `f` be submodular with `f ∅ = 0`, let `U` be a profile, and let `Y` be a
feasible labeling of the unique minimum `k`-partition. Some sequence of steps keeps `Y` feasible
until the base case is reached, makes at most `4k²` assignments, and has length less than
`5k²`. -/
theorem restrict (hk : 0 < k) (hf : Submodular f) (h0 : f ∅ = 0) (hU : IsProfile U)
    (hY : IsUniqueMin f Y) (hF : Feasible U Y) :
    ∃ ops W, Path f Y U ops W ∧ Base W ∧ ops.countP Op.isAssign ≤ 4 * k ^ 2 ∧
      ops.length < 5 * k ^ 2 := by
  have main : ∃ ops W, Path f Y U ops W ∧ Base W ∧ ops.countP Op.isAssign ≤ 4 * k ^ 2 := by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · refine ⟨[], U, .nil hF, ⟨⟨0, hk⟩, fun v a b _ _ _ _ => ?_⟩, by simp⟩
      exact Fin.ext (by omega)
    obtain ⟨H, hHY, hHc, hH⟩ := exists_initial_sets hf h0 hY hU hF hk2
    let S : Finset (Fin k × V) := univ.filter fun p => p.2 ∈ H p.1
    have hSmem : ∀ p, p ∈ S ↔ p.2 ∈ H p.1 := fun p => by simp [S]
    obtain ⟨ops₁, a1, a2, a3⟩ := phase_one f hY.1 S
      (fun p hp => hHY _ ((hSmem p).1 hp)) U hF
    have hcard : (S.filter fun p => p.2 ∉ low U p.1).card ≤ k * (k - 2) := by
      have : (S.filter fun p => p.2 ∉ low U p.1).card = ∑ i, (H i \ low U i).card := by
        rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => by simp)]
        refine sum_congr rfl fun i _ => ?_
        refine card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          rw [mem_filter, mem_filter, hSmem] at hp
          obtain ⟨⟨h1, h2⟩, rfl⟩ := hp
          exact mem_sdiff.2 ⟨h1, h2⟩
        · intro p hp q hq h
          rw [mem_filter] at hp hq
          exact Prod.ext (hp.2.trans hq.2.symm) h
        · intro v hv
          rw [mem_sdiff] at hv
          exact ⟨(i, v), by rw [mem_filter, mem_filter, hSmem]; exact ⟨⟨hv.1, hv.2⟩, rfl⟩, rfl⟩
      rw [this]
      exact (sum_le_sum fun i _ => hHc i).trans (by simp)
    have hFr : Feasible (run f U ops₁) Y := by
      clear a2 a3
      induction ops₁ generalizing U with
      | nil => exact a1
      | cons op ops ih =>
        exact ih (hU.of_feasible hY.1 (applyOp_le f U op) a1.2.2.feasible) a1.2.2.feasible
          (fun i => (card_le_card (sdiff_subset_sdiff (Subset.refl _)
            (low_mono (applyOp_le f U op) i))).trans (hHc i)) a1.2.2
          ((card_le_card fun p hp => by
            rw [mem_filter] at *
            exact ⟨hp.1, fun h => hp.2 (low_mono (applyOp_le f U op) _ h)⟩).trans hcard)
    have hUr : IsProfile (run f U ops₁) := hU.of_feasible hY.1 (run_le f U ops₁) hFr
    have hup : UpperAt f Y (run f U ops₁) := fun W hW hWF hWle i hne hd =>
      hH W hW hWF (fun l v hv => low_mono hWle l (a3 (l, v) ((hSmem _).2 hv))) i hne hd
    obtain ⟨ops₂, hP⟩ := exists_phase2 f hY.1 hk _ hFr
    have hc2 := phase2_count hf h0 hY.isMin hk hUr hup hP
    obtain ⟨ops, W, b1, b2, b3⟩ := (a1.append hP.keeps).truncate
      (by rw [run_append]; exact hP.base)
    refine ⟨ops, W, b1, b2, b3.trans ?_⟩
    rw [List.countP_append]
    refine (Nat.add_le_add (a2.trans hcard) hc2).trans ?_
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
    nlinarith
  obtain ⟨ops, W, h1, h2, h3⟩ := main
  refine ⟨ops, W, h1, h2, h3, ?_⟩
  have h4 := h1.keeps.countP_resolve_le.trans (overlaps_card_le U)
  have h5 : ops.length = ops.countP Op.isAssign + ops.countP (fun op => !op.isAssign) := by
    rw [List.length_eq_countP_add_countP Op.isAssign]
    congr 1
    exact List.countP_congr fun op _ => by simp
  have h6 : k.choose 2 < k ^ 2 := by
    rw [Nat.choose_two_right]
    refine lt_of_le_of_lt (Nat.div_le_self _ _) ?_
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hk
  omega

end SubK
