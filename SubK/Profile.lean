import SubK.Basic

/-!
# Profiles, overlap graphs and the lower bounds `λ_i`

Section 3.1 of the paper: profiles `U`, forced sets `L_i` (`low U i`), the graph `G(U) - i`
(`ovG U i`), the families `𝒜_i` (`fam U i`), `h_i`, `λ_i` (`lam`), `Δ_i` (`delta`), the deficit
`d_i` (`deficit`), and the structural facts used in Section 3.2.
-/

namespace SubK

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {k : ℕ}

/-- `L_i`: the vertices allowing only the label `i`. -/
def low (U : Fin k → Finset V) (i : Fin k) : Finset V :=
  univ.filter fun v => ∀ j, j ≠ i → v ∉ U j

/-- A profile: every vertex allows a label, and every label is forced at some vertex. -/
structure IsProfile (U : Fin k → Finset V) : Prop where
  cover : ∀ v, ∃ i, v ∈ U i
  low_nonempty : ∀ i, (low U i).Nonempty

/-- A labeled `k`-partition `P` is feasible for `U`. -/
def Feasible (U P : Fin k → Finset V) : Prop := ∀ i, P i ⊆ U i

/-- The overlap graph with the label `i` isolated, i.e. `G(U) - i`. -/
def ovG (U : Fin k → Finset V) (i : Fin k) : SimpleGraph (Fin k) where
  Adj a b := a ≠ b ∧ a ≠ i ∧ b ≠ i ∧ ¬ Disjoint (U a) (U b)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, fun hd => h.2.2.2 hd.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (U : Fin k → Finset V) (i : Fin k) : DecidableRel (ovG U i).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ a ≠ i ∧ b ≠ i ∧ ¬ Disjoint (U a) (U b)))

/-- The labels in the component of `j` in `G(U) - i`. -/
def cls (U : Fin k → Finset V) (i j : Fin k) : Finset (Fin k) :=
  univ.filter fun l => (ovG U i).Reachable j l

/-- The union of the sets `U_l` over the component of `j` in `G(U) - i`. -/
def comp (U : Fin k → Finset V) (i j : Fin k) : Finset V := (cls U i j).biUnion U

/-- The family `𝒜_i`. -/
def fam (U : Fin k → Finset V) (i : Fin k) : Finset (Finset V) := (univ.erase i).image (comp U i)

/-- The labels whose component has union `A`. -/
def labs (U : Fin k → Finset V) (i : Fin k) (A : Finset V) : Finset (Fin k) :=
  (univ.erase i).filter fun l => comp U i l = A

/-- The function `h_i`. -/
def hfun (f : Finset V → ℝ) (U : Fin k → Finset V) (i : Fin k) (Q : Finset V) : ℝ :=
  f Q + ∑ A ∈ fam U i, f (A \ Q)

/-- The lower bound `λ_i`. -/
noncomputable def lam (f : Finset V → ℝ) (U : Fin k → Finset V) (i : Fin k) : ℝ :=
  minOn (Icc (low U i) (U i)) (hfun f U i)

/-- The assignment cost `Δ_i(v)`. -/
noncomputable def delta (f : Finset V → ℝ) (U : Fin k → Finset V) (i : Fin k) (v : V) : ℝ :=
  minOn (Icc (insert v (low U i)) (U i)) (hfun f U i) - lam f U i

/-- The deficit `d_i = k - 1 - |𝒜_i|`. -/
def deficit (U : Fin k → Finset V) (i : Fin k) : ℕ := k - 1 - (fam U i).card

/-- The base case holds for the label `i`: every vertex allows at most one label other than `i`. -/
def BaseAt (U : Fin k → Finset V) (i : Fin k) : Prop :=
  ∀ v a b, v ∈ U a → v ∈ U b → a ≠ i → b ≠ i → a = b

/-- The base case. -/
def Base (U : Fin k → Finset V) : Prop := ∃ i, BaseAt U i

/-! ### Forced sets -/

variable {U U' P : Fin k → Finset V} {i j l : Fin k} {v : V} {f : Finset V → ℝ}

lemma mem_low : v ∈ low U i ↔ ∀ j, j ≠ i → v ∉ U j := by simp [low]

lemma IsProfile.low_subset (hU : IsProfile U) (i : Fin k) : low U i ⊆ U i := by
  intro v hv
  obtain ⟨j, hj⟩ := hU.cover v
  by_cases h : j = i
  · exact h ▸ hj
  · exact absurd hj (mem_low.1 hv j h)

lemma IsProfile.low_mem_unique (hv : v ∈ low U i) (hj : v ∈ U j) : j = i := by
  by_contra h; exact mem_low.1 hv j h hj

lemma IsKPart.low_eq (hP : IsKPart P) (i : Fin k) : low P i = P i := by
  ext v
  rw [mem_low]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := hP.cover v
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact absurd hj (h j hji)
  · intro h j hj hv
    exact hj (hP.eq_of_mem hv h)

lemma IsKPart.isProfile (hP : IsKPart P) : IsProfile P :=
  ⟨hP.cover, fun i => by rw [hP.low_eq]; exact hP.nonempty i⟩

/-- Deleting labels enlarges the forced sets. -/
lemma low_mono (h : ∀ i, U' i ⊆ U i) (i : Fin k) : low U i ⊆ low U' i := by
  intro v hv
  rw [mem_low] at *
  exact fun j hj hvj => hv j hj (h j hvj)

lemma Feasible.low_subset (hP : IsKPart P) (h : Feasible U P) (i : Fin k) : low U i ⊆ P i := by
  rw [← hP.low_eq i]; exact low_mono h i

/-- Deleting labels keeps a profile as long as some `k`-partition stays feasible. -/
lemma IsProfile.of_feasible (hU : IsProfile U) (hP : IsKPart P) (hle : ∀ i, U' i ⊆ U i)
    (h : Feasible U' P) : IsProfile U' :=
  ⟨fun v => let ⟨i, hi⟩ := hP.cover v; ⟨i, h i hi⟩,
    fun i => (hU.low_nonempty i).mono (low_mono hle i)⟩

/-! ### Components -/

lemma mem_cls : l ∈ cls U i j ↔ (ovG U i).Reachable j l := by simp [cls]

lemma reach_ne (h : (ovG U i).Reachable j l) (hj : j ≠ i) : l ≠ i := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hj
  | cons hadj _ ih => exact ih hadj.2.2.1

lemma reach_of_mem {a b : Fin k} (ha : a ≠ i) (hb : b ≠ i) (hva : v ∈ U a) (hvb : v ∈ U b) :
    (ovG U i).Reachable a b := by
  by_cases hab : a = b
  · subst hab; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable
      ⟨hab, ha, hb, fun hd => Finset.disjoint_left.1 hd hva hvb⟩

lemma mem_comp : v ∈ comp U i j ↔ ∃ l, (ovG U i).Reachable j l ∧ v ∈ U l := by
  simp [comp, mem_cls]

lemma subset_comp (h : (ovG U i).Reachable j l) : U l ⊆ comp U i j :=
  fun _ hv => mem_comp.2 ⟨l, h, hv⟩

lemma comp_congr (h : (ovG U i).Reachable j l) : comp U i j = comp U i l := by
  ext v
  rw [mem_comp, mem_comp]
  exact ⟨fun ⟨m, hm, hv⟩ => ⟨m, h.symm.trans hm, hv⟩, fun ⟨m, hm, hv⟩ => ⟨m, h.trans hm, hv⟩⟩

/-- Two components sharing a vertex are equal. -/
lemma reach_of_mem_comp {a b : Fin k} (ha : a ≠ i) (hb : b ≠ i) (hva : v ∈ comp U i a)
    (hvb : v ∈ comp U i b) : (ovG U i).Reachable a b := by
  obtain ⟨l, hl, hvl⟩ := mem_comp.1 hva
  obtain ⟨m, hm, hvm⟩ := mem_comp.1 hvb
  exact hl.trans ((reach_of_mem (reach_ne hl ha) (reach_ne hm hb) hvl hvm).trans hm.symm)

lemma IsProfile.U_nonempty (hU : IsProfile U) (i : Fin k) : (U i).Nonempty :=
  (hU.low_nonempty i).mono (hU.low_subset i)

lemma IsProfile.comp_eq_iff (hU : IsProfile U) (hj : j ≠ i) (hl : l ≠ i) :
    comp U i j = comp U i l ↔ (ovG U i).Reachable j l := by
  refine ⟨fun h => ?_, comp_congr⟩
  obtain ⟨v, hv⟩ := hU.U_nonempty j
  have h1 := subset_comp (U := U) (i := i) (SimpleGraph.Reachable.refl j) hv
  exact reach_of_mem_comp hj hl h1 (h ▸ h1)

lemma mem_fam {A : Finset V} : A ∈ fam U i ↔ ∃ j, j ≠ i ∧ comp U i j = A := by simp [fam]

lemma comp_mem_fam (hj : j ≠ i) : comp U i j ∈ fam U i := mem_fam.2 ⟨j, hj, rfl⟩

lemma fam_disjoint {A B : Finset V} (hA : A ∈ fam U i) (hB : B ∈ fam U i) (h : A ≠ B) :
    Disjoint A B := by
  obtain ⟨a, ha, rfl⟩ := mem_fam.1 hA
  obtain ⟨b, hb, rfl⟩ := mem_fam.1 hB
  rw [Finset.disjoint_left]
  exact fun v hva hvb => h (comp_congr (reach_of_mem_comp ha hb hva hvb))

/-- The sets in `𝒜_i` cover exactly `V \ L_i`. -/
lemma not_mem_low_iff : v ∉ low U i ↔ ∃ A ∈ fam U i, v ∈ A := by
  rw [mem_low]
  push Not
  constructor
  · rintro ⟨j, hj, hv⟩
    exact ⟨_, comp_mem_fam hj, subset_comp (SimpleGraph.Reachable.refl j) hv⟩
  · rintro ⟨A, hA, hv⟩
    obtain ⟨a, ha, rfl⟩ := mem_fam.1 hA
    obtain ⟨l, hl, hvl⟩ := mem_comp.1 hv
    exact ⟨l, reach_ne hl ha, hvl⟩

lemma fam_disjoint_low {A : Finset V} (hA : A ∈ fam U i) : Disjoint A (low U i) := by
  rw [Finset.disjoint_left]
  exact fun v hv hl => not_mem_low_iff.2 ⟨A, hA, hv⟩ hl

lemma mem_labs {A : Finset V} : l ∈ labs U i A ↔ l ≠ i ∧ comp U i l = A := by simp [labs]

lemma subset_of_mem_labs {A : Finset V} (h : l ∈ labs U i A) : U l ⊆ A :=
  (mem_labs.1 h).2 ▸ subset_comp (SimpleGraph.Reachable.refl l)

lemma mem_labs_of_mem {A : Finset V} (hA : A ∈ fam U i) (hl : l ≠ i) (hv : v ∈ U l)
    (hvA : v ∈ A) : l ∈ labs U i A := by
  obtain ⟨a, ha, rfl⟩ := mem_fam.1 hA
  exact mem_labs.2 ⟨hl, comp_congr
    (reach_of_mem_comp hl ha (subset_comp (SimpleGraph.Reachable.refl l) hv) hvA)⟩

lemma eq_biUnion_labs {A : Finset V} (hA : A ∈ fam U i) : A = (labs U i A).biUnion U := by
  ext v
  rw [mem_biUnion]
  constructor
  · intro hv
    obtain ⟨a, ha, rfl⟩ := mem_fam.1 hA
    obtain ⟨l, hl, hvl⟩ := mem_comp.1 hv
    exact ⟨l, mem_labs.2 ⟨reach_ne hl ha, (comp_congr hl).symm⟩, hvl⟩
  · rintro ⟨l, hl, hv⟩
    exact subset_of_mem_labs hl hv

lemma labs_nonempty {A : Finset V} (hA : A ∈ fam U i) : (labs U i A).Nonempty := by
  obtain ⟨a, ha, rfl⟩ := mem_fam.1 hA
  exact ⟨a, mem_labs.2 ⟨ha, rfl⟩⟩

/-- Summing over the families of labels is summing over all labels other than `i`. -/
lemma sum_fam_labs (g : Fin k → ℝ) :
    ∑ A ∈ fam U i, ∑ l ∈ labs U i A, g l = ∑ l ∈ univ.erase i, g l :=
  Finset.sum_fiberwise_of_maps_to (fun _ hl => mem_image_of_mem _ hl) _

lemma IsProfile.sdiff_nonempty (hU : IsProfile U) {A Q : Finset V} (hA : A ∈ fam U i)
    (hQ : Q ⊆ U i) : (A \ Q).Nonempty := by
  obtain ⟨l, hl⟩ := labs_nonempty hA
  obtain ⟨v, hv⟩ := hU.low_nonempty l
  refine ⟨v, mem_sdiff.2 ⟨subset_of_mem_labs hl (hU.low_subset l hv), fun h => ?_⟩⟩
  exact (mem_labs.1 hl).1 (IsProfile.low_mem_unique hv (hQ h)).symm

/-- Equation (3): in a feasible partition with `V_i = Q`, the set `A \ Q` is a union of parts. -/
lemma Feasible.sdiff_eq (hP : IsKPart P) (h : Feasible U P) {A : Finset V} (hA : A ∈ fam U i) :
    A \ P i = (labs U i A).biUnion P := by
  ext v
  rw [mem_sdiff, mem_biUnion]
  constructor
  · rintro ⟨hvA, hvi⟩
    obtain ⟨l, hl⟩ := hP.cover v
    have hli : l ≠ i := by rintro rfl; exact hvi hl
    exact ⟨l, mem_labs_of_mem hA hli (h l hl) hvA, hl⟩
  · rintro ⟨l, hl, hv⟩
    exact ⟨subset_of_mem_labs hl (h l hv), fun hvi => (mem_labs.1 hl).1 (hP.eq_of_mem hv hvi)⟩

/-! ### The functions `h_i` -/

lemma hfun_submodular (hf : Submodular f) (U : Fin k → Finset V) (i : Fin k) :
    Submodular (hfun f U i) :=
  hf.add (Submodular.sum fun A _ => hf.sdiff A)

lemma hfun_le_cost (hf : Submodular f) (h0 : f ∅ = 0) (hP : IsKPart P) (h : Feasible U P)
    (i : Fin k) : hfun f U i (P i) ≤ cost f P := by
  rw [cost, ← add_sum_erase _ _ (mem_univ i), ← sum_fam_labs (U := U), hfun]
  gcongr with A hA
  rw [h.sdiff_eq hP hA]
  exact split_nonneg hf h0 _ _ fun a _ b _ hab => hP.disjoint a b hab

lemma IsProfile.Icc_nonempty (hU : IsProfile U) (i : Fin k) :
    (Icc (low U i) (U i)).Nonempty := nonempty_Icc.2 (hU.low_subset i)

lemma IsProfile.Icc_insert_nonempty (hU : IsProfile U) (hv : v ∈ U i) :
    (Icc (insert v (low U i)) (U i)).Nonempty :=
  nonempty_Icc.2 (insert_subset hv (hU.low_subset i))

lemma lam_le {Q : Finset V} (h1 : low U i ⊆ Q) (h2 : Q ⊆ U i) : lam f U i ≤ hfun f U i Q :=
  minOn_le _ (mem_Icc.2 ⟨h1, h2⟩)

lemma lam_add_delta_le {Q : Finset V} (h1 : low U i ⊆ Q) (hv : v ∈ Q) (h2 : Q ⊆ U i) :
    lam f U i + delta f U i v ≤ hfun f U i Q := by
  have := minOn_le (hfun f U i) (mem_Icc.2 ⟨insert_subset hv h1, h2⟩)
  rw [delta]; linarith

lemma IsProfile.exists_delta (hU : IsProfile U) (f : Finset V → ℝ) (hv : v ∈ U i) :
    ∃ Q, low U i ⊆ Q ∧ v ∈ Q ∧ Q ⊆ U i ∧ hfun f U i Q = lam f U i + delta f U i v := by
  obtain ⟨Q, hQ, h⟩ := exists_minOn (hfun f U i) (hU.Icc_insert_nonempty hv)
  rw [mem_Icc, insert_subset_iff] at hQ
  exact ⟨Q, hQ.1.2, hQ.1.1, hQ.2, by rw [h, delta]; ring⟩

lemma IsProfile.exists_lam (hU : IsProfile U) (f : Finset V → ℝ) (i : Fin k) :
    ∃ Q, low U i ⊆ Q ∧ Q ⊆ U i ∧ hfun f U i Q = lam f U i := by
  obtain ⟨Q, hQ, h⟩ := exists_minOn (hfun f U i) (hU.Icc_nonempty i)
  rw [mem_Icc] at hQ
  exact ⟨Q, hQ.1, hQ.2, h⟩

lemma lam_le_cost (hf : Submodular f) (h0 : f ∅ = 0) (hP : IsKPart P) (h : Feasible U P)
    (i : Fin k) : lam f U i ≤ cost f P :=
  (lam_le (h.low_subset hP i) (h i)).trans (hfun_le_cost hf h0 hP h i)

/-! ### The deficit and the base case -/

lemma card_fam_le (U : Fin k → Finset V) (i : Fin k) : (fam U i).card ≤ k - 1 := by
  refine card_image_le.trans ?_
  simp

lemma deficit_add_card (U : Fin k → Finset V) (i : Fin k) :
    deficit U i + (fam U i).card = k - 1 := by
  have := card_fam_le U i; unfold deficit; omega

lemma deficit_le (U : Fin k → Finset V) (i : Fin k) : deficit U i ≤ k - 2 := by
  by_cases hk : ∃ j : Fin k, j ≠ i
  · obtain ⟨j, hj⟩ := hk
    have : 0 < (fam U i).card := card_pos.2 ⟨_, comp_mem_fam (U := U) hj⟩
    unfold deficit; omega
  · push Not at hk
    have : k ≤ 1 := by
      by_contra h
      have e0 := hk ⟨0, by omega⟩
      have e1 := hk ⟨1, by omega⟩
      have := e0.trans e1.symm
      simp at this
    unfold deficit; omega

lemma baseAt_iff : BaseAt U i ↔ ∀ a b, ¬ (ovG U i).Adj a b := by
  constructor
  · rintro h a b ⟨hab, ha, hb, hd⟩
    obtain ⟨v, hva, hvb⟩ := Finset.not_disjoint_iff.1 hd
    exact hab (h v a b hva hvb ha hb)
  · intro h v a b hva hvb ha hb
    by_contra hab
    exact h a b ⟨hab, ha, hb, fun hd => Finset.disjoint_left.1 hd hva hvb⟩

instance (U : Fin k → Finset V) (i : Fin k) : Decidable (BaseAt U i) :=
  decidable_of_iff _ baseAt_iff.symm

instance (U : Fin k → Finset V) : Decidable (Base U) :=
  inferInstanceAs (Decidable (∃ i, BaseAt U i))

lemma BaseAt.reach (h : BaseAt U i) (hr : (ovG U i).Reachable j l) : j = l := by
  obtain ⟨p⟩ := hr
  cases p with
  | nil => rfl
  | cons hadj _ => exact absurd hadj (baseAt_iff.1 h _ _)

lemma BaseAt.comp_eq (h : BaseAt U i) (j : Fin k) : comp U i j = U j := by
  ext v
  rw [mem_comp]
  exact ⟨fun ⟨l, hl, hv⟩ => h.reach hl ▸ hv, fun hv => ⟨j, SimpleGraph.Reachable.refl _, hv⟩⟩

/-- Outside the base case all deficits are positive. -/
lemma deficit_pos (h : ¬ BaseAt U i) : 0 < deficit U i := by
  by_contra hd
  have h1 := deficit_add_card U i
  have h2 : ((univ.erase i).image (comp U i)).card = (univ.erase i).card := by
    have : (univ.erase i).card = k - 1 := by simp
    rw [this]; change (fam U i).card = _; omega
  have inj := Finset.card_image_iff.1 h2
  apply h
  rw [baseAt_iff]
  intro a b hab
  exact hab.1 (inj (by simpa using hab.2.1) (by simpa using hab.2.2.1) (comp_congr hab.reachable))

lemma IsProfile.hfun_base (hU : IsProfile U) (h : BaseAt U i) (f : Finset V → ℝ) (Q : Finset V) :
    hfun f U i Q = f Q + ∑ j ∈ univ.erase i, f (U j \ Q) := by
  rw [hfun, fam, sum_image]
  · simp only [h.comp_eq]
  · intro a ha b hb hab
    simp only [coe_erase, coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff,
      true_and] at ha hb
    exact h.reach ((hU.comp_eq_iff ha hb).1 hab)

/-- In the base case for `i`, the partition determined by `V_i = Q`. -/
def basePart (U : Fin k → Finset V) (i : Fin k) (Q : Finset V) : Fin k → Finset V :=
  fun j => if j = i then Q else U j \ Q

lemma IsProfile.basePart_isKPart (hU : IsProfile U) (h : BaseAt U i) {Q : Finset V}
    (h1 : low U i ⊆ Q) (h2 : Q ⊆ U i) : IsKPart (basePart U i Q) := by
  refine ⟨fun j => ?_, fun a b hab => ?_, fun v => ?_⟩
  · by_cases hj : j = i
    · simp only [basePart, hj, if_true]; exact (hU.low_nonempty i).mono h1
    · simp only [basePart, hj, if_false]
      have := hU.sdiff_nonempty (comp_mem_fam (U := U) hj) h2
      rwa [h.comp_eq] at this
  · rw [Finset.disjoint_left]
    intro v hva hvb
    simp only [basePart] at hva hvb
    split_ifs at hva hvb with ha hb hb
    · exact hab (ha.trans hb.symm)
    · exact (mem_sdiff.1 hvb).2 hva
    · exact (mem_sdiff.1 hva).2 hvb
    · exact hab (h v a b (mem_sdiff.1 hva).1 (mem_sdiff.1 hvb).1 ha hb)
  · by_cases hv : v ∈ Q
    · exact ⟨i, by simp [basePart, hv]⟩
    · have : v ∉ low U i := fun hl => hv (h1 hl)
      rw [mem_low] at this
      push Not at this
      obtain ⟨j, hj, hvj⟩ := this
      exact ⟨j, by simp [basePart, hj, hv, hvj]⟩

lemma IsProfile.cost_basePart (hU : IsProfile U) (h : BaseAt U i) (f : Finset V → ℝ)
    (Q : Finset V) : cost f (basePart U i Q) = hfun f U i Q := by
  rw [hU.hfun_base h, cost, ← add_sum_erase _ _ (mem_univ i)]
  congr 1
  · simp [basePart]
  · refine sum_congr rfl fun j hj => ?_
    simp [basePart, (mem_erase.1 hj).1]

/-! ### Deleting labels refines the families -/

lemma ovG_mono (h : ∀ i, U' i ⊆ U i) (i : Fin k) : ovG U' i ≤ ovG U i := by
  intro a b hab
  exact ⟨hab.1, hab.2.1, hab.2.2.1, fun hd => hab.2.2.2 (hd.mono (h a) (h b))⟩

lemma comp_mono (h : ∀ i, U' i ⊆ U i) (i j : Fin k) : comp U' i j ⊆ comp U i j := by
  intro v hv
  obtain ⟨l, hl, hv⟩ := mem_comp.1 hv
  exact mem_comp.2 ⟨l, hl.mono (ovG_mono h i), h l hv⟩

/-- `𝒜'_i(A)`: the members of `𝒜'_i` contained in `A`. -/
def sub (U' : Fin k → Finset V) (i : Fin k) (A : Finset V) : Finset (Finset V) :=
  (fam U' i).filter (· ⊆ A)

lemma mem_sub {A B : Finset V} : B ∈ sub U' i A ↔ B ∈ fam U' i ∧ B ⊆ A := by simp [sub]

lemma IsProfile.comp_subset_iff (hU' : IsProfile U') (h : ∀ i, U' i ⊆ U i) {A : Finset V}
    (hA : A ∈ fam U i) (hj : j ≠ i) : comp U' i j ⊆ A ↔ comp U i j = A := by
  constructor
  · intro hs
    obtain ⟨a, ha, rfl⟩ := mem_fam.1 hA
    obtain ⟨v, hv⟩ := hU'.U_nonempty j
    have hv' := subset_comp (U := U') (i := i) (SimpleGraph.Reachable.refl j) hv
    exact comp_congr (reach_of_mem_comp hj ha (comp_mono h i j hv') (hs hv'))
  · rintro rfl; exact comp_mono h i j

/-- Summing over `𝒜'_i` is summing over `𝒜_i` and then over the members inside. -/
lemma IsProfile.sum_sub (hU' : IsProfile U') (h : ∀ i, U' i ⊆ U i)
    {M : Type*} [AddCommMonoid M] (g : Finset V → M) :
    ∑ A ∈ fam U i, ∑ B ∈ sub U' i A, g B = ∑ B ∈ fam U' i, g B := by
  rw [← sum_biUnion]
  · congr 1
    ext B
    rw [mem_biUnion]
    constructor
    · rintro ⟨A, _, hB⟩; exact (mem_sub.1 hB).1
    · intro hB
      obtain ⟨b, hb, rfl⟩ := mem_fam.1 hB
      exact ⟨_, comp_mem_fam hb, mem_sub.2 ⟨hB, comp_mono h i b⟩⟩
  · intro A hA A' hA' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro B hB hB'
    obtain ⟨b, hb, rfl⟩ := mem_fam.1 (mem_sub.1 hB).1
    exact hne (((hU'.comp_subset_iff h hA hb).1 (mem_sub.1 hB).2).symm.trans
      ((hU'.comp_subset_iff h hA' hb).1 (mem_sub.1 hB').2))

lemma sub_nonempty (h : ∀ i, U' i ⊆ U i) {A : Finset V} (hA : A ∈ fam U i) :
    (sub U' i A).Nonempty := by
  obtain ⟨a, ha, rfl⟩ := mem_fam.1 hA
  exact ⟨_, mem_sub.2 ⟨comp_mem_fam ha, comp_mono h i a⟩⟩

/-- For `L'_i ⊆ Q`, the sets `B \ Q` with `B ⊆ A` partition `A \ Q`. -/
lemma IsProfile.sdiff_eq_biUnion_sub (hU' : IsProfile U') (h : ∀ i, U' i ⊆ U i)
    {A Q : Finset V} (hA : A ∈ fam U i) (hQ : low U' i ⊆ Q) :
    A \ Q = (sub U' i A).biUnion fun B => B \ Q := by
  ext v
  simp only [mem_sdiff, mem_biUnion, mem_sub]
  constructor
  · rintro ⟨hvA, hvQ⟩
    obtain ⟨B, hB, hvB⟩ := not_mem_low_iff.1 fun hl => hvQ (hQ hl)
    refine ⟨B, ⟨hB, ?_⟩, hvB, hvQ⟩
    obtain ⟨b, hb, rfl⟩ := mem_fam.1 hB
    obtain ⟨a, ha, rfl⟩ := mem_fam.1 hA
    rw [hU'.comp_subset_iff h hA hb]
    exact comp_congr (reach_of_mem_comp hb ha (comp_mono h i b hvB) hvA)
  · rintro ⟨B, ⟨_, hBA⟩, hvB, hvQ⟩
    exact ⟨hBA hvB, hvQ⟩

lemma IsProfile.card_fam_mono (hU' : IsProfile U') (h : ∀ i, U' i ⊆ U i) (i : Fin k) :
    (fam U i).card ≤ (fam U' i).card := by
  rw [card_eq_sum_ones, card_eq_sum_ones, ← hU'.sum_sub h (i := i) (fun _ => 1)]
  refine sum_le_sum fun A hA => ?_
  rw [← card_eq_sum_ones]
  exact card_pos.2 (sub_nonempty h hA)

lemma IsProfile.deficit_mono (hU' : IsProfile U') (h : ∀ i, U' i ⊆ U i) (i : Fin k) :
    deficit U' i ≤ deficit U i := by
  have := hU'.card_fam_mono h i
  unfold deficit; omega

end SubK
