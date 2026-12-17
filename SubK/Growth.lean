import SubK.Residual

/-!
# How the lower bounds change

Section 5 of the paper: `lam_mono`, `delta_anti`, `lam_step` are Lemma 5.1, `sigma` is the
quantity `σ`, `growth` is Lemma 5.2 and `gap` is Corollary 5.3.
-/

namespace SubK

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {k : ℕ}
variable {f : Finset V → ℝ} {Y U U' : Fin k → Finset V} {i j : Fin k} {v : V}

/-! ### Lemma 5.1 -/

lemma hfun_sub_eq (hU' : IsProfile U') (hle : ∀ i, U' i ⊆ U i) (f : Finset V → ℝ)
    (Q : Finset V) : hfun f U' i Q - hfun f U i Q =
      ∑ A ∈ fam U i, (∑ B ∈ sub U' i A, f (B \ Q) - f (A \ Q)) := by
  rw [hfun, hfun, sum_sub_distrib, hU'.sum_sub hle fun B => f (B \ Q)]; ring

lemma hfun_le_hfun (hf : Submodular f) (h0 : f ∅ = 0) (hU' : IsProfile U')
    (hle : ∀ i, U' i ⊆ U i) {Q : Finset V} (hQ : low U' i ⊆ Q) :
    hfun f U i Q ≤ hfun f U' i Q := by
  rw [← sub_nonneg, hfun_sub_eq hU' hle]
  refine sum_nonneg fun A hA => ?_
  rw [hU'.sdiff_eq_biUnion_sub hle hA hQ, sub_nonneg]
  exact split_nonneg hf h0 _ _ fun B hB B' hB' hne =>
    (fam_disjoint (mem_sub.1 hB).1 (mem_sub.1 hB').1 hne).mono sdiff_subset sdiff_subset

lemma hfun_sub_anti (hf : Submodular f) (hU' : IsProfile U')
    (hle : ∀ i, U' i ⊆ U i) {Q₁ Q₂ : Finset V} (hQ : low U' i ⊆ Q₁) (h12 : Q₁ ⊆ Q₂) :
    hfun f U' i Q₂ - hfun f U i Q₂ ≤ hfun f U' i Q₁ - hfun f U i Q₁ := by
  rw [hfun_sub_eq hU' hle, hfun_sub_eq hU' hle]
  refine sum_le_sum fun A hA => ?_
  rw [hU'.sdiff_eq_biUnion_sub hle hA hQ, hU'.sdiff_eq_biUnion_sub hle hA (hQ.trans h12)]
  exact split_mono hf _ _ _ (fun B _ => sdiff_subset_sdiff (Subset.refl _) h12)
    fun B hB B' hB' hne =>
      (fam_disjoint (mem_sub.1 hB).1 (mem_sub.1 hB').1 hne).mono sdiff_subset sdiff_subset

/-- Lemma 5.1: `λ_i` does not decrease. -/
lemma lam_mono (hf : Submodular f) (h0 : f ∅ = 0) (hU' : IsProfile U')
    (hle : ∀ i, U' i ⊆ U i) (i : Fin k) : lam f U i ≤ lam f U' i := by
  obtain ⟨Q, h1, h2, h⟩ := hU'.exists_lam f i
  rw [← h]
  exact (lam_le ((low_mono hle i).trans h1) (h2.trans (hle i))).trans
    (hfun_le_hfun hf h0 hU' hle h1)

/-- Lemma 5.1: assigning `i` to `v` raises `λ_i` by at least `Δ_i(v)`. -/
lemma lam_step (hf : Submodular f) (h0 : f ∅ = 0) (hU' : IsProfile U')
    (hle : ∀ i, U' i ⊆ U i) (hv : v ∈ low U' i) :
    lam f U i + delta f U i v ≤ lam f U' i := by
  obtain ⟨Q, h1, h2, h⟩ := hU'.exists_lam f i
  rw [← h]
  exact (lam_add_delta_le ((low_mono hle i).trans h1) (h1 hv) (h2.trans (hle i))).trans
    (hfun_le_hfun hf h0 hU' hle h1)

/-- Lemma 5.1: for `v ∈ Y_i`, the assignment cost `Δ_i(v)` does not increase. -/
lemma delta_anti (hf : Submodular f) (h0 : f ∅ = 0) (hY : IsMinKPart f Y) (hU : IsProfile U)
    (hU' : IsProfile U') (hle : ∀ i, U' i ⊆ U i) (hF' : Feasible U' Y) (hv : v ∈ Y i) :
    delta f U' i v ≤ delta f U i v := by
  have hF : Feasible U Y := fun i => (hF' i).trans (hle i)
  obtain ⟨Q', h1, h2, h⟩ := hU'.exists_lam f i
  obtain ⟨Q, g1, gv, g2, g⟩ := exists_delta_subset hf h0 hY hU hF hv
  have a1 : lam f U' i + delta f U' i v ≤ hfun f U' i (Q' ∪ Q) :=
    lam_add_delta_le (h1.trans subset_union_left) (mem_union_right _ gv)
      (union_subset h2 (g2.trans (hF' i)))
  have a2 := hfun_sub_anti (U := U) hf hU' hle h1 (subset_union_left (s₂ := Q))
  have a3 := hfun_submodular hf U i Q' Q
  have a4 : lam f U i ≤ hfun f U i (Q' ∩ Q) :=
    lam_le (subset_inter ((low_mono hle i).trans h1) g1)
      (inter_subset_right.trans (g2.trans (hF i)))
  linarith

/-! ### The quantity `σ` -/

/-- The pairs `(j, u)` with `u ∈ Y_j \ L_j`. -/
def pairs (Y U : Fin k → Finset V) : Finset (Fin k × V) :=
  univ.filter fun p => p.2 ∈ Y p.1 \ low U p.1

/-- `σ = min {s_j - Δ_j(u) : u ∈ Y_j \ L_j}`. -/
noncomputable def sigma (f : Finset V → ℝ) (Y U : Fin k → Finset V) : ℝ :=
  minOn (pairs Y U) fun p => sCost f Y U p.1 - delta f U p.1 p.2

lemma mem_pairs {p : Fin k × V} : p ∈ pairs Y U ↔ p.2 ∈ Y p.1 \ low U p.1 := by simp [pairs]

lemma sigma_le (hv : v ∈ Y i \ low U i) : sigma f Y U ≤ sCost f Y U i - delta f U i v := by
  have h : ((i, v) : Fin k × V) ∈ pairs Y U := mem_pairs.2 hv
  have := minOn_le (fun p : Fin k × V => sCost f Y U p.1 - delta f U p.1 p.2) h
  unfold sigma
  exact this

/-- Outside the base case, some vertex of some `Y_j` is not yet forced. -/
lemma pairs_nonempty (hY : IsKPart Y) (hk : 0 < k) (hB : ¬ Base U) :
    (pairs Y U).Nonempty := by
  by_contra h
  apply hB
  refine ⟨⟨0, hk⟩, fun v a b ha hb _ _ => ?_⟩
  obtain ⟨j, hj⟩ := hY.cover v
  have hl : v ∈ low U j := by
    by_contra hl
    exact h ⟨(j, v), mem_pairs.2 (mem_sdiff.2 ⟨hj, hl⟩)⟩
  exact (IsProfile.low_mem_unique hl ha).trans (IsProfile.low_mem_unique hl hb).symm

/-- `s_i` does not decrease under deletions. -/
lemma sCost_mono (hle : ∀ i, U' i ⊆ U i) (h : (Y i \ low U' i).Nonempty) :
    sCost f Y U i ≤ sCost f Y U' i :=
  le_sCost h fun _ hT hne =>
    sCost_le (hT.trans (sdiff_subset_sdiff (Subset.refl _) (low_mono hle i))) hne

/-- `σ` does not decrease under deletions. -/
lemma sigma_mono (hf : Submodular f) (h0 : f ∅ = 0) (hY : IsMinKPart f Y) (hU : IsProfile U)
    (hU' : IsProfile U') (hle : ∀ i, U' i ⊆ U i) (hF' : Feasible U' Y)
    (hne : (pairs Y U').Nonempty) : sigma f Y U ≤ sigma f Y U' := by
  refine le_minOn _ hne fun p hp => ?_
  have hp := mem_pairs.1 hp
  have h1 := sCost_mono (f := f) hle ⟨_, hp⟩
  have h2 := delta_anti hf h0 hY hU hU' hle hF' (mem_sdiff.1 hp).1
  have h3 : sigma f Y U ≤ sCost f Y U p.1 - delta f U p.1 p.2 :=
    sigma_le (mem_sdiff.2 ⟨(mem_sdiff.1 hp).1, fun h => (mem_sdiff.1 hp).2 (low_mono hle _ h)⟩)
  linarith

/-! ### Lemma 5.2 -/

lemma fam_disjoint_low_of_ne (hle : ∀ i, U' i ⊆ U i) {B : Finset V}
    (hB : B ∈ fam U' i) (hj : j ≠ i) (hne : comp U' i j ≠ B) (hU' : IsProfile U') :
    Disjoint B (low U j) := by
  refine (fam_disjoint hB (comp_mem_fam hj) hne.symm).mono_right ?_
  exact ((low_mono hle j).trans (hU'.low_subset j)).trans
    (subset_comp (SimpleGraph.Reachable.refl j))

/-- Equation (7): combining the sets `B \ Q'` inside one `A ∈ 𝒜_i`. -/
lemma join (hf : Submodular f) (h0 : f ∅ = 0) (hY : IsMinKPart f Y) (hU : IsProfile U)
    (hU' : IsProfile U') (hle : ∀ i, U' i ⊆ U i) (hF' : Feasible U' Y) {σ : ℝ}
    (h1 : ∀ j l, j ≠ l → j ≠ i → l ≠ i → ¬ Disjoint (U j) (U l) →
      ∃ T, Y j ∪ Y l ⊆ T ∧ T ⊆ U j ∪ U l ∧ resid f Y T ≤ -σ)
    {Q' : Finset V} {A : Finset V} (hA : A ∈ fam U i) (n : ℕ)
    (hn : n + 1 ≤ (sub U' i A).card) :
    ∃ 𝒮 ⊆ sub U' i A, 𝒮.card = n + 1 ∧ ∃ W, (∀ B ∈ 𝒮, B \ Q' ⊆ W) ∧ W ⊆ A ∧
      resid f Y W ≤ ∑ B ∈ 𝒮, resid f Y (B \ Q') - n * σ ∧
      ∀ j, j ≠ i → comp U' i j ∉ 𝒮 → Disjoint W (low U j) := by
  have hF : Feasible U Y := fun i => (hF' i).trans (hle i)
  induction n with
  | zero =>
    obtain ⟨B, hB⟩ := sub_nonempty hle hA
    refine ⟨{B}, by simpa, by simp, B \ Q', by simp, sdiff_subset.trans (mem_sub.1 hB).2,
      by simp, fun j hj hne => ?_⟩
    exact (fam_disjoint_low_of_ne hle (mem_sub.1 hB).1 hj (by simpa using hne) hU').mono_left
      sdiff_subset
  | succ n ih =>
    obtain ⟨𝒮, hS, hSc, W, hW1, hW2, hW3, hW4⟩ := ih (by omega)
    -- find an edge of `G(U) - i` leaving the labels already used
    obtain ⟨B₁, hB₁⟩ : 𝒮.Nonempty := card_pos.1 (by omega)
    obtain ⟨B₂, hB₂, hB₂'⟩ : ∃ B ∈ sub U' i A, B ∉ 𝒮 := by
      by_contra h
      push Not at h
      have := card_le_card (show sub U' i A ⊆ 𝒮 from h)
      omega
    obtain ⟨a, ha, rfl⟩ := mem_fam.1 (mem_sub.1 (hS hB₁)).1
    obtain ⟨b, hb, rfl⟩ := mem_fam.1 (mem_sub.1 hB₂).1
    have hcA := (hU'.comp_subset_iff hle hA ha).1 (mem_sub.1 (hS hB₁)).2
    have hcB := (hU'.comp_subset_iff hle hA hb).1 (mem_sub.1 hB₂).2
    obtain ⟨p⟩ := (hU.comp_eq_iff ha hb).1 (hcA.trans hcB.symm)
    obtain ⟨⟨⟨j, l⟩, hadj⟩, _, hj, hl⟩ :=
      p.exists_boundary_dart {m | comp U' i m ∈ 𝒮} hB₁ hB₂'
    simp only [Set.mem_ofPred_eq] at hj hl
    simp only at hadj
    have hji := hadj.2.1
    have hli := hadj.2.2.1
    have hjA : comp U i j = A := (hU'.comp_subset_iff hle hA hji).1 (mem_sub.1 (hS hj)).2
    have hlA : comp U i l = A := (comp_congr hadj.reachable).symm.trans hjA
    obtain ⟨T, _, hT2, hT3⟩ := h1 j l hadj.1 hji hli hadj.2.2.2
    have hTA : T ⊆ A := hT2.trans (union_subset
      (hjA ▸ subset_comp (SimpleGraph.Reachable.refl j))
      (hlA ▸ subset_comp (SimpleGraph.Reachable.refl l)))
    have hTlow : ∀ m v, v ∈ T → v ∈ low U m → m = j ∨ m = l := by
      intro m v hv hm
      rcases mem_union.1 (hT2 hv) with h | h
      · exact Or.inl (IsProfile.low_mem_unique hm h).symm
      · exact Or.inr (IsProfile.low_mem_unique hm h).symm
    have hB'f : comp U' i l ∈ fam U' i := comp_mem_fam hli
    have hB' : comp U' i l ∈ sub U' i A :=
      mem_sub.2 ⟨hB'f, (hU'.comp_subset_iff hle hA hli).2 hlA⟩
    have n1 : 0 ≤ resid f Y (W ∩ T) := by
      refine resid_nonneg_of_low hf h0 hY hU hF j fun m hm => ?_
      rw [Finset.disjoint_left]
      intro v hv hvm
      rw [mem_inter] at hv
      rcases hTlow m v hv.2 hvm with h | h
      · exact hm h
      · subst h; exact Finset.disjoint_left.1 (hW4 m hli hl) hv.1 hvm
    have n2 : 0 ≤ resid f Y ((W ∪ T) ∩ (comp U' i l \ Q')) := by
      refine resid_nonneg_of_low hf h0 hY hU hF l fun m hm => ?_
      rw [Finset.disjoint_left]
      intro v hv hvm
      rw [mem_inter, mem_union, mem_sdiff] at hv
      by_cases hmi : m = i
      · subst hmi
        exact Finset.disjoint_left.1 (fam_disjoint_low hA) ((mem_sub.1 hB').2 hv.2.1) hvm
      have hmS : comp U' i m ∈ 𝒮 := by
        rcases hv.1 with h | h
        · by_contra hc; exact Finset.disjoint_left.1 (hW4 m hmi hc) h hvm
        · rcases hTlow m v h hvm with h | h
          · exact h ▸ hj
          · exact absurd h hm
      have hne : comp U' i m ≠ comp U' i l := fun h => hl (h ▸ hmS)
      exact Finset.disjoint_left.1 (fam_disjoint_low_of_ne hle hB'f hmi hne hU') hv.2.1 hvm
    have s1 := resid_submodular hf Y W T
    have s2 := resid_submodular hf Y (W ∪ T) (comp U' i l \ Q')
    refine ⟨insert (comp U' i l) 𝒮, insert_subset hB' hS, by rw [card_insert_of_notMem hl, hSc],
      W ∪ T ∪ (comp U' i l \ Q'), ?_, ?_, ?_, ?_⟩
    · intro B hB
      rcases mem_insert.1 hB with rfl | hB
      · exact subset_union_right
      · exact (hW1 B hB).trans (subset_union_left.trans subset_union_left)
    · exact union_subset (union_subset hW2 hTA) (sdiff_subset.trans (mem_sub.1 hB').2)
    · rw [sum_insert hl]; push_cast; linarith
    · intro m hmi hm
      rw [mem_insert, not_or] at hm
      rw [disjoint_union_left, disjoint_union_left]
      refine ⟨⟨hW4 m hmi hm.2, ?_⟩, ?_⟩
      · rw [Finset.disjoint_left]
        intro v hv hvm
        rcases hTlow m v hv hvm with h | h
        · exact hm.2 (h ▸ hj)
        · exact hm.1 (by rw [h])
      · exact (fam_disjoint_low_of_ne hle hB'f hmi hm.1 hU').mono_left sdiff_subset

/-- The bookkeeping identity for the residual costs inside one `A ∈ 𝒜_i`. -/
lemma resid_bookkeeping (hY : IsKPart Y)
    (hU' : IsProfile U') (hle : ∀ i, U' i ⊆ U i) (hF' : Feasible U' Y)
    {Q' A W B₀ : Finset V} (hQ' : Q' ⊆ Y i) (hA : A ∈ fam U i)
    (hW1 : ∀ B ∈ sub U' i A, B \ Q' ⊆ W) (hW2 : W ⊆ A) (hB₀ : B₀ ∈ sub U' i A)
    (hB : ∀ B ∈ sub U' i A, B ≠ B₀ → Disjoint B (Y i)) :
    resid f Y W - f W - ∑ B ∈ sub U' i A, (resid f Y (B \ Q') - f (B \ Q')) =
      f (Y i \ W) - f (Y i \ (B₀ \ Q')) := by
  have e : ∀ R, resid f Y R - f R = ∑ j, (f (Y j \ R) - f (Y j)) := fun R => by
    rw [resid, cost, sum_sub_distrib]; ring
  have hzero : ∀ (j : Fin k) (R : Finset V), Disjoint R (Y j) → f (Y j \ R) - f (Y j) = 0 :=
    fun j R h => by rw [sdiff_eq_self_of_disjoint h.symm, sub_self]
  simp only [e]
  rw [sum_comm, ← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ i)]
  have hi : ∑ B ∈ sub U' i A, (f (Y i \ (B \ Q')) - f (Y i)) =
      f (Y i \ (B₀ \ Q')) - f (Y i) :=
    sum_eq_single_of_mem B₀ hB₀ fun B hB' hne =>
      hzero i _ ((hB B hB' hne).mono_left sdiff_subset)
  have hrest : ∑ j ∈ univ.erase i, ((f (Y j \ W) - f (Y j)) -
      ∑ B ∈ sub U' i A, (f (Y j \ (B \ Q')) - f (Y j))) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have hj := (mem_erase.1 hj).1
    have hjc : Y j ⊆ comp U' i j :=
      (hF' j).trans (subset_comp (SimpleGraph.Reachable.refl j))
    by_cases hjA : comp U' i j ⊆ A
    · have hmem : comp U' i j ∈ sub U' i A := mem_sub.2 ⟨comp_mem_fam hj, hjA⟩
      have hsub : Y j ⊆ comp U' i j \ Q' := fun v hv =>
        mem_sdiff.2 ⟨hjc hv, fun h => hj (hY.eq_of_mem hv (hQ' h))⟩
      rw [sum_eq_single_of_mem _ hmem fun B hB' hne => hzero j _
        (((fam_disjoint (mem_sub.1 hB').1 (mem_sub.1 hmem).1 hne).mono_right hjc).mono_left
          sdiff_subset)]
      rw [sdiff_eq_empty_iff_subset.2 hsub, sdiff_eq_empty_iff_subset.2
        (hsub.trans (hW1 _ hmem)), sub_self]
    · have hdis : Disjoint A (Y j) := by
        rw [Finset.disjoint_left]
        intro v hvA hv
        apply hjA
        rw [hU'.comp_subset_iff hle hA hj]
        obtain ⟨a, ha, rfl⟩ := mem_fam.1 hA
        exact comp_congr (reach_of_mem_comp hj ha (comp_mono hle i j (hjc hv)) hvA)
      rw [hzero j W (hdis.mono_left hW2), sum_eq_zero, sub_self]
      exact fun B hB' => hzero j _ (hdis.mono_left (sdiff_subset.trans (mem_sub.1 hB').2))
  rw [hrest, hi]; ring

/-- Lemma 5.2. -/
lemma growth (hf : Submodular f) (h0 : f ∅ = 0) (hY : IsMinKPart f Y) (hU : IsProfile U)
    (hU' : IsProfile U') (hle : ∀ i, U' i ⊆ U i) (hF' : Feasible U' Y) (i : Fin k) (σ : ℝ)
    (h1 : ∀ j l, j ≠ l → j ≠ i → l ≠ i → ¬ Disjoint (U j) (U l) →
      ∃ T, Y j ∪ Y l ⊆ T ∧ T ⊆ U j ∪ U l ∧ resid f Y T ≤ -σ)
    (h2 : ∀ A ∈ fam U i, ∀ B ∈ sub U' i A, ∀ B' ∈ sub U' i A,
      ¬ Disjoint B (U' i) → ¬ Disjoint B' (U' i) → B = B') :
    ((deficit U i : ℝ) - deficit U' i) * σ ≤ lam f U' i - lam f U i := by
  have hF : Feasible U Y := fun i => (hF' i).trans (hle i)
  obtain ⟨Q', hQ1, hQ2, hQ⟩ := exists_lam_subset hf h0 hY hU' hF' i
  have hex : ∀ A, ∃ W, A ∈ fam U i → (∀ B ∈ sub U' i A, B \ Q' ⊆ W) ∧ W ⊆ A ∧
      resid f Y W ≤ ∑ B ∈ sub U' i A, resid f Y (B \ Q') - ((sub U' i A).card - 1) * σ := by
    intro A
    by_cases hA : A ∈ fam U i
    · have hpos := card_pos.2 (sub_nonempty hle hA)
      obtain ⟨𝒮, hS, hSc, W, a, b, c, _⟩ := join (Q' := Q') hf h0 hY hU hU' hle hF' h1 hA
        ((sub U' i A).card - 1) (by omega)
      have hSe : 𝒮 = sub U' i A := eq_of_subset_of_card_le hS (by omega)
      subst hSe
      refine ⟨W, fun _ => ⟨a, b, ?_⟩⟩
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at c
    · exact ⟨∅, fun h => absurd h hA⟩
  choose W hW using hex
  have hAW : ∀ A ∈ fam U i, A \ Q' ⊆ W A := by
    intro A hA
    rw [hU'.sdiff_eq_biUnion_sub hle hA hQ1, biUnion_subset]
    exact (hW A hA).1
  -- remove the sets `W A` from `Q'` one at a time
  have key : ∀ 𝒯 ⊆ fam U i, f (Q' \ 𝒯.biUnion W) +
      ∑ A ∈ 𝒯, (f (W A) - ∑ B ∈ sub U' i A, f (B \ Q')) ≤
        f Q' - (∑ A ∈ 𝒯, (((sub U' i A).card : ℝ) - 1)) * σ := by
    intro 𝒯
    induction 𝒯 using Finset.induction_on with
    | empty => intro _; simp
    | insert A 𝒯 hAT ih =>
      intro hT
      have hA := hT (mem_insert_self _ _)
      have ih := ih fun B hB => hT (mem_insert_of_mem hB)
      obtain ⟨w1, w2, w3⟩ := hW A hA
      set Q := Q' \ 𝒯.biUnion W with hQdef
      have hQA : ∀ v ∈ A, v ∈ Q' → v ∈ Q := by
        intro v hvA hv
        refine mem_sdiff.2 ⟨hv, fun h => ?_⟩
        obtain ⟨A', hA', hv'⟩ := mem_biUnion.1 h
        have hA'f := hT (mem_insert_of_mem hA')
        have hne : A ≠ A' := by rintro rfl; exact hAT hA'
        exact Finset.disjoint_left.1 (fam_disjoint hA hA'f hne) hvA ((hW A' hA'f).2.1 hv')
      have hQQ' : Q ⊆ Q' := sdiff_subset
      -- at most one `B` meets `Y i`
      obtain ⟨B₀, hB₀, hB⟩ : ∃ B₀ ∈ sub U' i A, ∀ B ∈ sub U' i A, B ≠ B₀ →
          Disjoint B (Y i) := by
        by_cases h : ∃ B₀ ∈ sub U' i A, ¬ Disjoint B₀ (Y i)
        · obtain ⟨B₀, hB₀, hd⟩ := h
          refine ⟨B₀, hB₀, fun B hB hne => ?_⟩
          by_contra hd'
          exact hne (h2 A hA B hB B₀ hB₀ (fun h => hd' (h.mono_right (hF' i)))
            fun h => hd (h.mono_right (hF' i)))
        · push Not at h
          obtain ⟨B₀, hB₀⟩ := sub_nonempty hle hA
          exact ⟨B₀, hB₀, fun B hB _ => h B hB⟩
      have hbk := resid_bookkeeping (f := f) hY.1 hU' hle hF' hQ2 hA w1 w2 hB₀ hB
      have hsm := hf Q (Y i \ W A)
      have i1 : Q ∩ (Y i \ W A) = Q \ W A := by
        ext v
        simp only [mem_inter, mem_sdiff]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hQ2 (hQQ' h.1), h.2⟩⟩
      have i2 : Q ∪ (Y i \ W A) = Y i \ (B₀ \ Q') := by
        ext v
        simp only [mem_union, mem_sdiff]
        constructor
        · rintro (h | h)
          · exact ⟨hQ2 (hQQ' h), fun h' => h'.2 (hQQ' h)⟩
          · exact ⟨h.1, fun h' => h.2 (w1 B₀ hB₀ (mem_sdiff.2 h'))⟩
        · rintro ⟨hvY, hv⟩
          by_cases hvW : v ∈ W A
          · left
            have hvA := w2 hvW
            by_cases hvQ : v ∈ Q'
            · exact hQA v hvA hvQ
            · exfalso
              have hmem : v ∈ A \ Q' := mem_sdiff.2 ⟨hvA, hvQ⟩
              rw [hU'.sdiff_eq_biUnion_sub hle hA hQ1, mem_biUnion] at hmem
              obtain ⟨B, hBs, hvB⟩ := hmem
              have hvB := mem_sdiff.1 hvB
              by_cases hBB : B = B₀
              · exact hv (hBB ▸ hvB)
              · exact Finset.disjoint_left.1 (hB B hBs hBB) hvB.1 hvY
          · exact Or.inr ⟨hvY, hvW⟩
      rw [i1, i2] at hsm
      have hset : Q' \ (insert A 𝒯).biUnion W = Q \ W A := by
        ext v
        simp only [biUnion_insert, mem_sdiff, mem_union, hQdef]; tauto
      rw [hset, sum_insert hAT, sum_insert hAT, add_mul]
      rw [sum_sub_distrib] at hbk
      linarith
  have hfin := key _ (Subset.refl _)
  set Q := Q' \ (fam U i).biUnion W with hQdef
  have hAQ : ∀ A ∈ fam U i, A \ Q = W A := by
    intro A hA
    ext v
    rw [mem_sdiff, hQdef, mem_sdiff, mem_biUnion]
    constructor
    · rintro ⟨hvA, hv⟩
      by_cases hvQ : v ∈ Q'
      · have : ∃ A' ∈ fam U i, v ∈ W A' := by
          by_contra h; exact hv ⟨hvQ, h⟩
        obtain ⟨A', hA', hvW⟩ := this
        by_cases hAA : A = A'
        · exact hAA ▸ hvW
        · exact absurd ((hW A' hA').2.1 hvW)
            (Finset.disjoint_left.1 (fam_disjoint hA hA' hAA) hvA)
      · exact hAW A hA (mem_sdiff.2 ⟨hvA, hvQ⟩)
    · intro hv
      exact ⟨(hW A hA).2.1 hv, fun h => h.2 ⟨A, hA, hv⟩⟩
  have hlow : low U i ⊆ Q := by
    intro v hv
    refine mem_sdiff.2 ⟨hQ1 (low_mono hle i hv), fun h => ?_⟩
    obtain ⟨A, hA, hvW⟩ := mem_biUnion.1 h
    exact Finset.disjoint_left.1 (fam_disjoint_low hA) ((hW A hA).2.1 hvW) hv
  have hl := lam_le (f := f) hlow (sdiff_subset.trans (hQ2.trans (hF i)))
  have hh : hfun f U i Q = f Q + ∑ A ∈ fam U i, f (W A) := by
    rw [hfun]; congr 1; exact sum_congr rfl fun A hA => by rw [hAQ A hA]
  have hh' : hfun f U' i Q' =
      f Q' + ∑ A ∈ fam U i, ∑ B ∈ sub U' i A, f (B \ Q') := by
    rw [hfun, hU'.sum_sub hle fun B => f (B \ Q')]
  have hcard : ∑ A ∈ fam U i, (((sub U' i A).card : ℝ) - 1) =
      (deficit U i : ℝ) - deficit U' i := by
    have c1 : ∑ A ∈ fam U i, (sub U' i A).card = (fam U' i).card := by
      have := hU'.sum_sub hle (i := i) fun _ => 1
      simpa using this
    have c2 := deficit_add_card U i
    have c3 := deficit_add_card U' i
    have c4 : ((∑ A ∈ fam U i, (sub U' i A).card : ℕ) : ℝ) = (fam U' i).card := by rw [c1]
    have c5 : ((deficit U i + (fam U i).card : ℕ) : ℝ) =
      ((deficit U' i + (fam U' i).card : ℕ) : ℝ) := by rw [c2, c3]
    push_cast at c4 c5
    rw [sum_sub_distrib, c4]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    linarith
  rw [hcard, sum_sub_distrib] at hfin
  rw [← hQ, hh']
  rw [hh] at hl
  linarith

/-! ### Corollary 5.3 -/

/-- Resolving any overlap would discard `𝒴`: at some `v ∈ Y_i ∩ U_j`, the label `i` is not
strictly cheaper than `j` (in the direction in which the rule deletes `i`). -/
def Stuck (f : Finset V → ℝ) (Y U : Fin k → Finset V) : Prop :=
  ∀ i j, i ≠ j → ¬ Disjoint (U i) (U j) →
    (∃ v ∈ Y i, v ∈ U j ∧ delta f U j v ≤ delta f U i v) ∨
    (∃ v ∈ Y j, v ∈ U i ∧ delta f U i v ≤ delta f U j v)

/-- The sets `T` with `b(T) ≤ -σ` obtained from Lemma 4.4 when all overlaps are stuck. -/
lemma Stuck.exists_set (hS : Stuck f Y U) (hf : Submodular f) (h0 : f ∅ = 0)
    (hY : IsMinKPart f Y) (hU : IsProfile U) (hF : Feasible U Y) {i j : Fin k} (hij : i ≠ j)
    (hd : ¬ Disjoint (U i) (U j)) :
    ∃ T, Y i ∪ Y j ⊆ T ∧ T ⊆ U i ∪ U j ∧ resid f Y T ≤ -sigma f Y U := by
  rcases hS i j hij hd with ⟨v, hv, hv', h⟩ | ⟨v, hv, hv', h⟩
  · obtain ⟨hl, T, h1, h2, h3⟩ := pair hf h0 hY hU hF hij hv hv'
    have := sigma_le (f := f) hl
    exact ⟨T, h1, h2, by linarith⟩
  · obtain ⟨hl, T, h1, h2, h3⟩ := pair hf h0 hY hU hF hij.symm hv hv'
    have := sigma_le (f := f) hl
    exact ⟨T, union_comm (Y i) _ ▸ h1, union_comm (U i) _ ▸ h2, by linarith⟩

lemma IsKPart.baseAt (hY : IsKPart Y) (i : Fin k) : BaseAt Y i :=
  fun _ _ _ ha hb _ _ => hY.eq_of_mem ha hb

lemma IsProfile.deficit_base (hU : IsProfile U) (h : BaseAt U i) : deficit U i = 0 := by
  have : (fam U i).card = k - 1 := by
    rw [fam, card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      exact h.reach ((hU.comp_eq_iff (by simpa using ha) (by simpa using hb)).1 hab)
  unfold deficit; omega

lemma lam_self (hY : IsKPart Y) (f : Finset V → ℝ) (i : Fin k) : lam f Y i = cost f Y := by
  obtain ⟨Q, h1, h2, h⟩ := hY.isProfile.exists_lam f i
  rw [hY.low_eq] at h1
  obtain rfl := Subset.antisymm h2 h1
  rw [← h, hY.isProfile.hfun_base (hY.baseAt i), cost, ← add_sum_erase _ _ (mem_univ i)]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [sdiff_eq_self_of_disjoint (hY.disjoint j i (mem_erase.1 hj).1)]

/-- Corollary 5.3. -/
lemma gap (hf : Submodular f) (h0 : f ∅ = 0) (hY : IsMinKPart f Y) (hU : IsProfile U)
    (hF : Feasible U Y) (hS : Stuck f Y U) (i : Fin k) :
    deficit U i * sigma f Y U ≤ cost f Y - lam f U i := by
  have := growth hf h0 hY hU hY.1.isProfile hF (fun i => Subset.refl _) i (sigma f Y U)
    (fun j l hjl _ _ hd => hS.exists_set hf h0 hY hU hF hjl hd)
    (fun A _ B hB B' _ hd _ => by
      exfalso
      apply hd
      have := fam_disjoint_low (mem_sub.1 hB).1
      rwa [hY.1.low_eq] at this)
  rwa [hY.1.isProfile.deficit_base (hY.1.baseAt i), lam_self hY.1, Nat.cast_zero,
    sub_zero] at this

end SubK
