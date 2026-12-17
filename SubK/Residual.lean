import SubK.Profile

/-!
# The residual cost function and the initial assignments

Section 4 of the paper: `resid` is the function `b`, `transfer` is Lemma 4.1, `initial` is
Lemma 4.2, `exists_initial_sets` is the heart of Lemma 4.3, and `pair` is Lemma 4.4.
-/

namespace SubK

open Finset

variable {V : Type*} [DecidableEq V] {k : ℕ}

/-- The residual cost function `b(R) = f(R) + ∑_j f(Y_j \ R) - f(𝒴)`. -/
def resid (f : Finset V → ℝ) (Y : Fin k → Finset V) (R : Finset V) : ℝ :=
  f R + ∑ j, f (Y j \ R) - cost f Y

variable {f : Finset V → ℝ} {Y U U' : Fin k → Finset V} {i j : Fin k} {v : V}

lemma resid_submodular (hf : Submodular f) (Y : Fin k → Finset V) : Submodular (resid f Y) := by
  have := (hf.add (Submodular.sum (s := univ) fun j _ => hf.sdiff (Y j))).add_const (-cost f Y)
  intro S T; simpa [resid, sub_eq_add_neg] using this S T

lemma resid_empty (h0 : f ∅ = 0) : resid f Y ∅ = 0 := by simp [resid, h0, cost]

/-- The residual cost of a nonempty part of `Y_i` is the cost of splitting it off. -/
lemma resid_of_subset (hY : IsKPart Y) {T : Finset V} (hT : T ⊆ Y i) :
    resid f Y T = f T + f (Y i \ T) - f (Y i) := by
  rw [resid, cost, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => f (Y j))
    (mem_univ i)]
  have : ∑ j ∈ univ.erase i, f (Y j \ T) = ∑ j ∈ univ.erase i, f (Y j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [sdiff_eq_self_of_disjoint]
    exact (hY.disjoint j i (mem_erase.1 hj).1).mono_right hT
  rw [this]; ring

lemma resid_part (hY : IsKPart Y) (h0 : f ∅ = 0) (i : Fin k) : resid f Y (Y i) = 0 := by
  rw [resid_of_subset hY (Subset.refl _)]; simp [h0]

/-- `b(R) ≥ 0` as soon as `R` contains at most one part of `𝒴`. -/
lemma resid_nonneg (hf : Submodular f) (h0 : f ∅ = 0) (hY : IsMinKPart f Y) (i : Fin k)
    {R : Finset V} (hR : ∀ j, j ≠ i → ¬ Y j ⊆ R) : 0 ≤ resid f Y R := by
  let P : Fin k → Finset V := fun j => if j = i then R ∪ (Y i \ R) else Y j \ R
  have hPi : P i = R ∪ (Y i \ R) := by simp [P]
  have hPj : ∀ j, j ≠ i → P j = Y j \ R := fun j hj => by simp [P, hj]
  have hP : IsKPart P := by
    refine ⟨fun j => ?_, fun a b hab => ?_, fun v => ?_⟩
    · by_cases hj : j = i
      · subst hj; rw [hPi, union_sdiff_self_eq_union]
        exact (hY.1.nonempty j).mono subset_union_right
      · rw [hPj j hj, sdiff_nonempty]; exact hR j hj
    · rw [Finset.disjoint_left]
      intro v hva hvb
      by_cases ha : a = i
      · subst ha
        rw [hPi] at hva
        rw [hPj b hab.symm, mem_sdiff] at hvb
        rcases mem_union.1 hva with h | h
        · exact hvb.2 h
        · exact hab (hY.1.eq_of_mem (mem_sdiff.1 h).1 hvb.1)
      · rw [hPj a ha, mem_sdiff] at hva
        by_cases hb : b = i
        · subst hb
          rw [hPi] at hvb
          rcases mem_union.1 hvb with h | h
          · exact hva.2 h
          · exact hab (hY.1.eq_of_mem hva.1 (mem_sdiff.1 h).1)
        · rw [hPj b hb, mem_sdiff] at hvb
          exact hab (hY.1.eq_of_mem hva.1 hvb.1)
    · by_cases hv : v ∈ R
      · exact ⟨i, by rw [hPi]; exact mem_union_left _ hv⟩
      · obtain ⟨j, hj⟩ := hY.1.cover v
        refine ⟨j, ?_⟩
        by_cases hji : j = i
        · subst hji; rw [hPi]; exact mem_union_right _ (mem_sdiff.2 ⟨hj, hv⟩)
        · rw [hPj j hji]; exact mem_sdiff.2 ⟨hj, hv⟩
  have h1 := hY.2 P hP
  have h2 : cost f P ≤ f R + ∑ j, f (Y j \ R) := by
    rw [cost, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i), hPi,
      sum_congr rfl fun j hj => by rw [hPj j (mem_erase.1 hj).1]]
    linarith [hf.union_le h0 (disjoint_sdiff (s := R) (t := Y i))]
  rw [resid]; linarith

variable [Fintype V]

/-- Any set avoiding all forced sets `L_j` with `j ≠ i` has nonnegative residual cost. -/
lemma resid_nonneg_of_low (hf : Submodular f) (h0 : f ∅ = 0) (hY : IsMinKPart f Y)
    (hU : IsProfile U) (hF : Feasible U Y) (i : Fin k)
    {R : Finset V} (hR : ∀ j, j ≠ i → Disjoint R (low U j)) : 0 ≤ resid f Y R := by
  refine resid_nonneg hf h0 hY i fun j hj hsub => ?_
  obtain ⟨v, hv⟩ := hU.low_nonempty j
  exact Finset.disjoint_left.1 (hR j hj) (hsub (hF.low_subset hY.1 j hv)) hv

/-- Lemma 4.1. -/
lemma transfer (hf : Submodular f) (h0 : f ∅ = 0) (hY : IsMinKPart f Y) (hU : IsProfile U)
    (hF : Feasible U Y) {Q : Finset V} (h2 : Q ⊆ U i) :
    0 ≤ resid f Y (Y i ∪ Q) ∧ resid f Y (Y i ∪ Q) ≤ hfun f U i Q - hfun f U i (Q ∩ Y i) := by
  have hSU : Y i ∪ Q ⊆ U i := union_subset (hF i) h2
  refine ⟨resid_nonneg_of_low hf h0 hY hU hF i fun j hj => ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv hl
    exact hj (IsProfile.low_mem_unique hl (hSU hv)).symm
  have key : resid f Y (Y i ∪ Q) ≤ hfun f U i (Y i ∪ Q) - hfun f U i (Y i) := by
    have e1 : ∀ A ∈ fam U i, ∑ l ∈ labs U i A, (f (Y l \ (Y i ∪ Q)) - f (Y l)) ≤
        f (A \ (Y i ∪ Q)) - f (A \ Y i) := by
      intro A hA
      have e2 := hF.sdiff_eq hY.1 hA
      have e3 : A \ (Y i ∪ Q) = (labs U i A).biUnion fun l => Y l \ (Y i ∪ Q) := by
        have e2' : ∀ v, (v ∈ A ∧ v ∉ Y i) ↔ ∃ l ∈ labs U i A, v ∈ Y l := fun v => by
          rw [← mem_sdiff, e2, mem_biUnion]
        have e2'' : A \ (Y i ∪ Q) = (A \ Y i) \ Q := by
          ext v; simp only [mem_sdiff, mem_union]; tauto
        rw [e2'']
        ext v
        simp only [mem_sdiff, mem_biUnion, mem_union, e2']
        constructor
        · rintro ⟨⟨l, hl, hv⟩, hvQ⟩
          refine ⟨l, hl, hv, ?_⟩
          rintro (h | h)
          · exact (mem_labs.1 hl).1 (hY.1.eq_of_mem hv h)
          · exact hvQ h
        · rintro ⟨l, hl, hv, hn⟩
          exact ⟨⟨l, hl, hv⟩, fun h => hn (Or.inr h)⟩
      have e4 := split_mono hf (labs U i A) (fun l => Y l \ (Y i ∪ Q)) Y
        (fun l _ => sdiff_subset) (fun a _ b _ hab => hY.1.disjoint a b hab)
      rw [e2, e3, sum_sub_distrib]; linarith
    have e5 := sum_le_sum e1
    rw [sum_fam_labs, sum_sub_distrib, sum_sub_distrib] at e5
    have e6 : Y i \ (Y i ∪ Q) = ∅ := by
      rw [sdiff_eq_empty_iff_subset]; exact subset_union_left
    rw [resid, cost, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => f (Y j))
      (mem_univ i), e6, h0, hfun, hfun]
    linarith
  have := hfun_submodular hf U i Q (Y i)
  rw [union_comm Q] at this
  linarith

lemma hfun_inter_le (hf : Submodular f) (h0 : f ∅ = 0) (hY : IsMinKPart f Y) (hU : IsProfile U)
    (hF : Feasible U Y) {Q : Finset V} (h2 : Q ⊆ U i) :
    hfun f U i (Q ∩ Y i) ≤ hfun f U i Q := by
  have := transfer hf h0 hY hU hF h2; linarith [this.1, this.2]

/-- `h_i` has a minimizer contained in `Y_i`. -/
lemma exists_lam_subset (hf : Submodular f) (h0 : f ∅ = 0) (hY : IsMinKPart f Y)
    (hU : IsProfile U) (hF : Feasible U Y) (i : Fin k) :
    ∃ Q, low U i ⊆ Q ∧ Q ⊆ Y i ∧ hfun f U i Q = lam f U i := by
  obtain ⟨Q, h1, h2, h⟩ := hU.exists_lam f i
  have hl := subset_inter h1 (hF.low_subset hY.1 i)
  exact ⟨Q ∩ Y i, hl, inter_subset_right, le_antisymm
    (h ▸ hfun_inter_le hf h0 hY hU hF h2) (lam_le hl (inter_subset_left.trans h2))⟩

/-- For `v ∈ Y_i`, the minimum defining `Δ_i(v)` is attained inside `Y_i`. -/
lemma exists_delta_subset (hf : Submodular f) (h0 : f ∅ = 0) (hY : IsMinKPart f Y)
    (hU : IsProfile U) (hF : Feasible U Y) (hv : v ∈ Y i) :
    ∃ Q, low U i ⊆ Q ∧ v ∈ Q ∧ Q ⊆ Y i ∧ hfun f U i Q = lam f U i + delta f U i v := by
  obtain ⟨Q, h1, hvQ, h2, h⟩ := hU.exists_delta f (hF i hv)
  have hl := subset_inter h1 (hF.low_subset hY.1 i)
  have hv' : v ∈ Q ∩ Y i := mem_inter.2 ⟨hvQ, hv⟩
  exact ⟨Q ∩ Y i, hl, hv', inter_subset_right, le_antisymm
    (h ▸ hfun_inter_le hf h0 hY hU hF h2) (lam_add_delta_le hl hv' (inter_subset_left.trans h2))⟩

/-- `s_i`: the least cost of splitting a nonempty subset of `Y_i \ L_i` off `Y_i`. -/
noncomputable def sCost (f : Finset V → ℝ) (Y U : Fin k → Finset V) (i : Fin k) : ℝ :=
  minOn ((Y i \ low U i).powerset.erase ∅) (resid f Y)

lemma sCost_le {T : Finset V} (hT : T ⊆ Y i \ low U i) (hne : T.Nonempty) :
    sCost f Y U i ≤ resid f Y T :=
  minOn_le _ (mem_erase.2 ⟨hne.ne_empty, mem_powerset.2 hT⟩)

lemma sCost_index_nonempty (h : (Y i \ low U i).Nonempty) :
    ((Y i \ low U i).powerset.erase ∅).Nonempty :=
  ⟨_, mem_erase.2 ⟨h.ne_empty, mem_powerset.2 (Subset.refl _)⟩⟩

lemma le_sCost (h : (Y i \ low U i).Nonempty) {c : ℝ}
    (hc : ∀ T, T ⊆ Y i \ low U i → T.Nonempty → c ≤ resid f Y T) : c ≤ sCost f Y U i :=
  le_minOn _ (sCost_index_nonempty h) fun T hT =>
    hc T (mem_powerset.1 (mem_erase.1 hT).2) (nonempty_iff_ne_empty.2 (mem_erase.1 hT).1)

/-! ### Initial assignments -/

omit [Fintype V] in
/-- `𝒬` is a partition of `Q` into nonempty sets. -/
structure IsSetPart (𝒬 : Finset (Finset V)) (Q : Finset V) : Prop where
  nonempty : ∀ A ∈ 𝒬, A.Nonempty
  disjoint : ∀ A ∈ 𝒬, ∀ B ∈ 𝒬, A ≠ B → Disjoint A B
  union : 𝒬.biUnion id = Q

omit [Fintype V] in
lemma IsSetPart.subset {𝒬 : Finset (Finset V)} {Q A : Finset V} (h : IsSetPart 𝒬 Q)
    (hA : A ∈ 𝒬) : A ⊆ Q := h.union ▸ subset_biUnion_of_mem id hA

omit [Fintype V] in
/-- Merging partitions of two disjoint sets. -/
lemma IsSetPart.union_disjoint {𝒬 𝒬' : Finset (Finset V)} {Q Q' : Finset V}
    (h : IsSetPart 𝒬 Q) (h' : IsSetPart 𝒬' Q') (hd : Disjoint Q Q') :
    Disjoint 𝒬 𝒬' ∧ IsSetPart (𝒬 ∪ 𝒬') (Q ∪ Q') := by
  have hx : ∀ A ∈ 𝒬, ∀ B ∈ 𝒬', Disjoint A B := fun A hA B hB =>
    hd.mono (h.subset hA) (h'.subset hB)
  refine ⟨?_, ⟨?_, ?_, ?_⟩⟩
  · rw [Finset.disjoint_left]
    intro A hA hA'
    exact (h.nonempty A hA).ne_empty (disjoint_self.1 (hx A hA A hA'))
  · intro A hA
    rcases mem_union.1 hA with hA | hA
    exacts [h.nonempty A hA, h'.nonempty A hA]
  · intro A hA B hB hne
    rcases mem_union.1 hA with hA | hA <;> rcases mem_union.1 hB with hB | hB
    exacts [h.disjoint A hA B hB hne, hx A hA B hB, (hx B hB A hA).symm,
      h'.disjoint A hA B hB hne]
  · rw [union_biUnion, h.union, h'.union]

omit [Fintype V] in
lemma isSetPart_singleton {Q : Finset V} (h : Q.Nonempty) : IsSetPart {Q} Q :=
  ⟨by simpa, by simp +contextual, by simp⟩

/-- The minimum cost of splitting a nonempty subset of `Z \ H` off `Z`. -/
noncomputable def splitMin (f : Finset V → ℝ) (Z H : Finset V) : ℝ :=
  minOn ((Z \ H).powerset.erase ∅) fun T => f T + f (Z \ T) - f Z

/-- Lemma 4.2, stated with an arbitrary upper bound `c` for the minimum splitting cost. -/
lemma initial_aux (hf : Submodular f) (Z : Finset V) (y : V) (hy : y ∈ Z) (q : ℕ)
    (hq : q + 1 ≤ Z.card) :
    ∃ H ⊆ Z, H.card = q + 1 ∧ y ∈ H ∧ ∀ c : ℝ, (q + 1 < Z.card → splitMin f Z H ≤ c) →
      (q + 1 < Z.card) →
      ∀ Q, H ⊆ Q → Q ⊆ Z → ∀ d ≤ q, ∃ 𝒬, IsSetPart 𝒬 Q ∧ 𝒬.card = d + 1 ∧
        ∑ A ∈ 𝒬, f A ≤ f Q + d * c := by
  induction q with
  | zero =>
    refine ⟨{y}, by simpa, by simp, by simp, fun c _ _ Q hQ _ d hd => ?_⟩
    obtain rfl : d = 0 := by omega
    exact ⟨{Q}, isSetPart_singleton ⟨y, hQ (by simp)⟩, by simp, by simp⟩
  | succ q ih =>
    obtain ⟨H, hHZ, hcard, hyH, hH⟩ := ih (by omega)
    have hne : (Z \ H).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset hHZ]; omega
    have hidx : ((Z \ H).powerset.erase ∅).Nonempty :=
      ⟨_, mem_erase.2 ⟨hne.ne_empty, mem_powerset.2 (Subset.refl _)⟩⟩
    obtain ⟨T, hT, hTmin⟩ := exists_minOn (fun T => f T + f (Z \ T) - f Z) hidx
    rw [mem_erase, mem_powerset] at hT
    obtain ⟨t, ht⟩ := nonempty_iff_ne_empty.2 hT.1
    have htZ := mem_sdiff.1 (hT.2 ht)
    refine ⟨insert t H, insert_subset htZ.1 hHZ, by rw [card_insert_of_notMem htZ.2, hcard],
      mem_insert_of_mem hyH, fun c hc hlt Q hQ hQZ d hd => ?_⟩
    have hmono : splitMin f Z H ≤ c := by
      refine le_trans ?_ (hc hlt)
      have hne' : (Z \ insert t H).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset (insert_subset htZ.1 hHZ),
          card_insert_of_notMem htZ.2]; omega
      refine le_minOn _ ⟨_, mem_erase.2 ⟨hne'.ne_empty, mem_powerset.2 (Subset.refl _)⟩⟩ ?_
      intro T' hT'
      refine minOn_le (fun T => f T + f (Z \ T) - f Z) (mem_erase.2 ⟨(mem_erase.1 hT').1, ?_⟩)
      exact mem_powerset.2 ((mem_powerset.1 (mem_erase.1 hT').2).trans
        (sdiff_subset_sdiff (Subset.refl _) (subset_insert _ _)))
    have hHQ : H ⊆ Q := (subset_insert _ _).trans hQ
    rcases Nat.lt_or_ge q d with hd' | hd'
    · -- split off `Q ∩ T`
      have hH1 : H ⊆ Q \ T := fun v hv =>
        mem_sdiff.2 ⟨hHQ hv, fun h => (mem_sdiff.1 (hT.2 h)).2 hv⟩
      obtain ⟨𝒬, h𝒬, hc𝒬, hs𝒬⟩ := hH c (fun _ => hmono) (by omega) (Q \ T) hH1
        (sdiff_subset.trans hQZ) (d - 1) (by omega)
      have hP : IsSetPart {Q ∩ T} (Q ∩ T) :=
        isSetPart_singleton ⟨t, mem_inter.2 ⟨hQ (mem_insert_self _ _), ht⟩⟩
      have hdis : Disjoint (Q ∩ T) (Q \ T) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        exact (mem_sdiff.1 h2).2 (mem_inter.1 h1).2
      have hun : Q ∩ T ∪ Q \ T = Q := by ext v; simp; tauto
      obtain ⟨hd1, hpart⟩ := hP.union_disjoint h𝒬 hdis
      refine ⟨_, hun ▸ hpart, by rw [card_union_of_disjoint hd1, hc𝒬]; simp; omega, ?_⟩
      rw [sum_union hd1, sum_singleton]
      have hTZ : T ⊆ Z := hT.2.trans sdiff_subset
      have e := split_mono_two hf (inter_subset_right (s₁ := Q) (s₂ := T))
        (sdiff_subset_sdiff hQZ (Subset.refl T)) (disjoint_sdiff (s := T) (t := Z))
      rw [hun, union_sdiff_of_subset hTZ] at e
      have e' : f T + f (Z \ T) - f Z ≤ c := hTmin.trans_le hmono
      have e'' : ((d - 1 : ℕ) : ℝ) = d - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [e''] at hs𝒬
      linarith
    · exact hH c (fun _ => hmono) (by omega) Q hHQ hQZ d hd'

/-- Lemma 4.2. -/
lemma initial (hf : Submodular f) (Z : Finset V) (y : V) (hy : y ∈ Z) (q : ℕ)
    (hq1 : 1 ≤ q) (hq : q < Z.card) :
    ∃ H ⊆ Z, H.card = q ∧ y ∈ H ∧ ∀ Q, H ⊆ Q → Q ⊆ Z → ∀ d < q,
      ∃ 𝒬, IsSetPart 𝒬 Q ∧ 𝒬.card = d + 1 ∧ ∑ A ∈ 𝒬, f A - f Q ≤ d * splitMin f Z H := by
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  obtain ⟨H, h1, h2, h3, h4⟩ := initial_aux hf Z y hy q (by omega)
  refine ⟨H, h1, h2, h3, fun Q hQ hQZ d hd => ?_⟩
  obtain ⟨𝒬, a, b, c⟩ := h4 _ (fun _ => le_rfl) hq Q hQ hQZ d (by omega)
  exact ⟨𝒬, a, b, by linarith⟩

set_option maxHeartbeats 1000000 in
/-- The sets `H_i` of Lemma 4.3: once every vertex of `H_i` is assigned `i`, the strict upper
bound `f(𝒴) - λ_i < d_i s_i` holds, and it survives further deletions preserving `𝒴`. -/
lemma exists_initial_sets (hf : Submodular f) (h0 : f ∅ = 0) (hY : IsUniqueMin f Y)
    (hU : IsProfile U) (hF : Feasible U Y) (hk : 2 ≤ k) :
    ∃ H : Fin k → Finset V, (∀ i, H i ⊆ Y i) ∧ (∀ i, (H i \ low U i).card ≤ k - 2) ∧
      ∀ U', IsProfile U' → Feasible U' Y → (∀ i, H i ⊆ low U' i) →
        ∀ i, low U' i ≠ Y i → 0 < deficit U' i →
          cost f Y - lam f U' i < deficit U' i * sCost f Y U' i := by
  have hex : ∀ i, ∃ H ⊆ Y i, (H \ low U i).card ≤ k - 2 ∧
      ∀ U', IsProfile U' → Feasible U' Y → H ⊆ low U' i → low U' i ≠ Y i → 0 < deficit U' i →
          cost f Y - lam f U' i < deficit U' i * sCost f Y U' i := by
    intro i
    obtain ⟨y, hy⟩ := hU.low_nonempty i
    have hyY := hF.low_subset hY.1 i hy
    have hcard : ∀ H : Finset V, H.card ≤ k - 1 → y ∈ H → (H \ low U i).card ≤ k - 2 := by
      intro H hH hyH
      have : H \ low U i ⊆ H.erase y := fun v hv => by
        rw [mem_sdiff] at hv
        exact mem_erase.2 ⟨fun h => hv.2 (h ▸ hy), hv.1⟩
      have := card_le_card this
      rw [card_erase_of_mem hyH] at this
      omega
    rcases Nat.lt_or_ge (k - 1) (Y i).card with hlt | hle
    · obtain ⟨H, hHY, hHc, hyH, hH⟩ := initial hf (Y i) y hyY (k - 1) (by omega) hlt
      refine ⟨H, hHY, hcard H hHc.le hyH, fun U' hU' hF' hHU' hne hd => ?_⟩
      obtain ⟨Q, hQ1, hQ2, hQ⟩ := exists_lam_subset hf h0 hY.isMin hU' hF' i
      have hlowY := hF'.low_subset hY.1 i
      have hne' : (Y i \ low U' i).Nonempty := by
        rw [sdiff_nonempty]; exact fun h => hne (Subset.antisymm hlowY h)
      have hdk := deficit_le U' i
      obtain ⟨𝒬, h𝒬, hcard𝒬, hsum⟩ := hH Q (hHU'.trans hQ1) hQ2 (deficit U' i) (by omega)
      -- `s ≤ s_i`
      have hs : splitMin f (Y i) H ≤ sCost f Y U' i := by
        refine le_sCost hne' fun T hT hTne => ?_
        rw [resid_of_subset hY.1 (hT.trans sdiff_subset)]
        exact minOn_le (fun T => f T + f (Y i \ T) - f (Y i)) (mem_erase.2 ⟨hTne.ne_empty,
          mem_powerset.2 (hT.trans (sdiff_subset_sdiff (Subset.refl _) hHU'))⟩)
      -- the sets `A \ Q`
      have hQU : Q ⊆ U' i := hQ2.trans (hF' i)
      have hinj : Set.InjOn (fun A => A \ Q) (fam U' i : Set (Finset V)) := by
        intro A hA B hB hAB
        by_contra hne
        obtain ⟨v, hv⟩ := hU'.sdiff_nonempty hA hQU
        have hv' : v ∈ B \ Q := by have h := hAB; simp only at h; exact h ▸ hv
        exact Finset.disjoint_left.1 (fam_disjoint hA hB hne) (mem_sdiff.1 hv).1
          (mem_sdiff.1 hv').1
      have hrest : IsSetPart ((fam U' i).image fun A => A \ Q) (univ \ Q) := by
        refine ⟨?_, ?_, ?_⟩
        · intro A' hA'
          obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
          exact hU'.sdiff_nonempty hA hQU
        · intro A' hA' B' hB' hne'
          obtain ⟨A, hA, rfl⟩ := mem_image.1 hA'
          obtain ⟨B, hB, rfl⟩ := mem_image.1 hB'
          exact (fam_disjoint hA hB fun h => hne' (by rw [h])).mono sdiff_subset sdiff_subset
        · ext v
          simp only [mem_biUnion, mem_image, id, mem_sdiff, mem_univ, true_and]
          constructor
          · rintro ⟨_, ⟨A, _, rfl⟩, hv⟩; exact (mem_sdiff.1 hv).2
          · intro hv
            obtain ⟨A, hA, hvA⟩ := not_mem_low_iff.1 fun h => hv (hQ1 h)
            exact ⟨_, ⟨A, hA, rfl⟩, mem_sdiff.2 ⟨hvA, hv⟩⟩
      obtain ⟨hdis, hpart⟩ := h𝒬.union_disjoint hrest disjoint_sdiff
      obtain ⟨P, hP, hPim⟩ := exists_labeling (k := k)
        (𝒬 ∪ (fam U' i).image fun A => A \ Q)
        (by
          rw [card_union_of_disjoint hdis, card_image_of_injOn hinj, hcard𝒬]
          have := deficit_add_card U' i; omega)
        hpart.nonempty hpart.disjoint
        (by
          intro v
          have : v ∈ (𝒬 ∪ (fam U' i).image fun A => A \ Q).biUnion id := by
            rw [hpart.union]; simp
          simpa using this)
      have hcost : cost f P = ∑ A ∈ 𝒬, f A + ∑ A ∈ fam U' i, f (A \ Q) := by
        rw [hP.cost_eq_sum_image, hPim, sum_union hdis, sum_image hinj]
      have hle : cost f P ≤ lam f U' i + deficit U' i * sCost f Y U' i := by
        rw [hcost, ← hQ, hfun]
        have : (deficit U' i : ℝ) * splitMin f (Y i) H ≤ deficit U' i * sCost f Y U' i := by
          gcongr
        linarith
      by_contra hcon
      have himg := hY.2 P hP (by linarith)
      -- some part of `𝒬` is a proper nonempty subset of `Y i`
      have h2card : 1 < 𝒬.card := by omega
      obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.1 h2card
      have hin : ∀ A ∈ 𝒬, A = Y i := by
        intro A hA
        have : A ∈ univ.image Y := by
          rw [← himg, hPim]; exact mem_union_left _ hA
        obtain ⟨l, _, hl⟩ := mem_image.1 this
        obtain ⟨v, hv⟩ := h𝒬.nonempty A hA
        have : l = i := hY.1.eq_of_mem (hl ▸ hv) (hQ2 (h𝒬.subset hA hv))
        rw [← hl, this]
      exact hAB ((hin A hA).trans (hin B hB).symm)
    · refine ⟨Y i, Subset.refl _, hcard _ hle hyY, fun U' hU' hF' h hne _ => ?_⟩
      exact absurd (Subset.antisymm (hF'.low_subset hY.1 i) h) hne
  choose H h1 h2 h3 using hex
  exact ⟨H, h1, h2, fun U' hU' hF' h i => h3 i U' hU' hF' (h i)⟩

/-- Lemma 4.4. -/
lemma pair (hf : Submodular f) (h0 : f ∅ = 0) (hY : IsMinKPart f Y) (hU : IsProfile U)
    (hF : Feasible U Y) (hij : i ≠ j) (hvi : v ∈ Y i) (hvj : v ∈ U j) :
    v ∈ Y i \ low U i ∧ ∃ T, Y i ∪ Y j ⊆ T ∧ T ⊆ U i ∪ U j ∧
      resid f Y T ≤ delta f U j v - sCost f Y U i := by
  have hvl : v ∈ Y i \ low U i := mem_sdiff.2 ⟨hvi, fun h => mem_low.1 h j hij.symm hvj⟩
  refine ⟨hvl, ?_⟩
  obtain ⟨Q, h1, hvQ, h2, hQ⟩ := hU.exists_delta f hvj
  have ht := (transfer hf h0 hY hU hF h2).2
  have hl : lam f U j ≤ hfun f U j (Q ∩ Y j) :=
    lam_le (subset_inter h1 (hF.low_subset hY.1 j)) (inter_subset_left.trans h2)
  have hsub := resid_submodular hf Y (Y j ∪ Q) (Y i)
  have hs : sCost f Y U i ≤ resid f Y ((Y j ∪ Q) ∩ Y i) := by
    refine sCost_le (fun w hw => ?_) ⟨v, mem_inter.2 ⟨mem_union_right _ hvQ, hvi⟩⟩
    rw [mem_inter, mem_union] at hw
    refine mem_sdiff.2 ⟨hw.2, fun hlow => ?_⟩
    have hwU : w ∈ U j := hw.1.elim (fun h => hF j h) fun h => h2 h
    exact mem_low.1 hlow j hij.symm hwU
  rw [resid_part hY.1 h0 i] at hsub
  refine ⟨(Y j ∪ Q) ∪ Y i, ?_, ?_, by linarith⟩
  · exact union_subset subset_union_right (subset_union_left.trans subset_union_left)
  · exact union_subset ((union_subset (hF j) h2).trans subset_union_right)
      ((hF i).trans subset_union_left)

end SubK
