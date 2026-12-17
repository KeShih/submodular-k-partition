import SubK.Algorithm

/-!
# Separating two terminals in a 3-partition

Section 7 of the paper. The labels `1, 2, 3` of the paper are `0, 1, 2 : Fin 3` here.
`terminal_cut` is Lemma 7.2, `separate` is the algorithm of Figure 7.1, and `terminals` is
Theorem 7.1.
-/

namespace SubK

open Finset Prog

variable {n : ℕ}

/-- A 3-partition separating the terminals `s ∈ V_1` and `t ∈ V_2`. -/
def IsSep {V : Type*} [DecidableEq V] (s t : V) (P : Fin 3 → Finset V) : Prop :=
  IsKPart P ∧ s ∈ P 0 ∧ t ∈ P 1

/-- A minimum `{s, t}`-separating 3-partition. -/
def IsMinSep {V : Type*} [DecidableEq V] (f : Finset V → ℝ) (s t : V)
    (P : Fin 3 → Finset V) : Prop :=
  IsSep s t P ∧ ∀ P', IsSep s t P' → cost f P ≤ cost f P'

/-- `S` is the side of a minimum cut with `s, u ∈ S` and `t, v ∉ S`. -/
def IsMinCut {V : Type*} [DecidableEq V] [Fintype V] (f : Finset V → ℝ) (s t u v : V)
    (S : Finset V) : Prop :=
  (s ∈ S ∧ u ∈ S ∧ t ∉ S ∧ v ∉ S) ∧
    ∀ S', s ∈ S' → u ∈ S' → t ∉ S' → v ∉ S' → f S + f Sᶜ ≤ f S' + f S'ᶜ

/-! ### Lemma 7.2 -/

section Cut

variable {V : Type*} [DecidableEq V] [Fintype V] {f : Finset V → ℝ} {s t u v : V}
  {Y : Fin 3 → Finset V} {S : Finset V}

lemma isSep_iff {P : Fin 3 → Finset V} : IsSep s t P ↔
    ((s ∈ P 0 ∧ t ∈ P 1 ∧ (P 2).Nonempty) ∧
      (∀ w, (w ∈ P 0 → w ∉ P 1) ∧ (w ∈ P 0 → w ∉ P 2) ∧ (w ∈ P 1 → w ∉ P 2)) ∧
      ∀ w, w ∈ P 0 ∨ w ∈ P 1 ∨ w ∈ P 2) := by
  constructor
  · rintro ⟨hP, hs, ht⟩
    refine ⟨⟨hs, ht, hP.nonempty 2⟩, fun w => ⟨?_, ?_, ?_⟩, fun w => ?_⟩
    · exact fun h h' => absurd (hP.eq_of_mem h h') (by decide)
    · exact fun h h' => absurd (hP.eq_of_mem h h') (by decide)
    · exact fun h h' => absurd (hP.eq_of_mem h h') (by decide)
    · obtain ⟨i, hi⟩ := hP.cover w
      fin_cases i
      exacts [Or.inl hi, Or.inr (Or.inl hi), Or.inr (Or.inr hi)]
  · rintro ⟨⟨hs, ht, h2⟩, hd, hc⟩
    refine ⟨⟨fun i => ?_, fun i j hij => ?_, fun w => ?_⟩, hs, ht⟩
    · fin_cases i
      exacts [⟨s, hs⟩, ⟨t, ht⟩, h2]
    · rw [Finset.disjoint_left]
      intro w h1 h2
      have := hd w
      fin_cases i <;> fin_cases j <;> simp_all
    · rcases hc w with h | h | h
      exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

lemma cost_three (f : Finset V → ℝ) (P : Fin 3 → Finset V) :
    cost f P = f (P 0) + f (P 1) + f (P 2) := by
  rw [cost, Fin.sum_univ_three]

/-- Lemma 7.2, first implication. -/
lemma terminal_cut (hf : Submodular f) (hY : IsMinSep f s t Y)
    (hmin : ∀ P, IsMinSep f s t P → (Y 2).card ≤ (P 2).card)
    (hS : IsMinCut f s t u v S) (hu : u ∈ Y 2) (hv : v ∈ Y 1) : Y 2 ⊆ S := by
  obtain ⟨⟨hsS, huS, htS, hvS⟩, hSmin⟩ := hS
  obtain ⟨⟨hs, ht, _⟩, hd, hc⟩ := isSep_iff.1 hY.1
  -- the exchange
  let P : Fin 3 → Finset V := ![S ∩ Y 0, Sᶜ ∪ Y 1, S ∩ Y 2]
  have hP : IsSep s t P := by
    rw [isSep_iff]
    refine ⟨⟨mem_inter.2 ⟨hsS, hs⟩, mem_union_right _ ht, u, mem_inter.2 ⟨huS, hu⟩⟩,
      fun w => ?_, fun w => ?_⟩
    · have := hd w
      simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mem_inter,
        mem_union, mem_compl]
      tauto
    · have := hc w
      simp only [P, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mem_inter,
        mem_union, mem_compl]
      tauto
  have hcomp : (S ∪ Y 0 ∪ Y 2)ᶜ = Sᶜ ∩ Y 1 := by
    ext w
    have := hd w
    have := hc w
    simp only [mem_compl, mem_union, mem_inter]
    tauto
  have e1 := hf S (Y 0)
  have e2 := hf (S ∪ Y 0) (Y 2)
  have e3 := hf Sᶜ (Y 1)
  have e4 : (S ∪ Y 0) ∩ Y 2 = S ∩ Y 2 := by
    ext w
    have := hd w
    simp only [mem_union, mem_inter]
    tauto
  rw [e4] at e2
  have e5 := hSmin (S ∪ Y 0 ∪ Y 2) (by simp [hsS]) (by simp [huS])
    (by
      have := hd t
      simp only [mem_union]; tauto)
    (by
      have := hd v
      simp only [mem_union]; tauto)
  rw [hcomp] at e5
  have e6 : cost f P ≤ cost f Y := by
    rw [cost_three, cost_three]
    change f (S ∩ Y 0) + f (Sᶜ ∪ Y 1) + f (S ∩ Y 2) ≤ _
    linarith
  have hPm : IsMinSep f s t P := ⟨hP, fun P' hP' => e6.trans (hY.2 P' hP')⟩
  have h7 : S ∩ Y 2 = Y 2 := eq_of_subset_of_card_le inter_subset_right (hmin P hPm)
  exact inter_eq_right.1 h7

/-- Exchange the roles of the two terminals. -/
lemma isSep_swap {P : Fin 3 → Finset V} (h : IsSep s t P) : IsSep t s ![P 1, P 0, P 2] := by
  obtain ⟨⟨hs, ht, h2⟩, hd, hc⟩ := isSep_iff.1 h
  rw [isSep_iff]
  refine ⟨⟨ht, hs, h2⟩, fun w => ?_, fun w => ?_⟩
  · have := hd w
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    tauto
  · have := hc w
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    tauto

lemma cost_swap (f : Finset V → ℝ) (P : Fin 3 → Finset V) :
    cost f ![P 1, P 0, P 2] = cost f P := by
  rw [cost_three, cost_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma isMinSep_swap {P : Fin 3 → Finset V} (h : IsMinSep f s t P) :
    IsMinSep f t s ![P 1, P 0, P 2] := by
  refine ⟨isSep_swap h.1, fun P' hP' => ?_⟩
  rw [cost_swap, ← cost_swap f P']
  exact h.2 _ (isSep_swap hP')

/-- Lemma 7.2, second implication. -/
lemma terminal_cut' (hf : Submodular f) (hY : IsMinSep f s t Y)
    (hmin : ∀ P, IsMinSep f s t P → (Y 2).card ≤ (P 2).card)
    (hS : IsMinCut f s t u v S) (hu : u ∈ Y 0) (hv : v ∈ Y 2) : Y 2 ⊆ Sᶜ := by
  refine terminal_cut (Y := ![Y 1, Y 0, Y 2]) (u := v) (v := u) hf (isMinSep_swap hY) ?_ ?_ hv hu
  · intro P hP
    have := hmin _ (isMinSep_swap hP)
    exact this
  · obtain ⟨⟨hsS, huS, htS, hvS⟩, hSmin⟩ := hS
    refine ⟨⟨by simpa, by simpa, by simpa, by simpa⟩, fun S' h1 h2 h3 h4 => ?_⟩
    have := hSmin S'ᶜ (by simpa) (by simpa) (by simpa) (by simpa)
    rw [compl_compl] at this ⊢
    linarith

end Cut

/-! ### Reachability -/

/-- One step of the closure under arcs. -/
def stepR (arc : Fin n → Fin n → Bool) (A : Finset (Fin n)) : Finset (Fin n) :=
  A ∪ univ.filter fun v => ∃ u ∈ A, arc u v

/-- The vertices reachable from `x`, including `x`. -/
def reachSet (arc : Fin n → Fin n → Bool) (x : Fin n) : Finset (Fin n) := (stepR arc)^[n] {x}

lemma subset_stepR (arc : Fin n → Fin n → Bool) (A : Finset (Fin n)) : A ⊆ stepR arc A :=
  subset_union_left

lemma stepR_iterate_card (arc : Fin n → Fin n → Bool) (x : Fin n) (m : ℕ) :
    stepR arc ((stepR arc)^[m] {x}) = (stepR arc)^[m] {x} ∨
      m + 1 ≤ ((stepR arc)^[m] {x}).card := by
  induction m with
  | zero => right; simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h
    · left; rw [h, h]
    · by_cases he : stepR arc ((stepR arc)^[m] {x}) = (stepR arc)^[m] {x}
      · left; rw [he, he]
      · right
        have := card_lt_card ((subset_stepR arc ((stepR arc)^[m] {x})).ssubset_of_ne (Ne.symm he))
        omega

lemma stepR_reachSet (arc : Fin n → Fin n → Bool) (x : Fin n) :
    stepR arc (reachSet arc x) = reachSet arc x := by
  rcases stepR_iterate_card arc x n with h | h
  · exact h
  · have := card_le_univ ((stepR arc)^[n] {x})
    rw [Fintype.card_fin] at this
    omega

lemma reachSet_closed {arc : Fin n → Fin n → Bool} {x u v : Fin n} (hu : u ∈ reachSet arc x)
    (h : arc u v) : v ∈ reachSet arc x := by
  rw [← stepR_reachSet]
  exact mem_union_right _ (by simpa using ⟨u, hu, h⟩)

lemma iterate_subset {arc : Fin n → Fin n → Bool} {A : Finset (Fin n)}
    (hA : ∀ u ∈ A, ∀ v, arc u v → v ∈ A) {x : Fin n} (hx : x ∈ A) (m : ℕ) :
    (stepR arc)^[m] {x} ⊆ A := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    refine union_subset ih fun v hv => ?_
    obtain ⟨u, hu, h⟩ := (mem_filter.1 hv).2
    exact hA u (ih hu) v h

/-- `reachSet` is the smallest set containing `x` and closed under arcs. -/
lemma reachSet_subset {arc : Fin n → Fin n → Bool} {A : Finset (Fin n)}
    (hA : ∀ u ∈ A, ∀ v, arc u v → v ∈ A) {x : Fin n} (hx : x ∈ A) : reachSet arc x ⊆ A :=
  iterate_subset hA hx n

lemma self_mem_reachSet (arc : Fin n → Fin n → Bool) (x : Fin n) : x ∈ reachSet arc x := by
  have : ∀ m, x ∈ (stepR arc)^[m] {x} := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply']; exact subset_stepR _ _ ih
  exact this n

/-! ### The profiles -/

/-- The nonterminals. -/
def nonterm (s t : Fin n) : Finset (Fin n) := univ.filter fun v => v ≠ s ∧ v ≠ t

/-- The arcs `u → v`: `z ∈ T_{uv} ∩ S_{vu}`. -/
def arcZ (s t : Fin n) (c : Fin n × Fin n → Finset (Fin n)) (z : Fin n) (u v : Fin n) : Bool :=
  decide (u ≠ v ∧ u ∈ nonterm s t ∧ v ∈ nonterm s t ∧ z ∉ c (u, v) ∧ z ∈ c (v, u))

/-- The set `F_x`. -/
def Fset (s t : Fin n) (c : Fin n × Fin n → Finset (Fin n)) (z x : Fin n) : Finset (Fin n) :=
  reachSet (arcZ s t c z) x

/-- The set `X_1`, with allowed labels `{1, 3}`. -/
def X1 (s t : Fin n) (c : Fin n × Fin n → Finset (Fin n)) (z x : Fin n) : Finset (Fin n) :=
  (nonterm s t \ Fset s t c z x).filter fun v => z ∉ c (x, v) ∧ z ∉ c (v, x)

/-- The set `X_2`, with allowed labels `{2, 3}`. -/
def X2 (s t : Fin n) (c : Fin n × Fin n → Finset (Fin n)) (z x : Fin n) : Finset (Fin n) :=
  (nonterm s t \ Fset s t c z x).filter fun v => z ∈ c (x, v) ∧ z ∈ c (v, x)

/-- The set `N(u)`. -/
def Nset (s t : Fin n) (c : Fin n × Fin n → Finset (Fin n)) (z x u : Fin n) : Finset (Fin n) :=
  (X2 s t c z x).filter fun v => z ∉ c (u, v)

/-- The labels allowed at `v`, when the labels on `X_1` and `X_2` are given by `a₁` and `a₂`. -/
def allow (s t : Fin n) (c : Fin n × Fin n → Finset (Fin n)) (z x : Fin n)
    (a₁ a₂ : Fin n → Finset (Fin 3)) (v : Fin n) : Finset (Fin 3) :=
  if v = s then {0} else if v = t then {1} else if v ∈ Fset s t c z x then {2}
  else if v ∈ X1 s t c z x then a₁ v else if v ∈ X2 s t c z x then a₂ v else {0, 1}

/-- The profile given by the allowed labels. -/
def prof (a : Fin n → Finset (Fin 3)) : Fin 3 → Finset (Fin n) :=
  fun j => univ.filter fun v => j ∈ a v

/-- Assign all vertices of `X_2`: `3` on `N` and `2` elsewhere. -/
def profA (s t : Fin n) (c : Fin n × Fin n → Finset (Fin n)) (z x : Fin n)
    (N : Finset (Fin n)) : Fin 3 → Finset (Fin n) :=
  prof (allow s t c z x (fun _ => {0, 2}) fun v => if v ∈ N then {2} else {1})

/-- Assign all vertices of `X_1`: `3` on `P` and `1` elsewhere. -/
def profB (s t : Fin n) (c : Fin n × Fin n → Finset (Fin n)) (z x : Fin n)
    (P : Finset (Fin n)) : Fin 3 → Finset (Fin n) :=
  prof (allow s t c z x (fun v => if v ∈ P then {2} else {0}) fun _ => {1, 2})

variable {f : Finset (Fin n) → ℝ} {s t : Fin n} {c : Fin n × Fin n → Finset (Fin n)}
  {z x : Fin n} {Y : Fin 3 → Finset (Fin n)}

lemma mem_nonterm {v : Fin n} : v ∈ nonterm s t ↔ v ≠ s ∧ v ≠ t := by simp [nonterm]

lemma mem_prof {a : Fin n → Finset (Fin 3)} {j : Fin 3} {v : Fin n} :
    v ∈ prof a j ↔ j ∈ a v := by simp [prof]

lemma prof_isProfile (hst : s ≠ t) (hx : x ∈ nonterm s t) {a₁ a₂ : Fin n → Finset (Fin 3)}
    (h1 : ∀ v, (a₁ v).Nonempty) (h2 : ∀ v, (a₂ v).Nonempty) :
    IsProfile (prof (allow s t c z x a₁ a₂)) := by
  have hx' := mem_nonterm.1 hx
  refine ⟨fun v => ?_, fun i => ?_⟩
  · have : (allow s t c z x a₁ a₂ v).Nonempty := by
      unfold allow; split_ifs <;> simp [h1, h2]
    obtain ⟨j, hj⟩ := this
    exact ⟨j, mem_prof.2 hj⟩
  · have key : ∃ v, allow s t c z x a₁ a₂ v = {i} := by
      fin_cases i
      · exact ⟨s, by simp [allow]⟩
      · exact ⟨t, by simp [allow, hst.symm]⟩
      · exact ⟨x, by simp [allow, hx'.1, hx'.2, Fset, self_mem_reachSet]⟩
    obtain ⟨v, hv⟩ := key
    exact ⟨v, mem_low.2 fun j hj h => hj (by rw [mem_prof, hv] at h; simpa using h)⟩

lemma baseAt_prof {a : Fin n → Finset (Fin 3)} {i : Fin 3}
    (h : ∀ v, ∀ p ∈ a v, ∀ q ∈ a v, p ≠ i → q ≠ i → p = q) : BaseAt (prof a) i :=
  fun v p q hp hq => h v p (mem_prof.1 hp) q (mem_prof.1 hq)

lemma profA_base (N : Finset (Fin n)) : BaseAt (profA s t c z x N) 0 := by
  refine baseAt_prof fun v => ?_
  unfold allow
  split_ifs <;> first | decide | (dsimp only; decide) | (dsimp only; split_ifs <;> decide)

lemma profB_base (P : Finset (Fin n)) : BaseAt (profB s t c z x P) 1 := by
  refine baseAt_prof fun v => ?_
  unfold allow
  split_ifs <;> first | decide | (dsimp only; decide) | (dsimp only; split_ifs <;> decide)

lemma profA_isProfile (hst : s ≠ t) (hx : x ∈ nonterm s t) (N : Finset (Fin n)) :
    IsProfile (profA s t c z x N) :=
  prof_isProfile hst hx (by simp) fun v => by split_ifs <;> simp

lemma profB_isProfile (hst : s ≠ t) (hx : x ∈ nonterm s t) (P : Finset (Fin n)) :
    IsProfile (profB s t c z x P) :=
  prof_isProfile hst hx (fun v => by split_ifs <;> simp) (by simp)

/-- Any `3`-partition feasible for such a profile separates the terminals. -/
lemma isSep_of_feasible {a₁ a₂ : Fin n → Finset (Fin 3)} (hst : s ≠ t)
    {P : Fin 3 → Finset (Fin n)} (hP : IsKPart P)
    (hF : Feasible (prof (allow s t c z x a₁ a₂)) P) : IsSep s t P := by
  refine ⟨hP, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hP.cover s
    have := mem_prof.1 (hF i hi)
    simp only [allow, if_true, mem_singleton] at this
    exact this ▸ hi
  · obtain ⟨i, hi⟩ := hP.cover t
    have := mem_prof.1 (hF i hi)
    simp only [allow, hst.symm, if_false, if_true, mem_singleton] at this
    exact this ▸ hi

/-- In the base case, `h_i(Y_i)` is the cost of a feasible partition (no normalization). -/
lemma hfun_eq_cost {k : ℕ} {U P : Fin k → Finset (Fin n)} {i : Fin k} (hU : IsProfile U)
    (hB : BaseAt U i) (hP : IsKPart P) (hF : Feasible U P) : hfun f U i (P i) = cost f P := by
  rw [hU.hfun_base hB, cost, ← add_sum_erase _ _ (mem_univ i)]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj := (mem_erase.1 hj).1
  congr 1
  ext v
  rw [mem_sdiff]
  constructor
  · rintro ⟨hvj, hvi⟩
    obtain ⟨l, hl⟩ := hP.cover v
    have hli : l ≠ i := by rintro rfl; exact hvi hl
    exact hB v l j (hF l hl) hvj hli hj ▸ hl
  · exact fun hv => ⟨hF j hv, fun hvi => hj (hP.eq_of_mem hv hvi)⟩

lemma basePart_feasible {k : ℕ} {U : Fin k → Finset (Fin n)} {i : Fin k} {Q : Finset (Fin n)}
    (hQ : Q ⊆ U i) : Feasible U (basePart U i Q) := by
  intro j
  unfold basePart; split_ifs with h
  exacts [h ▸ hQ, sdiff_subset]

/-! ### Some guess is correct -/

/-- The completeness argument: for a suitable pair `(z, x)`, one of the assignments on `X_2` or
`X_1` keeps an optimum feasible. -/
lemma exists_guess (hf : Submodular f) (hst : s ≠ t)
    (hc : ∀ u v, u ∈ nonterm s t → v ∈ nonterm s t → u ≠ v → IsMinCut f s t u v (c (u, v)))
    (hY : IsMinSep f s t Y) (hmin : ∀ P, IsMinSep f s t P → (Y 2).card ≤ (P 2).card) :
    ∃ z ∈ nonterm s t, ∃ x ∈ nonterm s t,
      (∃ u ∈ X1 s t c z x, Feasible (profA s t c z x (Nset s t c z x u)) Y) ∨
      (∃ j ≤ (X2 s t c z x).card, Feasible
        (profB s t c z x ((X1 s t c z x).filter fun u => (Nset s t c z x u).card < j)) Y) := by
  obtain ⟨⟨hs, ht, z, hz⟩, hd, hcov⟩ := isSep_iff.1 hY.1
  have hR : ∀ w ∈ Y 2, w ∈ nonterm s t := fun w hw =>
    mem_nonterm.2 ⟨fun h => (hd w).2.1 (h ▸ hs) hw, fun h => (hd w).2.2 (h ▸ ht) hw⟩
  -- consequences of Lemma 7.2
  have L1 : ∀ u v, u ∈ Y 2 → v ∈ nonterm s t → z ∉ c (u, v) → u ≠ v → v ∉ Y 1 :=
    fun u v hu hv hzc huv hv1 =>
      hzc (terminal_cut hf hY hmin (hc u v (hR u hu) hv huv) hu hv1 hz)
  have L2 : ∀ u v, u ∈ nonterm s t → v ∈ Y 2 → z ∈ c (u, v) → u ≠ v → u ∉ Y 0 :=
    fun u v hu hv hzc huv hu0 =>
      mem_compl.1 (terminal_cut' hf hY hmin (hc u v hu (hR v hv) huv) hu0 hv hz) hzc
  have harc : ∀ u v, arcZ s t c z u v = true ↔
      (u ≠ v ∧ u ∈ nonterm s t ∧ v ∈ nonterm s t ∧ z ∉ c (u, v) ∧ z ∈ c (v, u)) := by
    intro u v; simp [arcZ]
  have hclosed : ∀ u ∈ Y 2, ∀ v, arcZ s t c z u v → v ∈ Y 2 := by
    intro u hu v h
    obtain ⟨huv, _, hvR, h1, h2⟩ := (harc u v).1 h
    rcases hcov v with h0 | h1' | h2'
    · exact absurd h0 (L2 v u hvR hu h2 huv.symm)
    · exact absurd h1' (L1 u v hu hvR h1 huv)
    · exact h2'
  obtain ⟨x, hx, hxmax⟩ := exists_max_image (Y 2) (fun x => (Fset s t c z x).card) ⟨z, hz⟩
  have hFY : Fset s t c z x ⊆ Y 2 := reachSet_subset hclosed hx
  have hxF : x ∈ Fset s t c z x := self_mem_reachSet _ _
  refine ⟨z, hR z hz, x, hR x hx, ?_⟩
  -- vertices outside `F_x`
  have hX1 : ∀ v ∈ X1 s t c z x, v ∈ nonterm s t ∧ x ≠ v ∧ v ∉ Y 1 := by
    intro v hv
    simp only [X1, mem_filter, mem_sdiff] at hv
    have hxv : x ≠ v := fun h => hv.1.2 (h ▸ hxF)
    exact ⟨hv.1.1, hxv, L1 x v hx hv.1.1 hv.2.1 hxv⟩
  have hX2 : ∀ v ∈ X2 s t c z x, v ∈ nonterm s t ∧ x ≠ v ∧ v ∉ Y 0 := by
    intro v hv
    simp only [X2, mem_filter, mem_sdiff] at hv
    have hxv : x ≠ v := fun h => hv.1.2 (h ▸ hxF)
    exact ⟨hv.1.1, hxv, L2 v x hv.1.1 hx hv.2.2 hxv.symm⟩
  have hW : ∀ v ∈ nonterm s t, v ∉ Fset s t c z x → v ∉ X1 s t c z x → v ∉ X2 s t c z x →
      v ∉ Y 2 := by
    intro v hv hvF hv1 hv2 hvY
    have hxv : x ≠ v := fun h => hvF (h ▸ hxF)
    have hnot : ¬ arcZ s t c z x v = true := fun h => hvF (reachSet_closed hxF h)
    rw [harc] at hnot
    simp only [X1, X2, mem_filter, mem_sdiff] at hv1 hv2
    have hvx : arcZ s t c z v x = true := by
      rw [harc]
      have := hR x hx
      have := hxv.symm
      tauto
    have hsub : Fset s t c z x ⊆ Fset s t c z v :=
      reachSet_subset (fun a ha b hab => reachSet_closed ha hab)
        (reachSet_closed (self_mem_reachSet _ v) hvx)
    have hss : Fset s t c z x ⊂ Fset s t c z v :=
      ⟨hsub, fun h => hvF (h (self_mem_reachSet _ v))⟩
    exact absurd (hxmax v hvY) (not_le.2 (card_lt_card hss))
  -- feasibility of a profile reduces to the two sets `X_1` and `X_2`
  have hfeas : ∀ a₁ a₂ : Fin n → Finset (Fin 3),
      (∀ v ∈ X1 s t c z x, ∀ i, v ∈ Y i → i ∈ a₁ v) →
      (∀ v ∈ X2 s t c z x, ∀ i, v ∈ Y i → i ∈ a₂ v) →
      Feasible (prof (allow s t c z x a₁ a₂)) Y := by
    intro a₁ a₂ h1 h2 i v hv
    rw [mem_prof]
    unfold allow
    split_ifs with e1 e2 e3 e4 e5
    · subst e1; rw [hY.1.1.eq_of_mem hv hs]; simp
    · subst e2; rw [hY.1.1.eq_of_mem hv ht]; simp
    · rw [hY.1.1.eq_of_mem hv (hFY e3)]; simp
    · exact h1 v e4 i hv
    · exact h2 v e5 i hv
    · have := hW v (mem_nonterm.2 ⟨e1, e2⟩) e3 e4 e5
      fin_cases i
      · simp
      · simp
      · exact absurd hv this
  set B := (X2 s t c z x).filter fun v => v ∈ Y 2 with hB
  have hdisj : ∀ u ∈ X1 s t c z x, ∀ v ∈ X2 s t c z x, u ≠ v := by
    rintro u hu v hv rfl
    simp only [X1, X2, mem_filter] at hu hv
    exact hu.2.1 hv.2.1
  have hN1 : ∀ u ∈ X1 s t c z x, u ∈ Y 2 → Nset s t c z x u ⊆ B := by
    intro u hu huY v hv
    obtain ⟨hv2, hzv⟩ := mem_filter.1 hv
    obtain ⟨hvR, _, hv0⟩ := hX2 v hv2
    have hv1 := L1 u v huY hvR hzv (hdisj u hu v hv2)
    exact mem_filter.2 ⟨hv2, ((hcov v).resolve_left hv0).resolve_left hv1⟩
  have hN2 : ∀ u ∈ X1 s t c z x, u ∈ Y 0 → B ⊆ Nset s t c z x u := by
    intro u hu huY v hv
    obtain ⟨hv2, hvY⟩ := mem_filter.1 hv
    refine mem_filter.2 ⟨hv2, fun h => ?_⟩
    exact L2 u v (hX1 u hu).1 hvY h (hdisj u hu v hv2) huY
  by_cases hcase : ∃ u ∈ X1 s t c z x, Nset s t c z x u = B
  · -- guess `u`
    obtain ⟨u, hu, huB⟩ := hcase
    refine Or.inl ⟨u, hu, hfeas _ _ ?_ ?_⟩
    · intro v hv i hvi
      have := (hX1 v hv).2.2
      fin_cases i
      · simp
      · exact absurd hvi this
      · simp
    · intro v hv i hvi
      have h0 := (hX2 v hv).2.2
      rw [huB]
      by_cases hvB : v ∈ B
      · rw [if_pos hvB, hY.1.1.eq_of_mem hvi (mem_filter.1 hvB).2]; simp
      · rw [if_neg hvB]
        fin_cases i
        · exact absurd hvi h0
        · simp
        · exact absurd (mem_filter.2 ⟨hv, hvi⟩) hvB
  · -- guess `|B|`
    push Not at hcase
    refine Or.inr ⟨B.card, card_le_card (filter_subset _ _), hfeas _ _ ?_ ?_⟩
    · intro v hv i hvi
      have h1 := (hX1 v hv).2.2
      simp only [mem_filter, hv, true_and]
      fin_cases i
      · have hss : B ⊂ Nset s t c z x v := (hN2 v hv hvi).ssubset_of_ne (hcase v hv).symm
        rw [if_neg (not_lt.2 (card_lt_card hss).le)]; simp
      · exact absurd hvi h1
      · have hss : Nset s t c z x v ⊂ B := (hN1 v hv hvi).ssubset_of_ne (hcase v hv)
        rw [if_pos (card_lt_card hss)]; simp
    · intro v hv i hvi
      have h0 := (hX2 v hv).2.2
      fin_cases i
      · exact absurd hvi h0
      · simp
      · simp

/-! ### The program -/

/-- Tabulate a function whose values are computed by programs. -/
def tabS {Q β γ : Type} [DecidableEq β] (d : γ) (p : β → Prog Q γ) : List β → Prog Q (β → γ)
  | [] => pure fun _ => d
  | b :: l => do
    let h ← p b
    let g ← tabS d p l
    pure (Function.update g b h)

lemma tabS_spec {Q β γ : Type} [DecidableEq β] {O : Q → ℝ} {d : γ} {p : β → Prog Q γ} {m : ℕ}
    {good : β → γ → Prop} {σ₀ : List ℝ} (l : List β)
    (hp : ∀ b ∈ l, ∀ σ, σ₀ <+: σ → Spec O (p b) σ m fun a _ => good b a)
    (σ : List ℝ) (hσ : σ₀ <+: σ) :
    Spec O (tabS d p l) σ (l.length * m) fun g _ => ∀ b ∈ l, good b (g b) := by
  induction l generalizing σ with
  | nil => exact (spec_ret (by simp)).weaken (Nat.zero_le _) fun _ _ _ h => h
  | cons b l ih =>
    refine Spec.weaken (c₁ := m + (l.length * m + 0)) ?_ (by simp [Nat.succ_mul]; omega)
      fun _ _ _ h => h
    refine (hp b (by simp) σ hσ).bind fun h τ hτ hh => ?_
    refine (ih (fun b' hb' => hp b' (List.mem_cons_of_mem _ hb')) τ (hσ.trans hτ)).bind
      fun g τ' _ hg => spec_ret ?_
    intro b' hb'
    by_cases hbb : b' = b
    · subst hbb; rw [Function.update_self]; exact hh
    · rw [Function.update_of_ne hbb]
      exact hg b' ((List.mem_cons.1 hb').resolve_left hbb)

/-- The cut side determined by `X`, with `s, u` inside and `t, v` outside. -/
def cutSide (s t u v : Fin n) (X : Finset (Fin n)) : Finset (Fin n) := ({s, u} ∪ X) \ {t, v}

/-- Compute a minimum cut `S_{uv}` with one submodular function minimization. -/
def minCut (sfm : Prog (Finset (Fin n)) (Finset (Fin n))) (zr : ℕ) (s t : Fin n)
    (p : Fin n × Fin n) : Prog (Finset (Fin n)) (Finset (Fin n)) := do
  let X ← sim (fun X => do
    let a ← queryH (cutSide s t p.1 p.2 X)
    let b ← queryH (cutSide s t p.1 p.2 X)ᶜ
    addH a b) zr sfm []
  pure (cutSide s t p.1 p.2 X)

/-- The ordered pairs of distinct nonterminals. -/
def cutPairs (s t : Fin n) : List (Fin n × Fin n) :=
  (List.finRange n ×ˢ List.finRange n).filter fun p =>
    p.1 ≠ p.2 ∧ p.1 ∈ nonterm s t ∧ p.2 ∈ nonterm s t

/-- The profiles with a base case tried for the pair `(z, x)`. -/
def guesses (s t : Fin n) (c : Fin n × Fin n → Finset (Fin n)) (z x : Fin n) :
    List ((Fin 3 → Finset (Fin n)) × Fin 3) :=
  (((List.finRange n).filter (· ∈ X1 s t c z x)).map fun u =>
      (profA s t c z x (Nset s t c z x u), 0)) ++
    (List.range ((X2 s t c z x).card + 1)).map fun j =>
      (profB s t c z x ((X1 s t c z x).filter fun u => (Nset s t c z x u).card < j), 1)

/-- All guesses, over all pairs `(z, x)` of nonterminals. -/
def allGuesses (s t : Fin n) (c : Fin n × Fin n → Finset (Fin n)) :
    List ((Fin 3 → Finset (Fin n)) × Fin 3) :=
  ((List.finRange n ×ˢ List.finRange n).filter fun p =>
    p.1 ∈ nonterm s t ∧ p.2 ∈ nonterm s t).flatMap fun p => guesses s t c p.1 p.2

/-- **The algorithm `Separate`** of Figure 7.1. -/
def separate (sfm : Prog (Finset (Fin n)) (Finset (Fin n))) (s t : Fin n) :
    Prog (Finset (Fin n)) (Fin 3 → Finset (Fin n)) := do
  let zr ← zero ∅
  let c ← tabS ∅ (minCut sfm zr s t) (cutPairs s t)
  let r ← collect (fun g => do
    let q ← minH sfm zr g.1 g.2 (low g.1 g.2)
    pure [basePart g.1 g.2 q.1]) (allGuesses s t c)
  match r with
  | [] => pure fun _ => ∅
  | P :: r => do
    let h ← evalCost zr P
    best (evalCost zr) r P h

variable {sfm : Prog (Finset (Fin n)) (Finset (Fin n))} {T zr : ℕ} {σ : List ℝ}

lemma minCut_spec (hsfm : IsSFM sfm T) (hf : Submodular f) (hz : Holds σ zr 0) (hst : s ≠ t)
    {u v : Fin n} (huv : u ≠ v) (hu : u ∈ nonterm s t) (hv : v ∈ nonterm s t) :
    Spec f (minCut sfm zr s t (u, v)) σ (3 * T) fun S _ => IsMinCut f s t u v S := by
  rw [mem_nonterm] at hu hv
  set g : Finset (Fin n) → ℝ := fun X => f (cutSide s t u v X) + f (cutSide s t u v X)ᶜ with hg
  have hgs : Submodular g := by
    intro A B
    have e1 := hf (cutSide s t u v A) (cutSide s t u v B)
    have e2 := hf (cutSide s t u v A)ᶜ (cutSide s t u v B)ᶜ
    have i1 : cutSide s t u v A ∩ cutSide s t u v B = cutSide s t u v (A ∩ B) := by
      ext w; simp only [cutSide, mem_inter, mem_sdiff, mem_union]; tauto
    have i2 : cutSide s t u v A ∪ cutSide s t u v B = cutSide s t u v (A ∪ B) := by
      ext w; simp only [cutSide, mem_sdiff, mem_union]; tauto
    rw [← compl_union, ← compl_inter, i1, i2] at e2
    rw [i1, i2] at e1
    simp only [hg]; linarith
  obtain ⟨hmin, htime⟩ := hsfm g hgs
  refine Spec.weaken (c₁ := 3 * T + 0) (Spec.bind (P := fun X _ => X = sfm.result g) ?_
    fun X τ _ hX => spec_ret (P := fun S _ => IsMinCut f s t u v S) ?_) le_rfl fun _ _ _ h => h
  · refine (sim_spec (c := 3) (g := g) (σ₀ := σ) (by omega) (fun X σ' _ => ?_) sfm σ
      List.prefix_rfl [] [] (rep_nil hz)).weaken (Nat.mul_le_mul_left _ htime) fun _ _ _ h => h
    refine Spec.weaken (c₁ := 1 + (1 + 1)) ?_ le_rfl fun _ _ _ h => h
    refine (spec_queryH _).bind fun a τ _ ha => (spec_queryH _).bind fun b τ' hτ' hb => ?_
    exact spec_addH (ha.mono hτ') hb
  · subst hX
    refine ⟨?_, fun S' h1 h2 h3 h4 => ?_⟩
    · simp only [cutSide, mem_sdiff, mem_union, mem_insert, mem_singleton]
      have := hu.1; have := hu.2; have := hv.1.symm
      tauto
    · have e : cutSide s t u v S' = S' := by
        ext w
        simp only [cutSide, mem_sdiff, mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ⟨(rfl | rfl) | h, _⟩ <;> assumption
        · intro h
          exact ⟨Or.inr h, by rintro (rfl | rfl) <;> contradiction⟩
      have := hmin S'
      simp only [hg] at this
      rwa [e] at this

lemma nonterm_card (hst : s ≠ t) : (nonterm s t).card + 2 = n := by
  have : nonterm s t = univ \ {s, t} := by ext v; simp [nonterm]
  rw [this, card_sdiff_of_subset (subset_univ _), card_pair hst, card_univ, Fintype.card_fin]
  have h2 : ({s, t} : Finset (Fin n)).card ≤ n := by
    simpa using card_le_univ ({s, t} : Finset (Fin n))
  rw [card_pair hst] at h2
  omega

lemma guesses_length (hst : s ≠ t) (c : Fin n × Fin n → Finset (Fin n)) (z x : Fin n) :
    (guesses s t c z x).length ≤ n := by
  have h1 : ((List.finRange n).filter (· ∈ X1 s t c z x)).length = (X1 s t c z x).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1; ext v; simp
  have h2 : (X1 s t c z x).card + (X2 s t c z x).card ≤ (nonterm s t).card := by
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset ((filter_subset _ _).trans sdiff_subset)
        ((filter_subset _ _).trans sdiff_subset))
    · rw [Finset.disjoint_left]
      intro v h h'
      exact (mem_filter.1 h).2.1 (mem_filter.1 h').2.1
  have h3 := nonterm_card hst
  simp only [guesses, List.length_append, List.length_map, List.length_range, h1]
  omega

lemma allGuesses_length (hst : s ≠ t) (c : Fin n × Fin n → Finset (Fin n)) :
    (allGuesses s t c).length ≤ n ^ 3 := by
  rw [allGuesses, List.length_flatMap]
  refine (List.sum_le_card_nsmul _ n ?_).trans ?_
  · intro m hm
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 hm
    exact guesses_length hst c p.1 p.2
  · rw [List.length_map, smul_eq_mul]
    calc _ ≤ (n * n) * n := by
          refine Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans ?_)
          simp [List.length_product]
      _ = n ^ 3 := by ring

lemma mem_allGuesses {g : (Fin 3 → Finset (Fin n)) × Fin 3} : g ∈ allGuesses s t c ↔
    ∃ z ∈ nonterm s t, ∃ x ∈ nonterm s t,
      (∃ u ∈ X1 s t c z x, (profA s t c z x (Nset s t c z x u), 0) = g) ∨
      (∃ j ≤ (X2 s t c z x).card,
        (profB s t c z x ((X1 s t c z x).filter fun u => (Nset s t c z x u).card < j), 1) = g) := by
  simp only [allGuesses, guesses, List.mem_flatMap, List.mem_filter, List.mem_append,
    List.mem_map, List.mem_range, Nat.lt_succ_iff, Prod.exists, decide_eq_true_eq,
    List.mem_finRange, true_and, and_assoc]
  constructor
  · rintro ⟨z, x, _, hz, hx, h⟩; exact ⟨z, hz, x, hx, h⟩
  · rintro ⟨z, hz, x, hx, h⟩; exact ⟨z, x, by simp [List.mem_product], hz, hx, h⟩

/-- Every guess is a profile with a base case, and only admits separating partitions. -/
lemma guess_good (hst : s ≠ t) {g : (Fin 3 → Finset (Fin n)) × Fin 3}
    (hg : g ∈ allGuesses s t c) : IsProfile g.1 ∧ BaseAt g.1 g.2 ∧
      ∀ P, IsKPart P → Feasible g.1 P → IsSep s t P := by
  obtain ⟨z, _, x, hx, ⟨u, _, rfl⟩ | ⟨j, _, rfl⟩⟩ := mem_allGuesses.1 hg
  · exact ⟨profA_isProfile hst hx _, profA_base _, fun P hP hF => isSep_of_feasible hst hP hF⟩
  · exact ⟨profB_isProfile hst hx _, profB_base _, fun P hP hF => isSep_of_feasible hst hP hF⟩

/-- There is an optimum minimizing the size of the third part. -/
lemma exists_optimum (f : Finset (Fin n) → ℝ) (hst : s ≠ t) (hn : 3 ≤ n) :
    ∃ Y, IsMinSep f s t Y ∧ ∀ P, IsMinSep f s t P → (Y 2).card ≤ (P 2).card := by
  classical
  have h0 : ∃ P, IsSep s t P := by
    have hc := nonterm_card hst
    obtain ⟨w, hw⟩ : (nonterm s t).Nonempty := card_pos.1 (by omega)
    refine ⟨![{s}, {t}, nonterm s t], isSep_iff.2 ⟨⟨by simp, by simp, ⟨w, hw⟩⟩, fun v => ?_,
      fun v => ?_⟩⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mem_singleton,
        mem_nonterm]
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl; exact hst
      · rintro rfl h; exact h.1 rfl
      · rintro rfl h; exact h.2 rfl
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mem_singleton,
        mem_nonterm]
      tauto
  obtain ⟨P₀, hP₀⟩ := h0
  obtain ⟨Y₀, hY₀, hm₀⟩ := (univ.filter fun P : Fin 3 → Finset (Fin n) => IsSep s t P)
    |>.exists_min_image (cost f) ⟨P₀, by simpa using hP₀⟩
  have hY₀' : IsMinSep f s t Y₀ :=
    ⟨by simpa using hY₀, fun P hP => hm₀ P (by simpa using hP)⟩
  obtain ⟨Y, hY, hm⟩ := (univ.filter fun P : Fin 3 → Finset (Fin n) => IsMinSep f s t P)
    |>.exists_min_image (fun P => (P 2).card) ⟨Y₀, by simpa using hY₀'⟩
  exact ⟨Y, by simpa using hY, fun P hP => hm P (by simpa using hP)⟩

/-- **Theorem 7.1.** For `n ≥ 3` vertices and distinct terminals `s, t`, the deterministic
program `separate sfm s t` returns a minimum `{s, t}`-separating 3-partition of any submodular
function. If submodular functions on `n` vertices are minimized within `T` operations, it uses
at most `21 n³ (T + 1)` oracle queries, additions, subtractions and comparisons. -/
theorem terminals (hsfm : IsSFM sfm T) (hf : Submodular f) (hst : s ≠ t) (hn : 3 ≤ n) :
    IsMinSep f s t ((separate sfm s t).result f) ∧
      (separate sfm s t).time f ≤ 21 * n ^ 3 * (T + 1) := by
  obtain ⟨Y, hY, hYmin⟩ := exists_optimum f hst hn
  have key : Spec f (separate sfm s t) []
      (2 + (n * n * (3 * T) + (n ^ 3 * (Mcost 3 T + 0) + (6 + n ^ 3 * (6 + 1)))))
      fun P _ => IsMinSep f s t P := by
    unfold separate
    refine (zero_spec ∅).bind fun zr σ _ hz => ?_
    refine Spec.bind (P := fun c _ => ∀ p ∈ cutPairs s t, IsMinCut f s t p.1 p.2 (c p)) ?_
      fun c τ hτ hc => ?_
    · refine (tabS_spec (m := 3 * T) (good := fun p S => IsMinCut f s t p.1 p.2 S) (σ₀ := σ)
        (cutPairs s t) ?_ σ List.prefix_rfl).weaken (Nat.mul_le_mul_right _ ?_) fun _ _ _ h => h
      · rintro ⟨u, v⟩ hp σ' hσ'
        have hp : u ≠ v ∧ u ∈ nonterm s t ∧ v ∈ nonterm s t := by
          simpa [cutPairs, List.mem_product] using hp
        exact minCut_spec hsfm hf (hz.mono hσ') hst hp.1 hp.2.1 hp.2.2
      · refine (List.length_filter_le _ _).trans ?_
        simp [List.length_product]
    have hc' : ∀ u v, u ∈ nonterm s t → v ∈ nonterm s t → u ≠ v →
        IsMinCut f s t u v (c (u, v)) := fun u v hu hv huv =>
      hc (u, v) (by simp [cutPairs, List.mem_product, huv, hu, hv])
    refine Spec.bind (P := fun r _ => r.length ≤ n ^ 3 ∧ (∀ P ∈ r, IsSep s t P) ∧
      ∀ g ∈ allGuesses s t c, Feasible g.1 Y → ∃ P ∈ r, cost f P ≤ cost f Y) ?_
      fun r τ' hτ' hr => ?_
    · refine (collect_spec (c := Mcost 3 T + 0) (m := 1) (good := IsSep s t)
        (found := fun g r => Feasible g.1 Y → ∃ P ∈ r, cost f P ≤ cost f Y) ?_ (σ₀ := τ)
        (allGuesses s t c) ?_ τ List.prefix_rfl).weaken
        (Nat.mul_le_mul_right _ (allGuesses_length hst c))
        fun r _ _ h => ⟨h.1.trans (by simpa using allGuesses_length hst c), h.2⟩
      · intro g r r' h hs hF
        obtain ⟨P, hP, hle⟩ := h hF
        exact ⟨P, hs hP, hle⟩
      · intro g hg σ' hσ'
        obtain ⟨hU, hB, hsep⟩ := guess_good hst hg
        refine (minH_spec hsfm hf (hz.mono (hτ.trans hσ')) g.1 g.2
          (hU.low_subset g.2)).bind fun q _ _ hq => spec_ret ⟨by simp, ?_, fun hF => ?_⟩
        · have hq1 := mem_Icc.1 hq.1
          intro P hP
          rw [List.mem_singleton] at hP
          subst hP
          exact hsep _ (hU.basePart_isKPart hB hq1.1 hq1.2) (basePart_feasible hq1.2)
        · refine ⟨_, List.mem_singleton_self _, ?_⟩
          rw [hU.cost_basePart hB, hq.2.1, ← hfun_eq_cost hU hB hY.1.1 hF]
          exact minOn_le _ (mem_Icc.2 ⟨hF.low_subset hY.1.1 g.2, hF g.2⟩)
    · obtain ⟨hlen, hgood, hfound⟩ := hr
      obtain ⟨P₀, hP₀, hc₀⟩ : ∃ P ∈ r, cost f P ≤ cost f Y := by
        obtain ⟨z, hz, x, hx, ⟨u, hu, h⟩ | ⟨j, hj, h⟩⟩ := exists_guess hf hst hc' hY hYmin
        · exact hfound _ (mem_allGuesses.2 ⟨z, hz, x, hx, Or.inl ⟨u, hu, rfl⟩⟩) h
        · exact hfound _ (mem_allGuesses.2 ⟨z, hz, x, hx, Or.inr ⟨j, hj, rfl⟩⟩) h
      cases r with
      | nil => simp at hP₀
      | cons P r =>
        simp only
        have hz' := hz.mono (hτ.trans hτ')
        refine (evalCost_spec hz' P).bind fun h τ₁ hτ₁ hh => ?_
        refine (best_spec (c := 2 * 3) (x := cost f) (σ₀ := τ₁)
          (fun P σ' hσ' => evalCost_spec (hz'.mono (hτ₁.trans hσ')) P) r P h τ₁ List.prefix_rfl
          hh).weaken (Nat.mul_le_mul_right _ ?_) fun R _ _ hR => ⟨?_, fun P' hP' => ?_⟩
        · rw [List.length_cons] at hlen; omega
        · rcases hR.1 with h | h
          · exact h ▸ hgood P List.mem_cons_self
          · exact hgood R (List.mem_cons_of_mem _ h)
        · refine le_trans ?_ (hc₀.trans (hY.2 P' hP'))
          rcases List.mem_cons.1 hP₀ with h | h
          · exact h ▸ hR.2.1
          · exact hR.2.2 _ h
  refine ⟨key.2.2, key.2.1.trans ?_⟩
  have h1 : 27 ≤ n ^ 3 := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
  have h2 : n * n ≤ n ^ 3 := by
    calc n * n = n ^ 2 := by ring
      _ ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : n * n * (3 * T) ≤ n ^ 3 * (3 * T) := Nat.mul_le_mul_right _ h2
  have h4 : n ^ 3 * (Mcost 3 T + 0) = 6 * (n ^ 3 * T) + 6 * n ^ 3 := by unfold Mcost; ring
  have h5 : 21 * n ^ 3 * (T + 1) = 21 * (n ^ 3 * T) + 21 * n ^ 3 := by ring
  have h6 : n ^ 3 * (3 * T) = 3 * (n ^ 3 * T) := by ring
  rw [h4, h5]
  rw [h6] at h3
  omega

end SubK
