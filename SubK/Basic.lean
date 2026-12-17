import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Submodular functions, `k`-partitions and splitting costs

Section 2 of the paper: submodularity, labeled `k`-partitions, their costs, and
Lemma 2.1 (`split_nonneg`, `split_mono`).
-/

namespace SubK

open Finset

variable {V : Type*} [DecidableEq V]

/-- Submodularity of a set function. -/
def Submodular (f : Finset V → ℝ) : Prop :=
  ∀ S T, f (S ∩ T) + f (S ∪ T) ≤ f S + f T

/-- A labeled `k`-partition: `k` nonempty, pairwise disjoint sets covering `V`. -/
structure IsKPart {k : ℕ} (P : Fin k → Finset V) : Prop where
  nonempty : ∀ i, (P i).Nonempty
  disjoint : ∀ i j, i ≠ j → Disjoint (P i) (P j)
  cover : ∀ v, ∃ i, v ∈ P i

/-- The cost of a labeled `k`-partition. -/
def cost {k : ℕ} (f : Finset V → ℝ) (P : Fin k → Finset V) : ℝ := ∑ i, f (P i)

/-- `Y` is a minimum `k`-partition. -/
def IsMinKPart {k : ℕ} (f : Finset V → ℝ) (Y : Fin k → Finset V) : Prop :=
  IsKPart Y ∧ ∀ P : Fin k → Finset V, IsKPart P → cost f Y ≤ cost f P

/-- `Y` is the unique minimum `k`-partition: any `k`-partition which is no more expensive has
the same set of parts. -/
def IsUniqueMin {k : ℕ} (f : Finset V → ℝ) (Y : Fin k → Finset V) : Prop :=
  IsKPart Y ∧ ∀ P : Fin k → Finset V, IsKPart P → cost f P ≤ cost f Y →
    univ.image P = univ.image Y

lemma IsKPart.eq_of_mem {k : ℕ} {P : Fin k → Finset V} (hP : IsKPart P) {v : V} {i j : Fin k}
    (hi : v ∈ P i) (hj : v ∈ P j) : i = j := by
  by_contra h
  exact Finset.disjoint_left.1 (hP.disjoint i j h) hi hj

lemma IsKPart.injective {k : ℕ} {P : Fin k → Finset V} (hP : IsKPart P) :
    Function.Injective P := by
  intro i j h
  obtain ⟨v, hv⟩ := hP.nonempty i
  exact hP.eq_of_mem hv (h ▸ hv)

/-- The cost only depends on the set of parts. -/
lemma IsKPart.cost_eq_sum_image {k : ℕ} {P : Fin k → Finset V} (hP : IsKPart P)
    (f : Finset V → ℝ) : cost f P = ∑ A ∈ univ.image P, f A := by
  rw [cost, Finset.sum_image (fun i _ j _ h => hP.injective h)]

lemma IsUniqueMin.isMin {k : ℕ} {f : Finset V → ℝ} {Y : Fin k → Finset V}
    (h : IsUniqueMin f Y) : IsMinKPart f Y := by
  refine ⟨h.1, fun P hP => ?_⟩
  by_contra hlt
  have := h.2 P hP (le_of_lt (not_le.1 hlt))
  rw [h.1.cost_eq_sum_image, hP.cost_eq_sum_image, this] at hlt
  exact hlt le_rfl

/-- Any partition into `k` nonempty parts can be labeled. -/
lemma exists_labeling {k : ℕ} (𝒬 : Finset (Finset V)) (hcard : 𝒬.card = k)
    (hne : ∀ A ∈ 𝒬, A.Nonempty) (hd : ∀ A ∈ 𝒬, ∀ B ∈ 𝒬, A ≠ B → Disjoint A B)
    (hcov : ∀ v, ∃ A ∈ 𝒬, v ∈ A) :
    ∃ P : Fin k → Finset V, IsKPart P ∧ univ.image P = 𝒬 := by
  subst hcard
  refine ⟨fun i => (𝒬.equivFin.symm i : Finset V), ⟨fun i => ?_, fun i j hij => ?_, fun v => ?_⟩, ?_⟩
  · exact hne _ (𝒬.equivFin.symm i).2
  · refine hd _ (𝒬.equivFin.symm i).2 _ (𝒬.equivFin.symm j).2 fun h => hij ?_
    exact 𝒬.equivFin.symm.injective (Subtype.ext h)
  · obtain ⟨A, hA, hv⟩ := hcov v
    exact ⟨𝒬.equivFin ⟨A, hA⟩, by simpa using hv⟩
  · ext A
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (𝒬.equivFin.symm i).2
    · intro hA; exact ⟨𝒬.equivFin ⟨A, hA⟩, by simp⟩

/-! ### Lemma 2.1 -/

lemma Submodular.union_le {f : Finset V → ℝ} (hf : Submodular f) (h0 : f ∅ = 0)
    {A B : Finset V} (h : Disjoint A B) : f (A ∪ B) ≤ f A + f B := by
  have := hf A B
  rw [Finset.disjoint_iff_inter_eq_empty.1 h, h0] at this
  linarith

/-- Lemma 2.1(1): combining disjoint sets does not increase the cost. -/
lemma split_nonneg {ι : Type*} [DecidableEq ι] {f : Finset V → ℝ} (hf : Submodular f)
    (h0 : f ∅ = 0) (s : Finset ι) (A : ι → Finset V)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j)) :
    f (s.biUnion A) ≤ ∑ i ∈ s, f (A i) := by
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h1 : Disjoint (A a) (s.biUnion A) := by
      rw [disjoint_biUnion_right]
      intro i hi
      exact hd a (mem_insert_self _ _) i (mem_insert_of_mem hi) (by rintro rfl; exact ha hi)
    have h2 := ih fun i hi j hj => hd i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    linarith [hf.union_le h0 h1]

/-- Lemma 2.1(2): the splitting cost is monotone in the parts. -/
lemma split_mono {ι : Type*} [DecidableEq ι] {f : Finset V → ℝ} (hf : Submodular f)
    (s : Finset ι) (A B : ι → Finset V) (hAB : ∀ i ∈ s, A i ⊆ B i)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j)) :
    ∑ i ∈ s, f (A i) - f (s.biUnion A) ≤ ∑ i ∈ s, f (B i) - f (s.biUnion B) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h2 := ih (fun i hi => hAB i (mem_insert_of_mem hi))
      fun i hi j hj => hd i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have hBd : Disjoint (B a) (s.biUnion B) := by
      rw [disjoint_biUnion_right]
      intro i hi
      exact hd a (mem_insert_self _ _) i (mem_insert_of_mem hi) (by rintro rfl; exact ha hi)
    have hsub : s.biUnion A ⊆ s.biUnion B :=
      biUnion_mono fun i hi => hAB i (mem_insert_of_mem hi)
    have haa := hAB a (mem_insert_self _ _)
    rw [biUnion_insert, sum_insert ha, biUnion_insert, sum_insert ha]
    -- replace `A a` by `B a`, then `⋃ A` by `⋃ B`
    have e1 := hf (A a ∪ s.biUnion A) (B a)
    have e2 := hf (B a ∪ s.biUnion A) (s.biUnion B)
    have i1 : (A a ∪ s.biUnion A) ∩ B a = A a := by
      ext v
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hb⟩
        · exact h
        · exact absurd (hsub h) (Finset.disjoint_left.1 hBd hb)
      · exact fun h => ⟨Or.inl h, haa h⟩
    have i2 : (A a ∪ s.biUnion A) ∪ B a = B a ∪ s.biUnion A := by
      ext v; simp only [mem_union]
      constructor
      · rintro ((h | h) | h)
        exacts [Or.inl (haa h), Or.inr h, Or.inl h]
      · rintro (h | h)
        exacts [Or.inr h, Or.inl (Or.inr h)]
    have i3 : (B a ∪ s.biUnion A) ∩ s.biUnion B = s.biUnion A := by
      ext v
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hb⟩
        · exact absurd hb (Finset.disjoint_left.1 hBd h)
        · exact h
      · exact fun h => ⟨Or.inr h, hsub h⟩
    have i4 : (B a ∪ s.biUnion A) ∪ s.biUnion B = B a ∪ s.biUnion B := by
      rw [union_assoc, union_eq_right.2 hsub]
    rw [i1, i2] at e1
    rw [i3, i4] at e2
    linarith

/-- Two-set version of Lemma 2.1(2). -/
lemma split_mono_two {f : Finset V → ℝ} (hf : Submodular f) {A₁ A₂ B₁ B₂ : Finset V}
    (h1 : A₁ ⊆ B₁) (h2 : A₂ ⊆ B₂) (hd : Disjoint B₁ B₂) :
    f A₁ + f A₂ - f (A₁ ∪ A₂) ≤ f B₁ + f B₂ - f (B₁ ∪ B₂) := by
  have := split_mono hf (univ : Finset (Fin 2)) ![A₁, A₂] ![B₁, B₂]
    (by intro i _; fin_cases i <;> simpa)
    (by
      intro i _ j _ hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      exacts [hd, hd.symm])
  have e : (univ : Finset (Fin 2)) = {0, 1} := by decide
  simpa [e, biUnion_insert] using this

lemma Submodular.sdiff {f : Finset V → ℝ} (hf : Submodular f) (A : Finset V) :
    Submodular fun Q => f (A \ Q) := by
  intro S T
  have h := hf (A \ S) (A \ T)
  rw [show A \ S ∩ (A \ T) = A \ (S ∪ T) by ext; simp; tauto,
    show A \ S ∪ A \ T = A \ (S ∩ T) by ext; simp; tauto] at h
  simp only
  linarith

lemma Submodular.add {f g : Finset V → ℝ} (hf : Submodular f) (hg : Submodular g) :
    Submodular fun Q => f Q + g Q := by
  intro S T; have := hf S T; have := hg S T; simp only; linarith

lemma Submodular.sum {ι : Type*} {s : Finset ι} {g : ι → Finset V → ℝ}
    (hg : ∀ i ∈ s, Submodular (g i)) : Submodular fun Q => ∑ i ∈ s, g i Q := by
  intro S T
  simp only [← sum_add_distrib]
  exact sum_le_sum fun i hi => hg i hi S T

lemma Submodular.add_const {f : Finset V → ℝ} (hf : Submodular f) (c : ℝ) :
    Submodular fun Q => f Q + c := by
  intro S T; have := hf S T; simp only; linarith

/-! ### Minima over finite sets -/

/-- The minimum of `g` over `s` (and `0` if `s` is empty). -/
noncomputable def minOn {α : Type*} (s : Finset α) (g : α → ℝ) : ℝ :=
  if h : s.Nonempty then s.inf' h g else 0

lemma minOn_le {α : Type*} {s : Finset α} (g : α → ℝ) {a : α} (ha : a ∈ s) :
    minOn s g ≤ g a := by
  rw [minOn, dif_pos ⟨a, ha⟩]; exact inf'_le _ ha

lemma exists_minOn {α : Type*} {s : Finset α} (g : α → ℝ) (h : s.Nonempty) :
    ∃ a ∈ s, g a = minOn s g := by
  rw [minOn, dif_pos h]
  obtain ⟨a, ha, h'⟩ := exists_mem_eq_inf' h g
  exact ⟨a, ha, h'.symm⟩

lemma le_minOn {α : Type*} {s : Finset α} (g : α → ℝ) (h : s.Nonempty) {c : ℝ}
    (hc : ∀ a ∈ s, c ≤ g a) : c ≤ minOn s g := by
  obtain ⟨a, ha, h'⟩ := exists_minOn g h
  exact h' ▸ hc a ha

lemma minOn_eq {α : Type*} {s : Finset α} (g : α → ℝ) {a : α} (ha : a ∈ s)
    (h : ∀ b ∈ s, g a ≤ g b) : minOn s g = g a :=
  le_antisymm (minOn_le g ha) (le_minOn g ⟨a, ha⟩ h)

end SubK
