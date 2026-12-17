import SubK.Basic
import Mathlib.Combinatorics.Colex

/-!
# Breaking ties

The perturbation of Section 2 (following Liu et al.): `ψ(S) = -∑ 2^{r(e)}` over the pairs `e`
inside `S`, for an injective numbering `r` of the pairs. It is submodular, and the cost `ψ(𝒫)`
determines which vertices lie in the same part, so `f + ε ψ` has a unique minimum `k`-partition
for all small `ε > 0`, which is also a minimum `k`-partition for `f`.
-/

namespace SubK

open Finset Filter Topology

variable {n k : ℕ}

/-- The codes `r({u, v}) = u n + v` of the pairs `u < v` inside `S`. -/
def codes (S : Finset (Fin n)) : Finset ℕ :=
  ((S ×ˢ S).filter fun p => p.1 < p.2).image fun p => p.1.val * n + p.2.val

/-- The tie-breaking function `ψ`. -/
def psi (S : Finset (Fin n)) : ℤ := -∑ m ∈ codes S, 2 ^ m

lemma code_inj {a b c d : Fin n} (h : a.val * n + b.val = c.val * n + d.val) :
    a = c ∧ b = d := by
  have hb := b.2
  have hd := d.2
  have h1 : (a.val * n + b.val) % n = (c.val * n + d.val) % n := by rw [h]
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hd] at h1
  have h2 : a.val * n = c.val * n := by omega
  exact ⟨Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) h2), Fin.ext h1⟩

lemma code_mem {S : Finset (Fin n)} {u v : Fin n} (huv : u < v) :
    u.val * n + v.val ∈ codes S ↔ u ∈ S ∧ v ∈ S := by
  simp only [codes, mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, _⟩, h⟩
    obtain ⟨rfl, rfl⟩ := code_inj h
    exact ⟨ha, hb⟩
  · rintro ⟨hu, hv⟩; exact ⟨u, v, ⟨⟨hu, hv⟩, huv⟩, rfl⟩

lemma mem_codes {S : Finset (Fin n)} {m : ℕ} :
    m ∈ codes S ↔ ∃ u v : Fin n, u < v ∧ u.val * n + v.val = m ∧ u ∈ S ∧ v ∈ S := by
  simp only [codes, mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, h⟩, e⟩; exact ⟨a, b, h, e, ha, hb⟩
  · rintro ⟨a, b, h, e, ha, hb⟩; exact ⟨a, b, ⟨⟨ha, hb⟩, h⟩, e⟩

lemma codes_inter (S T : Finset (Fin n)) : codes (S ∩ T) = codes S ∩ codes T := by
  ext m
  rw [mem_inter, mem_codes]
  constructor
  · rintro ⟨u, v, h, rfl, hu, hv⟩
    rw [mem_inter] at hu hv
    exact ⟨(code_mem h).2 ⟨hu.1, hv.1⟩, (code_mem h).2 ⟨hu.2, hv.2⟩⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨u, v, h, rfl, hu, hv⟩ := mem_codes.1 h1
    have := (code_mem h).1 h2
    exact ⟨u, v, h, rfl, mem_inter.2 ⟨hu, this.1⟩, mem_inter.2 ⟨hv, this.2⟩⟩

lemma codes_mono {S T : Finset (Fin n)} (h : S ⊆ T) : codes S ⊆ codes T := by
  intro m hm
  obtain ⟨u, v, h', e, hu, hv⟩ := mem_codes.1 hm
  exact mem_codes.2 ⟨u, v, h', e, h hu, h hv⟩

lemma psi_empty : psi (∅ : Finset (Fin n)) = 0 := by simp [psi, codes]

lemma psi_submodular : Submodular fun S : Finset (Fin n) => (psi S : ℝ) := by
  intro S T
  have h1 : ∑ m ∈ codes S ∪ codes T, (2 : ℤ) ^ m ≤ ∑ m ∈ codes (S ∪ T), 2 ^ m :=
    sum_le_sum_of_subset_of_nonneg
      (union_subset (codes_mono subset_union_left) (codes_mono subset_union_right))
      fun _ _ _ => by positivity
  have h2 := sum_union_inter (s₁ := codes S) (s₂ := codes T) (f := fun m => (2 : ℤ) ^ m)
  have h3 : psi (S ∩ T) + psi (S ∪ T) ≤ psi S + psi T := by
    unfold psi; rw [codes_inter]; linarith
  simp only
  exact_mod_cast h3

/-- The cost `ψ(𝒫)` determines the partition. -/
lemma psi_cost_inj {P P' : Fin k → Finset (Fin n)} (hP : IsKPart P) (hP' : IsKPart P')
    (h : ∑ i, psi (P i) = ∑ i, psi (P' i)) : univ.image P = univ.image P' := by
  have key : ∀ {P : Fin k → Finset (Fin n)}, IsKPart P →
      ∑ i, psi (P i) = -((∑ m ∈ univ.biUnion fun i => codes (P i), 2 ^ m : ℕ) : ℤ) := by
    intro P hP
    rw [sum_biUnion]
    · simp [psi, sum_neg_distrib]
    · intro i _ j _ hij
      rw [Function.onFun, disjoint_iff_inter_eq_empty, ← codes_inter,
        disjoint_iff_inter_eq_empty.1 (hP.disjoint i j hij)]
      simp [codes]
  rw [key hP, key hP', neg_inj, Nat.cast_inj] at h
  have hc := geomSum_injective (n := 2) le_rfl h
  -- the two partitions induce the same relation "lies in the same part"
  have hlt : ∀ u v : Fin n, u < v → ((∃ i, u ∈ P i ∧ v ∈ P i) ↔ ∃ i, u ∈ P' i ∧ v ∈ P' i) := by
    intro u v huv
    have h1 : ∀ P : Fin k → Finset (Fin n), (∃ i, u ∈ P i ∧ v ∈ P i) ↔
        u.val * n + v.val ∈ univ.biUnion fun i => codes (P i) := by
      intro P; simp [code_mem huv]
    rw [h1, h1, hc]
  have hrel : ∀ u v : Fin n, (∃ i, u ∈ P i ∧ v ∈ P i) ↔ ∃ i, u ∈ P' i ∧ v ∈ P' i := by
    intro u v
    rcases lt_trichotomy u v with huv | rfl | huv
    · exact hlt u v huv
    · simp only [and_self]
      exact ⟨fun _ => hP'.cover u, fun _ => hP.cover u⟩
    · have := hlt v u huv
      simpa only [and_comm] using this
  have hsub : ∀ {P P' : Fin k → Finset (Fin n)}, IsKPart P → IsKPart P' →
      (∀ u v : Fin n, (∃ i, u ∈ P i ∧ v ∈ P i) ↔ ∃ i, u ∈ P' i ∧ v ∈ P' i) →
      univ.image P ⊆ univ.image P' := by
    intro P P' hP hP' hrel A hA
    obtain ⟨i, _, rfl⟩ := mem_image.1 hA
    obtain ⟨u, hu⟩ := hP.nonempty i
    obtain ⟨j, hj⟩ := hP'.cover u
    refine mem_image.2 ⟨j, mem_univ _, ?_⟩
    ext v
    constructor
    · intro hv
      obtain ⟨l, h1, h2⟩ := (hrel u v).2 ⟨j, hj, hv⟩
      exact hP.eq_of_mem h1 hu ▸ h2
    · intro hv
      obtain ⟨l, h1, h2⟩ := (hrel u v).1 ⟨i, hu, hv⟩
      exact hP'.eq_of_mem h1 hj ▸ h2
  exact Subset.antisymm (hsub hP hP' hrel) (hsub hP' hP fun u v => (hrel u v).symm)

/-- The perturbed function. -/
noncomputable def pert (f : Finset (Fin n) → ℝ) (ε : ℝ) (S : Finset (Fin n)) : ℝ :=
  f S + ε * (psi S : ℝ)

lemma pert_submodular {f : Finset (Fin n) → ℝ} (hf : Submodular f) {ε : ℝ} (hε : 0 < ε) :
    Submodular (pert f ε) := by
  intro S T
  have h1 := hf S T
  have h2 := mul_le_mul_of_nonneg_left (psi_submodular S T) hε.le
  simp only [pert]
  simp only [mul_add] at h2
  linarith

lemma cost_pert (f : Finset (Fin n) → ℝ) (ε : ℝ) (P : Fin k → Finset (Fin n)) :
    cost (pert f ε) P = cost f P + ε * ((∑ i, psi (P i) : ℤ) : ℝ) := by
  simp only [cost, pert, sum_add_distrib, mul_sum, Int.cast_sum]

/-- A strict inequality between costs survives small perturbations. -/
lemma eventually_pert_lt {a b : ℝ} (h : a < b) (β γ : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), a + ε * β < b + ε * γ := by
  have h1 : ∀ c β : ℝ, Tendsto (fun ε : ℝ => c + ε * β) (𝓝[>] 0) (𝓝 c) := fun c β => by
    have : Tendsto (fun ε : ℝ => c + ε * β) (𝓝 0) (𝓝 (c + 0 * β)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  exact (h1 a β).eventually_lt (h1 b γ) h

/-- For small `ε > 0`, two `k`-partitions with the same perturbed cost are equal, and any
minimum `k`-partition of the perturbed function is a minimum `k`-partition of `f`. -/
lemma eventually_unique (f : Finset (Fin n) → ℝ) (k : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P P' : Fin k → Finset (Fin n), IsKPart P → IsKPart P' →
      (cost (pert f ε) P = cost (pert f ε) P' → univ.image P = univ.image P') ∧
      (cost (pert f ε) P ≤ cost (pert f ε) P' → cost f P ≤ cost f P') := by
  rw [eventually_all]
  intro P
  rw [eventually_all]
  intro P'
  by_cases hP : IsKPart P
  swap
  · exact Eventually.of_forall fun _ h => absurd h hP
  by_cases hP' : IsKPart P'
  swap
  · exact Eventually.of_forall fun _ _ h => absurd h hP'
  rcases lt_trichotomy (cost f P) (cost f P') with hlt | heq | hgt
  · filter_upwards [eventually_pert_lt hlt ((∑ i, psi (P i) : ℤ) : ℝ)
      ((∑ i, psi (P' i) : ℤ) : ℝ)] with ε hε _ _
    rw [cost_pert, cost_pert]
    exact ⟨fun h => absurd h hε.ne, fun _ => hlt.le⟩
  · filter_upwards [self_mem_nhdsWithin] with ε hε _ _
    have hε : 0 < ε := hε
    rw [cost_pert, cost_pert]
    refine ⟨fun h => psi_cost_inj hP hP' ?_, fun _ => heq.le⟩
    rw [heq, add_right_inj] at h
    exact_mod_cast mul_left_cancel₀ hε.ne' h
  · filter_upwards [eventually_pert_lt hgt ((∑ i, psi (P' i) : ℤ) : ℝ)
      ((∑ i, psi (P i) : ℤ) : ℝ)] with ε hε _ _
    rw [cost_pert, cost_pert]
    exact ⟨fun h => absurd h hε.ne', fun h => absurd h (not_le.2 hε)⟩

/-- Normalizing the value at `∅` shifts the cost of every `k`-partition by the same amount. -/
lemma cost_sub_const (f : Finset (Fin n) → ℝ) (c : ℝ) (P : Fin k → Finset (Fin n)) :
    cost (fun S => f S - c) P = cost f P - k * c := by
  simp [cost, sum_sub_distrib]

end SubK
