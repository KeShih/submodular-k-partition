import SubK.Algorithm

/-!
# Theorem 1.1

A minimum submodular `k`-partition is found with `n^{O(k²)}` oracle queries, additions,
subtractions and comparisons. The only input from the literature is a polynomial-time fully
combinatorial algorithm for submodular function minimization (Iwata and Orlin), which enters as
the explicit hypothesis `hsfm`.
-/

namespace SubK

open Finset Prog

lemma searchCost_le {n k t T : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (hT : T ≤ n ^ t) :
    2 * (2 + 2 * searchCost n k T) ≤ n ^ ((t + 32) * k ^ 2) := by
  have hn1 : 1 ≤ n := by omega
  have hp : ∀ a, 1 ≤ n ^ a := fun a => Nat.one_le_pow _ _ hn1
  have h2 : 4 ≤ n ^ 2 := by nlinarith
  have h3 : n ^ 3 = n ^ 2 * n := by ring
  have h4 : n ^ 4 = n ^ 2 * n ^ 2 := by ring
  have hM : Mcost k T ≤ n ^ (t + 3) := by
    have e1 : Mcost k T ≤ 2 * n * (n ^ t + 1) := by
      unfold Mcost
      calc 2 * k * T + 2 * k = 2 * k * (T + 1) := by ring
        _ ≤ 2 * n * (n ^ t + 1) := by gcongr
    have e2 : n ^ (t + 3) = n ^ t * n * n ^ 2 := by ring
    have e3 : n ^ t * n * 4 ≤ n ^ t * n * n ^ 2 := Nat.mul_le_mul_left _ h2
    have e4 : n * 1 ≤ n * n ^ t := Nat.mul_le_mul_left _ (hp t)
    nlinarith
  have hdeg : deg n k + 1 ≤ n ^ 4 := by
    have e1 : deg n k ≤ n * n + n * n := by unfold deg; gcongr
    nlinarith
  have hnode : nodeCost n k T ≤ n ^ (t + 7) := by
    set M := n ^ (t + 3) with hMdef
    have hM3 : n ^ 3 ≤ M := Nat.pow_le_pow_right hn1 (by omega)
    have e1 : nodeCost n k T ≤ M + (n * M + n * n * (M + 1) + n * n * n) := by
      unfold nodeCost; gcongr
    have e2 : n ^ (t + 7) = M * n ^ 4 := by rw [hMdef]; ring
    have e3 : 2 + n + 2 * (n * n) ≤ n ^ 4 := by nlinarith
    have e4 : M * (2 + n + 2 * (n * n)) ≤ M * n ^ 4 := Nat.mul_le_mul_left _ e3
    have e5 : n * n * n ≤ M := by calc n * n * n = n ^ 3 := by ring
      _ ≤ M := hM3
    have e6 : n * n ≤ n * n * M := Nat.le_mul_of_pos_right _ (hp (t + 3))
    rw [e2]; nlinarith
  have hdp : (deg n k + 1) ^ (5 * k ^ 2) ≤ n ^ (20 * k ^ 2) := by
    calc (deg n k + 1) ^ (5 * k ^ 2) ≤ (n ^ 4) ^ (5 * k ^ 2) := Nat.pow_le_pow_left hdeg _
      _ = n ^ (20 * k ^ 2) := by rw [← pow_mul]; ring_nf
  set X := n ^ (k + (t + 7) + 20 * k ^ 2) with hX
  have hA : n ^ k * (nodeCost n k T * (deg n k + 1) ^ (5 * k ^ 2)) ≤ X := by
    calc _ ≤ n ^ k * (n ^ (t + 7) * n ^ (20 * k ^ 2)) := by gcongr
      _ = X := by rw [hX, pow_add, pow_add]; ring
  have hB : n ^ k * (deg n k + 1) ^ (5 * k ^ 2) * (2 * k + 1) ≤ X := by
    have e1 : 2 * k + 1 ≤ n ^ (t + 7) := by
      calc 2 * k + 1 ≤ n ^ 3 := by nlinarith
        _ ≤ n ^ (t + 7) := Nat.pow_le_pow_right hn1 (by omega)
    calc _ ≤ n ^ k * n ^ (20 * k ^ 2) * n ^ (t + 7) := by gcongr
      _ = X := by rw [hX, pow_add, pow_add]; ring
  have hC : 2 + 2 * k ≤ X := by
    calc 2 + 2 * k ≤ n ^ 3 := by nlinarith
      _ ≤ X := Nat.pow_le_pow_right hn1 (by omega)
  have hD : searchCost n k T ≤ 3 * X := by unfold searchCost; omega
  have h16 : 16 ≤ n ^ 4 := by nlinarith
  calc 2 * (2 + 2 * searchCost n k T) ≤ 16 * X := by have := hp (k + (t + 7) + 20 * k ^ 2); omega
    _ ≤ n ^ 4 * X := Nat.mul_le_mul_right _ h16
    _ = n ^ (4 + (k + (t + 7) + 20 * k ^ 2)) := by rw [hX, ← pow_add]
    _ ≤ n ^ ((t + 32) * k ^ 2) := by
      refine Nat.pow_le_pow_right hn1 ?_
      have h1 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk
      have h2 : k ≤ k ^ 2 := by nlinarith
      nlinarith

/-- **Theorem 1.1.** Suppose `sfm n` minimizes every submodular function on `n` vertices with at
most `C (n+1)^c` oracle queries, additions, subtractions and comparisons. Then for all
`1 ≤ k ≤ n`, the deterministic program `minPartition (sfm n) k` returns a minimum `k`-partition of
any submodular function `f` on `n` vertices, using at most `n^((C + 2c + 32) k²)` oracle queries,
additions, subtractions and comparisons of function values. Since `C` and `c` do not depend on
`n`, `k` or `f`, this is the bound `n^{O(k²)}` of the paper. -/
theorem main (sfm : ∀ n, Prog (Finset (Fin n)) (Finset (Fin n))) (C c : ℕ)
    (hsfm : ∀ n, IsSFM (sfm n) (C * (n + 1) ^ c))
    (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (f : Finset (Fin n) → ℝ) (hf : Submodular f) :
    IsMinKPart f ((minPartition (sfm n) k).result f) ∧
      (minPartition (sfm n) k).time f ≤ n ^ ((C + 2 * c + 32) * k ^ 2) := by
  obtain ⟨h1, h2⟩ := minPartition_spec (hsfm n) hf hk hkn
  refine ⟨h1, h2.trans ?_⟩
  split_ifs with hk1
  · exact Nat.zero_le _
  · have hn : 2 ≤ n := by omega
    refine searchCost_le hn hk hkn ?_
    calc C * (n + 1) ^ c ≤ n ^ C * (n ^ 2) ^ c := by
          gcongr
          · exact (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left hn C)
          · nlinarith
      _ = n ^ (C + 2 * c) := by rw [← pow_mul, pow_add]

/-- The output of `IsMinKPart` is also optimal among Mathlib's `Finpartition`s of the vertex set
into `k` parts. -/
theorem IsMinKPart.le_finpartition {n k : ℕ} {f : Finset (Fin n) → ℝ}
    {Y : Fin k → Finset (Fin n)} (hY : IsMinKPart f Y)
    (P : Finpartition (univ : Finset (Fin n))) (hP : P.parts.card = k) :
    ∑ i, f (Y i) ≤ ∑ A ∈ P.parts, f A := by
  obtain ⟨Q, hQ, hQP⟩ := exists_labeling P.parts hP (fun A hA => P.nonempty_of_mem_parts hA)
    (fun A hA B hB hne => P.disjoint hA hB hne) fun v => by
      simpa using P.exists_mem (mem_univ v)
  have := hY.2 Q hQ
  rwa [hQ.cost_eq_sum_image, hQP] at this

end SubK
