import SubK.Basic
import Mathlib.Data.List.GetD

/-!
# Fully combinatorial oracle programs

The computational model of Section 2. A program cannot look at function values: it keeps them in
a store and only refers to them by their position ("handle"). The only operations on values are
oracle queries, additions, subtractions and comparisons; each costs one unit and they are the
only operations that are charged. Programs are deterministic by construction.

* `sim` runs a program on an oracle which is itself computed by programs.
* `perturb` is the lexicographic tie-breaking of Section 2: it runs a program on the pairs
  `(f, ψ)`, and `perturb_spec` says that this agrees with running it on `f + ε ψ` for all
  sufficiently small `ε > 0`.
-/

namespace SubK

open Filter Topology

/-- Oracle programs with queries in `Q` and results in `α`. The continuation of an operation
producing a value receives the handle of the new value. -/
inductive Prog (Q α : Type)
  | ret (a : α)
  | query (q : Q) (next : ℕ → Prog Q α)
  | add (i j : ℕ) (next : ℕ → Prog Q α)
  | sub (i j : ℕ) (next : ℕ → Prog Q α)
  | le (i j : ℕ) (next : Bool → Prog Q α)

namespace Prog

variable {Q Q' α β γ : Type}

/-- Run a program: result, final store, and number of operations. -/
noncomputable def eval (O : Q → ℝ) : Prog Q α → List ℝ → α × List ℝ × ℕ
  | ret a, σ => (a, σ, 0)
  | query q k, σ =>
    let r := eval O (k σ.length) (σ ++ [O q]); (r.1, r.2.1, r.2.2 + 1)
  | add i j k, σ =>
    let r := eval O (k σ.length) (σ ++ [σ.getD i 0 + σ.getD j 0]); (r.1, r.2.1, r.2.2 + 1)
  | sub i j k, σ =>
    let r := eval O (k σ.length) (σ ++ [σ.getD i 0 - σ.getD j 0]); (r.1, r.2.1, r.2.2 + 1)
  | le i j k, σ =>
    let r := eval O (k (decide (σ.getD i 0 ≤ σ.getD j 0))) σ; (r.1, r.2.1, r.2.2 + 1)

/-- The result of a program started with an empty store. -/
noncomputable def result (O : Q → ℝ) (p : Prog Q α) : α := (eval O p []).1

/-- The number of oracle queries, additions, subtractions and comparisons. -/
noncomputable def time (O : Q → ℝ) (p : Prog Q α) : ℕ := (eval O p []).2.2

/-- Sequential composition. -/
def bind : Prog Q α → (α → Prog Q β) → Prog Q β
  | ret a, g => g a
  | query q k, g => query q fun h => (k h).bind g
  | add i j k, g => add i j fun h => (k h).bind g
  | sub i j k, g => sub i j fun h => (k h).bind g
  | le i j k, g => le i j fun b => (k b).bind g

instance : Monad (Prog Q) where
  pure := ret
  bind := bind

/-- The value stored at a handle. -/
def Holds (σ : List ℝ) (h : ℕ) (x : ℝ) : Prop := σ[h]? = some x

lemma Holds.mono {σ τ : List ℝ} {h : ℕ} {x : ℝ} (hh : Holds σ h x) (hp : σ <+: τ) :
    Holds τ h x := by
  obtain ⟨t, rfl⟩ := hp
  unfold Holds at *
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hh).1]; exact hh

lemma Holds.getD {σ : List ℝ} {h : ℕ} {x : ℝ} (hh : Holds σ h x) : σ.getD h 0 = x := by
  unfold Holds at hh; rw [List.getD_eq_getElem?_getD, hh]; rfl

lemma holds_append (σ : List ℝ) (x : ℝ) : Holds (σ ++ [x]) σ.length x := by simp [Holds]

/-- `Spec O p σ c post`: started in the store `σ`, the program `p` only extends the store, uses
at most `c` operations, and its result and final store satisfy `post`. -/
def Spec (O : Q → ℝ) (p : Prog Q α) (σ : List ℝ) (c : ℕ) (post : α → List ℝ → Prop) : Prop :=
  σ <+: (eval O p σ).2.1 ∧ (eval O p σ).2.2 ≤ c ∧ post (eval O p σ).1 (eval O p σ).2.1

variable {O : Q → ℝ} {σ : List ℝ}

lemma eval_bind (p : Prog Q α) (g : α → Prog Q β) (σ : List ℝ) :
    eval O (p >>= g) σ =
      ((eval O (g (eval O p σ).1) (eval O p σ).2.1).1,
       (eval O (g (eval O p σ).1) (eval O p σ).2.1).2.1,
       (eval O p σ).2.2 + (eval O (g (eval O p σ).1) (eval O p σ).2.1).2.2) := by
  change eval O (p.bind g) σ = _
  induction p generalizing σ with
  | ret a => simp [bind, eval]
  | query q k ih => simp only [bind, eval, ih]; ext <;> simp; omega
  | add i j k ih => simp only [bind, eval, ih]; ext <;> simp; omega
  | sub i j k ih => simp only [bind, eval, ih]; ext <;> simp; omega
  | le i j k ih => simp only [bind, eval, ih]; ext <;> simp; omega

lemma Spec.bind {p : Prog Q α} {g : α → Prog Q β} {c₁ c₂ : ℕ} {P : α → List ℝ → Prop}
    {R : β → List ℝ → Prop} (h₁ : Spec O p σ c₁ P)
    (h₂ : ∀ a τ, σ <+: τ → P a τ → Spec O (g a) τ c₂ R) : Spec O (p >>= g) σ (c₁ + c₂) R := by
  obtain ⟨a1, a2, a3⟩ := h₁
  obtain ⟨b1, b2, b3⟩ := h₂ _ _ a1 a3
  unfold Spec
  rw [eval_bind]
  exact ⟨a1.trans b1, Nat.add_le_add a2 b2, b3⟩

lemma Spec.weaken {p : Prog Q α} {c₁ c₂ : ℕ} {P R : α → List ℝ → Prop} (h : Spec O p σ c₁ P)
    (hc : c₁ ≤ c₂) (hPR : ∀ a τ, σ <+: τ → P a τ → R a τ) : Spec O p σ c₂ R :=
  ⟨h.1, h.2.1.trans hc, hPR _ _ h.1 h.2.2⟩

lemma spec_ret {a : α} {P : α → List ℝ → Prop} (h : P a σ) :
    Spec O (pure a : Prog Q α) σ 0 P := ⟨List.prefix_rfl, le_rfl, h⟩

/-- Query the oracle and return the handle of the answer. -/
def queryH (q : Q) : Prog Q ℕ := query q ret
/-- Add two values and return the handle of the sum. -/
def addH (i j : ℕ) : Prog Q ℕ := add i j ret
/-- Subtract two values and return the handle of the difference. -/
def subH (i j : ℕ) : Prog Q ℕ := sub i j ret
/-- Compare two values. -/
def leH (i j : ℕ) : Prog Q Bool := le i j ret

lemma spec_queryH (q : Q) : Spec O (queryH q) σ 1 fun h τ => Holds τ h (O q) :=
  ⟨List.prefix_append _ _, le_rfl, holds_append _ _⟩

lemma spec_addH {i j : ℕ} {x y : ℝ} (hi : Holds σ i x) (hj : Holds σ j y) :
    Spec O (addH i j : Prog Q ℕ) σ 1 fun h τ => Holds τ h (x + y) := by
  refine ⟨List.prefix_append _ _, le_rfl, ?_⟩
  change Holds (σ ++ [σ.getD i 0 + σ.getD j 0]) σ.length _
  rw [hi.getD, hj.getD]
  exact holds_append _ _

lemma spec_subH {i j : ℕ} {x y : ℝ} (hi : Holds σ i x) (hj : Holds σ j y) :
    Spec O (subH i j : Prog Q ℕ) σ 1 fun h τ => Holds τ h (x - y) := by
  refine ⟨List.prefix_append _ _, le_rfl, ?_⟩
  change Holds (σ ++ [σ.getD i 0 - σ.getD j 0]) σ.length _
  rw [hi.getD, hj.getD]
  exact holds_append _ _

lemma spec_leH {i j : ℕ} {x y : ℝ} (hi : Holds σ i x) (hj : Holds σ j y) :
    Spec O (leH i j : Prog Q Bool) σ 1 fun b _ => (b = true ↔ x ≤ y) := by
  refine ⟨List.prefix_rfl, le_rfl, ?_⟩
  change decide (σ.getD i 0 ≤ σ.getD j 0) = true ↔ _
  rw [hi.getD, hj.getD, decide_eq_true_iff]

/-! ### Running a program on a computed oracle -/

/-- Run a program with queries in `Q'` by answering each query with the program `impl`. The list
`ρ` translates the handles, and `z` is a handle holding `0`. -/
def sim (impl : Q' → Prog Q ℕ) (z : ℕ) : Prog Q' α → List ℕ → Prog Q α
  | ret a, _ => ret a
  | query q k, ρ => (impl q).bind fun h => sim impl z (k ρ.length) (ρ ++ [h])
  | add i j k, ρ => add (ρ.getD i z) (ρ.getD j z) fun h => sim impl z (k ρ.length) (ρ ++ [h])
  | sub i j k, ρ => sub (ρ.getD i z) (ρ.getD j z) fun h => sim impl z (k ρ.length) (ρ ++ [h])
  | le i j k, ρ => le (ρ.getD i z) (ρ.getD j z) fun b => sim impl z (k b) ρ

/-- The store `τ` of the simulated program is represented by `ρ` in the store `σ`. -/
def Rep (σ : List ℝ) (z : ℕ) (ρ : List ℕ) (τ : List ℝ) : Prop :=
  ρ.length = τ.length ∧ ∀ i, Holds σ (ρ.getD i z) (τ.getD i 0)

lemma Rep.mono {σ' : List ℝ} {z : ℕ} {ρ : List ℕ} {τ : List ℝ} (h : Rep σ z ρ τ)
    (hp : σ <+: σ') : Rep σ' z ρ τ := ⟨h.1, fun i => (h.2 i).mono hp⟩

lemma Rep.snoc {z : ℕ} {ρ : List ℕ} {τ : List ℝ} (h : Rep σ z ρ τ) {a : ℕ} {x : ℝ}
    (ha : Holds σ a x) : Rep σ z (ρ ++ [a]) (τ ++ [x]) := by
  refine ⟨by simp [h.1], fun i => ?_⟩
  have h2 := h.2 i
  rcases lt_trichotomy i ρ.length with hi | hi | hi
  · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (h.1 ▸ hi)]; exact h2
  · subst hi
    rw [List.getD_append_right _ _ _ _ le_rfl, List.getD_append_right _ _ _ _ h.1.ge, h.1]
    simpa using ha
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by rw [← h.1]; omega)] at h2
    rw [List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp [← h.1]; omega)]
    exact h2

/-- Simulation is correct, and multiplies the number of operations by the cost of a query. -/
lemma sim_spec {impl : Q' → Prog Q ℕ} {z c : ℕ} {g : Q' → ℝ} {σ₀ : List ℝ} (hc : 1 ≤ c)
    (himpl : ∀ q σ, σ₀ <+: σ → Spec O (impl q) σ c fun h τ => Holds τ h (g q))
    (p : Prog Q' α) (σ : List ℝ) (hσ : σ₀ <+: σ) (ρ : List ℕ) (τ : List ℝ)
    (hR : Rep σ z ρ τ) :
    Spec O (sim impl z p ρ) σ (c * (eval g p τ).2.2) fun a _ => a = (eval g p τ).1 := by
  induction p generalizing σ ρ τ with
  | ret a => exact ⟨List.prefix_rfl, Nat.zero_le _, rfl⟩
  | query q k ih =>
    have := (himpl q σ hσ).bind (g := fun h => sim impl z (k ρ.length) (ρ ++ [h]))
      fun h σ' hp hh => ih ρ.length σ' (hσ.trans hp) _ _ ((hR.mono hp).snoc hh)
    change Spec O (impl q >>= fun h => sim impl z (k ρ.length) (ρ ++ [h])) σ _ _
    rw [hR.1] at this ⊢
    refine Spec.weaken this ?_ fun a _ _ h => h
    simp only [eval]; rw [Nat.mul_add]; omega
  | add i j k ih =>
    have := (spec_addH (O := O) (hR.2 i) (hR.2 j)).bind
      (g := fun h => sim impl z (k ρ.length) (ρ ++ [h]))
      fun h σ' hp hh => ih ρ.length σ' (hσ.trans hp) _ _ ((hR.mono hp).snoc hh)
    change Spec O (addH (ρ.getD i z) (ρ.getD j z) >>= fun h => sim impl z (k ρ.length) (ρ ++ [h])) σ _ _
    rw [hR.1] at this ⊢
    refine Spec.weaken this ?_ fun a _ _ h => h
    simp only [eval]; rw [Nat.mul_add]; omega
  | sub i j k ih =>
    have := (spec_subH (O := O) (hR.2 i) (hR.2 j)).bind
      (g := fun h => sim impl z (k ρ.length) (ρ ++ [h]))
      fun h σ' hp hh => ih ρ.length σ' (hσ.trans hp) _ _ ((hR.mono hp).snoc hh)
    change Spec O (subH (ρ.getD i z) (ρ.getD j z) >>= fun h => sim impl z (k ρ.length) (ρ ++ [h])) σ _ _
    rw [hR.1] at this ⊢
    refine Spec.weaken this ?_ fun a _ _ h => h
    simp only [eval]; rw [Nat.mul_add]; omega
  | le i j k ih =>
    have := (spec_leH (O := O) (hR.2 i) (hR.2 j)).bind (g := fun b => sim impl z (k b) ρ)
      (c₂ := c * (eval g (k (decide (τ.getD i 0 ≤ τ.getD j 0))) τ).2.2)
      (R := fun a _ => a = (eval g (k (decide (τ.getD i 0 ≤ τ.getD j 0))) τ).1)
      fun b σ' hp hb => by
        have : b = decide (τ.getD i 0 ≤ τ.getD j 0) := by
          rw [Bool.eq_iff_iff, hb, decide_eq_true_iff]
        subst this
        exact ih _ σ' (hσ.trans hp) _ _ (hR.mono hp)
    refine Spec.weaken this ?_ fun a _ _ h => h
    simp only [eval]; rw [Nat.mul_add]; omega

lemma rep_nil {z : ℕ} (hz : Holds σ z 0) : Rep σ z [] [] := ⟨rfl, fun _ => by simpa using hz⟩

/-! ### Lexicographic perturbation -/

/-- Run a program on the lexicographically ordered pairs `(f, ψ)`. The integers `ψ` do not come
from the oracle: the program tracks them itself in the list `bs`, so only operations on values of
`f` are executed. A comparison of pairs takes at most two comparisons of values. -/
def perturb (ψ : Q → ℤ) : Prog Q α → List ℤ → Prog Q α
  | ret a, _ => ret a
  | query q k, bs => query q fun h => perturb ψ (k h) (bs ++ [ψ q])
  | add i j k, bs => add i j fun h => perturb ψ (k h) (bs ++ [bs.getD i 0 + bs.getD j 0])
  | sub i j k, bs => sub i j fun h => perturb ψ (k h) (bs ++ [bs.getD i 0 - bs.getD j 0])
  | le i j k, bs => le i j fun b =>
      if b then le j i fun b' =>
        if b' then perturb ψ (k (decide (bs.getD i 0 ≤ bs.getD j 0))) bs
        else perturb ψ (k true) bs
      else perturb ψ (k false) bs

/-- For small `ε > 0`, comparing `a + ε β` with `b + ε γ` is comparing pairs. -/
lemma eventually_lt {a b : ℝ} (h : a < b) (β γ : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), a + ε * β < b + ε * γ := by
  have h1 : Tendsto (fun ε : ℝ => a + ε * β) (𝓝[>] 0) (𝓝 a) := by
    have : Tendsto (fun ε : ℝ => a + ε * β) (𝓝 0) (𝓝 (a + 0 * β)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun ε : ℝ => b + ε * γ) (𝓝[>] 0) (𝓝 b) := by
    have : Tendsto (fun ε : ℝ => b + ε * γ) (𝓝 0) (𝓝 (b + 0 * γ)) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  exact h1.eventually_lt h2 h

/-- The store of the run on `f + ε ψ`. -/
def mix (ε : ℝ) (σ : List ℝ) (bs : List ℤ) : List ℝ :=
  List.zipWith (fun (a : ℝ) (b : ℤ) => a + ε * (b : ℝ)) σ bs

lemma mix_getD {ε : ℝ} {σ : List ℝ} {bs : List ℤ} (h : σ.length = bs.length) (i : ℕ) :
    (mix ε σ bs).getD i 0 = σ.getD i 0 + ε * ((bs.getD i 0 : ℤ) : ℝ) := by
  rcases lt_or_ge i σ.length with hi | hi
  · rw [List.getD_eq_getElem _ _ (by simp [mix, ← h, hi]), List.getD_eq_getElem _ _ hi,
      List.getD_eq_getElem _ _ (h ▸ hi)]
    simp [mix]
  · rw [List.getD_eq_default _ _ (by simp [mix, ← h, hi]), List.getD_eq_default _ _ hi,
      List.getD_eq_default _ _ (h ▸ hi)]
    simp

lemma mix_snoc {ε : ℝ} {σ : List ℝ} {bs : List ℤ} (h : σ.length = bs.length) (x : ℝ) (b : ℤ) :
    mix ε (σ ++ [x]) (bs ++ [b]) = mix ε σ bs ++ [x + ε * b] := by
  simp [mix, List.zipWith_append h]

lemma mix_length {ε : ℝ} {σ : List ℝ} {bs : List ℤ} (h : σ.length = bs.length) :
    (mix ε σ bs).length = σ.length := by simp [mix, h]

/-- The lexicographic run on `(f, ψ)` agrees with the run on `f + ε ψ` for all sufficiently small
`ε > 0`, and uses at most twice as many operations. -/
lemma perturb_spec (f : Q → ℝ) (ψ : Q → ℤ) (p : Prog Q α) (σ : List ℝ) (bs : List ℤ)
    (h : σ.length = bs.length) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (eval f (perturb ψ p bs) σ).1 = (eval (fun q => f q + ε * (ψ q : ℝ)) p (mix ε σ bs)).1 ∧
      (eval f (perturb ψ p bs) σ).2.2 ≤
        2 * (eval (fun q => f q + ε * (ψ q : ℝ)) p (mix ε σ bs)).2.2 := by
  induction p generalizing σ bs with
  | ret a => exact Eventually.of_forall fun ε => ⟨rfl, Nat.zero_le _⟩
  | query q k ih =>
    filter_upwards [ih σ.length (σ ++ [f q]) (bs ++ [ψ q]) (by simp [h])] with ε hε
    rw [mix_snoc h] at hε
    simp only [perturb, eval, mix_length h]
    exact ⟨hε.1, by omega⟩
  | add i j k ih =>
    filter_upwards [ih σ.length (σ ++ [σ.getD i 0 + σ.getD j 0])
      (bs ++ [bs.getD i 0 + bs.getD j 0]) (by simp [h])] with ε hε
    rw [mix_snoc h] at hε
    simp only [perturb, eval, mix_length h, mix_getD h]
    have e : σ.getD i 0 + σ.getD j 0 + ε * ((bs.getD i 0 + bs.getD j 0 : ℤ) : ℝ) =
      σ.getD i 0 + ε * ((bs.getD i 0 : ℤ) : ℝ) + (σ.getD j 0 + ε * ((bs.getD j 0 : ℤ) : ℝ)) := by
      push_cast; ring
    rw [e] at hε
    exact ⟨hε.1, by omega⟩
  | sub i j k ih =>
    filter_upwards [ih σ.length (σ ++ [σ.getD i 0 - σ.getD j 0])
      (bs ++ [bs.getD i 0 - bs.getD j 0]) (by simp [h])] with ε hε
    rw [mix_snoc h] at hε
    simp only [perturb, eval, mix_length h, mix_getD h]
    have e : σ.getD i 0 - σ.getD j 0 + ε * ((bs.getD i 0 - bs.getD j 0 : ℤ) : ℝ) =
      σ.getD i 0 + ε * ((bs.getD i 0 : ℤ) : ℝ) - (σ.getD j 0 + ε * ((bs.getD j 0 : ℤ) : ℝ)) := by
      push_cast; ring
    rw [e] at hε
    exact ⟨hε.1, by omega⟩
  | le i j k ih =>
    simp only [perturb, eval, mix_getD h]
    rcases lt_trichotomy (σ.getD i 0) (σ.getD j 0) with hlt | heq | hgt
    · filter_upwards [ih true σ bs h,
        eventually_lt hlt ((bs.getD i 0 : ℤ) : ℝ) ((bs.getD j 0 : ℤ) : ℝ)] with ε hε hc
      rw [decide_eq_true hc.le, decide_eq_true hlt.le]
      simp only [if_true, eval]
      rw [decide_eq_false (not_le.2 hlt)]
      simp only [Bool.false_eq_true, if_false]
      exact ⟨hε.1, by omega⟩
    · filter_upwards [ih (decide (bs.getD i 0 ≤ bs.getD j 0)) σ bs h,
        self_mem_nhdsWithin] with ε hε hpos
      have hpos : 0 < ε := hpos
      have e : decide (σ.getD i 0 + ε * ((bs.getD i 0 : ℤ) : ℝ) ≤
          σ.getD j 0 + ε * ((bs.getD j 0 : ℤ) : ℝ)) = decide (bs.getD i 0 ≤ bs.getD j 0) := by
        rw [decide_eq_decide, heq, add_le_add_iff_left, mul_le_mul_iff_right₀ hpos, Int.cast_le]
      rw [e, decide_eq_true heq.le]
      simp only [if_true, eval]
      rw [decide_eq_true heq.ge]
      simp only [if_true]
      exact ⟨hε.1, by omega⟩
    · filter_upwards [ih false σ bs h,
        eventually_lt hgt ((bs.getD j 0 : ℤ) : ℝ) ((bs.getD i 0 : ℤ) : ℝ)] with ε hε hc
      rw [decide_eq_false (not_le.2 hc), decide_eq_false (not_le.2 hgt)]
      simp only [Bool.false_eq_true, if_false]
      exact ⟨hε.1, by omega⟩

/-! ### Loops -/

/-- Tabulate a function given by programs returning handles. -/
def tab [DecidableEq β] (p : β → Prog Q ℕ) : List β → Prog Q (β → ℕ)
  | [] => pure fun _ => 0
  | b :: l => do
    let h ← p b
    let g ← tab p l
    pure (Function.update g b h)

lemma tab_spec [DecidableEq β] {p : β → Prog Q ℕ} {c : ℕ} {x : β → ℝ} {σ₀ : List ℝ}
    (l : List β) (hp : ∀ b ∈ l, ∀ σ, σ₀ <+: σ → Spec O (p b) σ c fun h τ => Holds τ h (x b))
    (σ : List ℝ) (hσ : σ₀ <+: σ) :
    Spec O (tab p l) σ (l.length * c) fun g τ => ∀ b ∈ l, Holds τ (g b) (x b) := by
  induction l generalizing σ with
  | nil => exact (spec_ret (by simp)).weaken (Nat.zero_le _) fun _ _ _ h => h
  | cons b l ih =>
    refine Spec.weaken (c₁ := c + (l.length * c + 0)) ?_ (by simp [Nat.succ_mul]; omega)
      fun _ _ _ h => h
    refine (hp b (by simp) σ hσ).bind fun h τ hτ hh => ?_
    refine (ih (fun b' hb' => hp b' (List.mem_cons_of_mem _ hb')) τ (hσ.trans hτ)).bind
      fun g τ' hτ' hg => spec_ret ?_
    intro b' hb'
    by_cases hbb : b' = b
    · subst hbb; rw [Function.update_self]; exact hh.mono hτ'
    · rw [Function.update_of_ne hbb]
      exact hg b' ((List.mem_cons.1 hb').resolve_left hbb)

/-- Run a program for each element of a list and concatenate the results. -/
def collect (p : β → Prog Q (List γ)) : List β → Prog Q (List γ)
  | [] => pure []
  | b :: l => do
    let r ← p b
    let s ← collect p l
    pure (r ++ s)

lemma collect_spec {p : β → Prog Q (List γ)} {c m : ℕ} {good : γ → Prop}
    {found : β → List γ → Prop} (hmono : ∀ b r r', found b r → r ⊆ r' → found b r')
    {σ₀ : List ℝ} (l : List β)
    (hp : ∀ b ∈ l, ∀ σ, σ₀ <+: σ → Spec O (p b) σ c fun r _ =>
      r.length ≤ m ∧ (∀ a ∈ r, good a) ∧ found b r)
    (σ : List ℝ) (hσ : σ₀ <+: σ) :
    Spec O (collect p l) σ (l.length * c) fun r _ =>
      r.length ≤ l.length * m ∧ (∀ a ∈ r, good a) ∧ ∀ b ∈ l, found b r := by
  induction l generalizing σ with
  | nil => exact (spec_ret (by simp)).weaken (Nat.zero_le _) fun _ _ _ h => h
  | cons b l ih =>
    refine Spec.weaken (c₁ := c + (l.length * c + 0)) ?_ (by simp [Nat.succ_mul]; omega)
      fun _ _ _ h => h
    refine (hp b (by simp) σ hσ).bind fun r τ hτ hr => ?_
    refine (ih (fun b' hb' => hp b' (List.mem_cons_of_mem _ hb')) τ (hσ.trans hτ)).bind
      fun s τ' _ hs => spec_ret ⟨?_, ?_, ?_⟩
    · rw [List.length_append, List.length_cons, Nat.succ_mul]
      have := hr.1; have := hs.1; omega
    · intro a ha
      rcases List.mem_append.1 ha with h | h
      exacts [hr.2.1 a h, hs.2.1 a h]
    · intro b' hb'
      rcases List.mem_cons.1 hb' with rfl | h
      · exact hmono _ _ _ hr.2.2 (List.subset_append_left _ _)
      · exact hmono _ _ _ (hs.2.2 b' h) (List.subset_append_right _ _)

/-- Filter a list by a test given by a program. -/
def select (p : β → Prog Q Bool) : List β → Prog Q (List β)
  | [] => pure []
  | b :: l => do
    let t ← p b
    let s ← select p l
    pure (if t then b :: s else s)

lemma select_spec {p : β → Prog Q Bool} {c : ℕ} {good : β → Prop} {σ₀ : List ℝ} (l : List β)
    (hp : ∀ b ∈ l, ∀ σ, σ₀ <+: σ → Spec O (p b) σ c fun t _ => (t = true ↔ good b))
    (σ : List ℝ) (hσ : σ₀ <+: σ) :
    Spec O (select p l) σ (l.length * c) fun r _ => ∀ b, b ∈ r ↔ b ∈ l ∧ good b := by
  induction l generalizing σ with
  | nil => exact (spec_ret (by simp)).weaken (Nat.zero_le _) fun _ _ _ h => h
  | cons b l ih =>
    refine Spec.weaken (c₁ := c + (l.length * c + 0)) ?_ (by simp [Nat.succ_mul]; omega)
      fun _ _ _ h => h
    refine (hp b (by simp) σ hσ).bind fun t τ hτ ht => ?_
    refine (ih (fun b' hb' => hp b' (List.mem_cons_of_mem _ hb')) τ (hσ.trans hτ)).bind
      fun s τ' _ hs => spec_ret ?_
    intro b'
    by_cases h : t = true
    · rw [if_pos h, List.mem_cons, List.mem_cons, hs]
      constructor
      · rintro (rfl | h')
        exacts [⟨Or.inl rfl, ht.1 h⟩, ⟨Or.inr h'.1, h'.2⟩]
      · rintro ⟨rfl | h', h''⟩
        exacts [Or.inl rfl, Or.inr ⟨h', h''⟩]
    · rw [if_neg h, List.mem_cons, hs]
      constructor
      · exact fun h' => ⟨Or.inr h'.1, h'.2⟩
      · rintro ⟨rfl | h', h''⟩
        exacts [absurd (ht.2 h'') h, ⟨h', h''⟩]

/-- Add the oracle values of a list of queries to the value at `h`. -/
def sumQ : List Q → ℕ → Prog Q ℕ
  | [], h => pure h
  | q :: l, h => do
    let a ← queryH q
    let h' ← addH h a
    sumQ l h'

lemma sumQ_spec (l : List Q) (σ : List ℝ) (h : ℕ) (x : ℝ) (hh : Holds σ h x) :
    Spec O (sumQ l h) σ (2 * l.length) fun a τ => Holds τ a (x + (l.map O).sum) := by
  induction l generalizing σ h x with
  | nil => exact (spec_ret (by simpa using hh)).weaken le_rfl fun _ _ _ h => h
  | cons q l ih =>
    refine Spec.weaken (c₁ := 1 + (1 + 2 * l.length)) ?_ (by simp; omega) fun _ _ _ h => h
    refine (spec_queryH q).bind fun a τ hτ ha => ?_
    refine (spec_addH (hh.mono hτ) ha).bind fun b τ' _ hb => ?_
    have := ih τ' b _ hb
    simpa [add_assoc] using this

/-- Keep the cheapest of a list of candidates, where `v a` computes the value of `a`. -/
def best (v : β → Prog Q ℕ) : List β → β → ℕ → Prog Q β
  | [], b, _ => pure b
  | a :: l, b, h => do
    let h' ← v a
    let t ← leH h h'
    if t then best v l b h else best v l a h'

lemma best_spec {v : β → Prog Q ℕ} {c : ℕ} {x : β → ℝ} {σ₀ : List ℝ}
    (hv : ∀ b σ, σ₀ <+: σ → Spec O (v b) σ c fun h τ => Holds τ h (x b))
    (l : List β) (b : β) (h : ℕ) (σ : List ℝ) (hσ : σ₀ <+: σ) (hh : Holds σ h (x b)) :
    Spec O (best v l b h) σ (l.length * (c + 1)) fun r _ =>
      (r = b ∨ r ∈ l) ∧ x r ≤ x b ∧ ∀ a ∈ l, x r ≤ x a := by
  induction l generalizing b h σ with
  | nil => exact (spec_ret (by simp)).weaken (Nat.zero_le _) fun _ _ _ h => h
  | cons a l ih =>
    refine Spec.weaken (c₁ := c + (1 + l.length * (c + 1))) ?_
      (by simp [Nat.succ_mul]; omega) fun _ _ _ h => h
    refine (hv a σ hσ).bind fun h' τ hτ hh' => ?_
    refine (spec_leH (hh.mono hτ) hh').bind fun t τ' hτ' ht => ?_
    by_cases htt : t = true
    · rw [if_pos htt]
      refine (ih b h τ' (hσ.trans (hτ.trans hτ')) (hh.mono (hτ.trans hτ'))).weaken le_rfl
        fun r _ _ hr => ⟨?_, hr.2.1, ?_⟩
      · exact hr.1.imp id (List.mem_cons_of_mem _)
      · intro a' ha'
        rcases List.mem_cons.1 ha' with rfl | h
        exacts [hr.2.1.trans (ht.1 htt), hr.2.2 a' h]
    · rw [if_neg htt]
      have hlt : x a < x b := not_le.1 fun h => htt (ht.2 h)
      refine (ih a h' τ' (hσ.trans (hτ.trans hτ')) (hh'.mono hτ')).weaken le_rfl
        fun r _ _ hr => ⟨?_, hr.2.1.trans hlt.le, ?_⟩
      · exact Or.inr (hr.1.elim (fun h => h ▸ List.mem_cons_self) (List.mem_cons_of_mem _))
      · intro a' ha'
        rcases List.mem_cons.1 ha' with rfl | h
        exacts [hr.2.1, hr.2.2 a' h]

/-- Produce a handle holding `0`. -/
def zero (q : Q) : Prog Q ℕ := do
  let a ← queryH q
  subH a a

lemma zero_spec (q : Q) : Spec O (zero q) σ 2 fun h τ => Holds τ h 0 :=
  (spec_queryH q).bind fun a τ _ ha => by simpa using spec_subH (O := O) ha ha

end Prog

end SubK
