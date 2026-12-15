import Q291.Base

/-!
# Vasilyev's Question 7.12, first half: `δ_k → 0` (Q291), kernel-checked

Definitions 5.3 and 5.10 of arXiv:2611.20344v2: for `S` periodic mod `M = 2^k` (a set of residues), the residue
graph `ℛ_k(S)` has the edges `r → g(r)` and `r → g(r) + M/2`, where `g(r) = U(r̂) mod M` for `r ∈ S` and
`D(r̂) mod M` otherwise, `r̂ ∈ [1, M]` the representative. `S` is uniformly descending if every closed walk of
length `ℓ ≥ 1` with `a` vertices in `S` has `3^a < 2^ℓ` (it suffices to ask this of cycles; walks are stronger).
`δ_k` is the least density of `S △ (2ℕ − 1)` over uniformly descending `S`.

* `Q291.Sk_UD`: `S_k = (2ℕ − 1) ∖ F_k`, `F_k = {r : every prefix multiplier 3^(a_j)/2^j ≥ 1, j ≤ k}`, is uniformly
  descending, by the future-minimum potential `C_k(r) = min_{j ≤ k} 3^(a_j(r̂)) 2^(k-j)`:
  `f(r) C_k(s) ≤ C_k(r)` on every edge (the written proof of L2960, Theorem 1; construction of Mira-Cult/math).
* `Q291.δ_le`: `δ_k ≤ ((1 + √3)/(2√2))^k = 0.96593^k` for `k ≥ 1`; `Q291.δ_tendsto`: `δ_k → 0`.
-/

namespace Q291

open Filter Topology

/-- representative `r̂ ∈ [1, 2^k]` of a residue `r ∈ [0, 2^k)` -/
def rhat (k r : ℕ) : ℕ := if r = 0 then 2 ^ k else r

/-- Definition 5.3: `g(r)` -/
def g (k : ℕ) (S : Finset ℕ) (r : ℕ) : ℕ := (if r ∈ S then U (rhat k r) else D (rhat k r)) % 2 ^ k

/-- the two edges `r → g(r)` and `r → g(r) + 2^(k-1)` of the residue graph `ℛ_k(S)` -/
def Edge (k : ℕ) (S : Finset ℕ) (r s : ℕ) : Prop := s = g k S r ∨ s = (g k S r + 2 ^ (k - 1)) % 2 ^ k

/-- Definition 5.10, uniform descent: every closed walk of `ℛ_k(S)` of length `ℓ ≥ 1` with `a` vertices in `S`
has `3^a < 2^ℓ` -/
def UD (k : ℕ) (S : Finset ℕ) : Prop :=
  ∀ (ℓ : ℕ) (w : ℕ → ℕ), 0 < ℓ → (∀ i ≤ ℓ, w i < 2 ^ k) → w ℓ = w 0 →
    (∀ i < ℓ, Edge k S (w i) (w (i + 1))) → 3 ^ ((Finset.range ℓ).filter (fun i => w i ∈ S)).card < 2 ^ ℓ

/-- the number of residues mod `2^k` where `S` and `2ℕ − 1` differ -/
def diffCount (k : ℕ) (S : Finset ℕ) : ℕ :=
  ((Finset.range (2 ^ k)).filter (fun r => ¬ (r ∈ S ↔ r % 2 = 1))).card

/-- `δ_k`: the least density of `S △ (2ℕ − 1)` over the uniformly descending `S` periodic mod `2^k` -/
noncomputable def δ (k : ℕ) : ℝ :=
  sInf {d : ℝ | ∃ S : Finset ℕ, S ⊆ Finset.range (2 ^ k) ∧ UD k S ∧ d = diffCount k S / 2 ^ k}

/-! ## The future-minimum potential -/

/-- `E k j x = 3^(A j x) · 2^(k-j)` -/
def E (k j x : ℕ) : ℕ := 3 ^ A j x * 2 ^ (k - j)

/-- `cmin k x n = min_{j ≤ n} E k j x` -/
def cmin (k x : ℕ) : ℕ → ℕ
  | 0 => E k 0 x
  | n + 1 => min (cmin k x n) (E k (n + 1) x)

lemma cmin_le (k x : ℕ) : ∀ n j, j ≤ n → cmin k x n ≤ E k j x := by
  intro n
  induction n with
  | zero => intro j hj; rw [show j = 0 by omega]; exact le_rfl
  | succ n ih =>
    intro j hj
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · exact le_trans (min_le_left _ _) (ih j (by omega))
    · rw [show j = n + 1 by omega]; exact min_le_right _ _

lemma cmin_attained (k x : ℕ) : ∀ n, ∃ j ≤ n, cmin k x n = E k j x := by
  intro n
  induction n with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ n ih =>
    obtain ⟨j, hj, he⟩ := ih
    show ∃ j ≤ n + 1, min (cmin k x n) (E k (n + 1) x) = E k j x
    rcases le_total (cmin k x n) (E k (n + 1) x) with h | h
    · exact ⟨j, by omega, by rw [min_eq_left h, he]⟩
    · exact ⟨n + 1, le_rfl, min_eq_right h⟩

lemma E_pos (k j x : ℕ) : 0 < E k j x := by unfold E; positivity

lemma cmin_pos (k x n : ℕ) : 0 < cmin k x n := by
  obtain ⟨j, _, he⟩ := cmin_attained k x n
  rw [he]; exact E_pos _ _ _

/-- the potential `C_k(r) = min_{0 ≤ j ≤ k} 3^(a_j(r̂)) 2^(k-j)` -/
def C (k r : ℕ) : ℕ := cmin k (rhat k r) k

lemma C_le (k r : ℕ) : C k r ≤ 2 ^ k := by
  have := cmin_le k (rhat k r) k 0 (Nat.zero_le _)
  show cmin k (rhat k r) k ≤ 2 ^ k
  simpa [E, A] using this

/-- `S_k = (2ℕ − 1) ∖ F_k`, with `F_k = {r : C_k(r) = 2^k}` -/
def Sk (k : ℕ) : Finset ℕ := (Finset.range (2 ^ k)).filter (fun r => r % 2 = 1 ∧ C k r < 2 ^ k)

lemma Sk_subset (k : ℕ) : Sk k ⊆ Finset.range (2 ^ k) := Finset.filter_subset _ _

lemma rhat_modEq (k r : ℕ) : rhat k r ≡ r [MOD 2 ^ k] := by
  unfold rhat
  split_ifs with h
  · subst h; exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  · rfl

lemma rhat_mod_two (k r : ℕ) (hk : 1 ≤ k) : rhat k r % 2 = r % 2 :=
  Nat.ModEq.of_dvd (show 2 ∣ 2 ^ k from dvd_pow_self 2 (by omega)) (rhat_modEq k r)

/-- **the edge inequality** `f(r) · C_k(s) ≤ C_k(r)` in integer form -/
theorem edge_ineq (k : ℕ) (hk : 1 ≤ k) (r s : ℕ) (hr : r < 2 ^ k) (he : Edge k (Sk k) r s) :
    (if r ∈ Sk k then 3 else 1) * C k s ≤ 2 * C k r := by
  by_cases hF : C k r < 2 ^ k
  · set x := rhat k r with hx
    have hpx : x % 2 = r % 2 := rhat_mod_two k r hk
    have hmem : r ∈ Sk k ↔ r % 2 = 1 := by
      simp only [Sk, Finset.mem_filter, Finset.mem_range]; tauto
    -- g(r) = Tc x mod 2^k
    have hg : g k (Sk k) r = Tc x % 2 ^ k := by
      unfold g
      rw [← hx]
      congr 1
      by_cases h : r ∈ Sk k
      · rw [if_pos h]; have := hmem.mp h; unfold U Tc; rw [if_pos (by omega)]
      · rw [if_neg h]; have : r % 2 ≠ 1 := fun h' => h (hmem.mpr h'); unfold D Tc
        rw [if_neg (by omega)]; omega
    -- the successor representative agrees with Tc x mod 2^(k-1)
    have hy : rhat k s ≡ Tc x [MOD 2 ^ (k - 1)] := by
      have h1 : rhat k s ≡ s [MOD 2 ^ (k - 1)] :=
        Nat.ModEq.of_dvd (pow_dvd_pow 2 (Nat.sub_le k 1)) (rhat_modEq k s)
      have h2 : s ≡ Tc x [MOD 2 ^ (k - 1)] := by
        have hdvd : 2 ^ (k - 1) ∣ 2 ^ k := pow_dvd_pow 2 (Nat.sub_le k 1)
        rcases he with h | h
        · rw [h, hg]; exact Nat.ModEq.of_dvd hdvd (Nat.mod_modEq _ _)
        · rw [h, hg]
          have e1 : (Tc x % 2 ^ k + 2 ^ (k - 1)) % 2 ^ k ≡ Tc x % 2 ^ k + 2 ^ (k - 1) [MOD 2 ^ (k - 1)] :=
            Nat.ModEq.of_dvd hdvd (Nat.mod_modEq _ _)
          have e2 : Tc x % 2 ^ k + 2 ^ (k - 1) ≡ Tc x % 2 ^ k [MOD 2 ^ (k - 1)] := by
            unfold Nat.ModEq; exact Nat.add_mod_right _ _
          exact e1.trans (e2.trans (Nat.ModEq.of_dvd hdvd (Nat.mod_modEq _ _)))
      exact h1.trans h2
    obtain ⟨j, hjk, hCj⟩ := cmin_attained k x k
    have hj0 : j ≠ 0 := by
      intro h0; subst h0
      have : C k r = 2 ^ k := by
        show cmin k x k = 2 ^ k
        rw [hCj]; simp [E, A]
      omega
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hA : A i (rhat k s) = A i (Tc x) := A_congr_le (by omega) hy
    have hnum : (if r ∈ Sk k then 3 else 1) = 3 ^ (x % 2) := by
      by_cases h : r ∈ Sk k
      · rw [if_pos h, hpx, hmem.mp h]; norm_num
      · rw [if_neg h, hpx]; have : r % 2 = 0 := by have := hmem.not.mp h; omega
        rw [this]; norm_num
    have hkey : 3 ^ (x % 2) * E k i (rhat k s) = 2 * E k (i + 1) x := by
      unfold E
      rw [A_succ, hA, pow_add, show k - i = (k - (i + 1)) + 1 by omega, pow_succ]
      ring
    rw [hnum]
    calc 3 ^ (x % 2) * C k s ≤ 3 ^ (x % 2) * E k i (rhat k s) :=
          Nat.mul_le_mul_left _ (cmin_le k (rhat k s) k i (by omega))
      _ = 2 * E k (i + 1) x := hkey
      _ = 2 * C k r := by rw [← hCj]; rfl
  · have hC : C k r = 2 ^ k := le_antisymm (C_le k r) (not_lt.mp hF)
    have hnot : r ∉ Sk k := by
      simp only [Sk, Finset.mem_filter, not_and, not_lt]; intro _ _; omega
    rw [if_neg hnot, one_mul, hC]
    have := C_le k s
    omega

lemma card_filter_range_succ (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    ((Finset.range (n + 1)).filter p).card = ((Finset.range n).filter p).card + if p n then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]

/-- **`S_k` is uniformly descending** -/
theorem Sk_UD (k : ℕ) (hk : 1 ≤ k) : UD k (Sk k) := by
  intro ℓ w hℓ hw hcyc hedge
  have key : ∀ n ≤ ℓ, 3 ^ ((Finset.range n).filter (fun i => w i ∈ Sk k)).card * C k (w n) ≤
      2 ^ n * C k (w 0) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := edge_ineq k hk (w n) (w (n + 1)) (hw n (by omega)) (hedge n (by omega))
      rw [card_filter_range_succ, pow_add, pow_succ]
      by_cases hm : w n ∈ Sk k
      · rw [if_pos hm] at h2 ⊢
        calc 3 ^ ((Finset.range n).filter (fun i => w i ∈ Sk k)).card * 3 ^ 1 * C k (w (n + 1))
            = 3 ^ ((Finset.range n).filter (fun i => w i ∈ Sk k)).card * (3 * C k (w (n + 1))) := by ring
          _ ≤ 3 ^ ((Finset.range n).filter (fun i => w i ∈ Sk k)).card * (2 * C k (w n)) :=
            Nat.mul_le_mul_left _ h2
          _ = 2 * (3 ^ ((Finset.range n).filter (fun i => w i ∈ Sk k)).card * C k (w n)) := by ring
          _ ≤ 2 * (2 ^ n * C k (w 0)) := Nat.mul_le_mul_left _ h1
          _ = 2 ^ n * 2 * C k (w 0) := by ring
      · rw [if_neg hm] at h2 ⊢
        calc 3 ^ ((Finset.range n).filter (fun i => w i ∈ Sk k)).card * 3 ^ 0 * C k (w (n + 1))
            = 3 ^ ((Finset.range n).filter (fun i => w i ∈ Sk k)).card * (1 * C k (w (n + 1))) := by ring
          _ ≤ 3 ^ ((Finset.range n).filter (fun i => w i ∈ Sk k)).card * (2 * C k (w n)) :=
            Nat.mul_le_mul_left _ h2
          _ = 2 * (3 ^ ((Finset.range n).filter (fun i => w i ∈ Sk k)).card * C k (w n)) := by ring
          _ ≤ 2 * (2 ^ n * C k (w 0)) := Nat.mul_le_mul_left _ h1
          _ = 2 ^ n * 2 * C k (w 0) := by ring
  have h := key ℓ le_rfl
  rw [hcyc] at h
  have hle := Nat.le_of_mul_le_mul_right h (cmin_pos _ _ _)
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have h2 : 2 ∣ 3 ^ ((Finset.range ℓ).filter (fun i => w i ∈ Sk k)).card := by
      rw [heq]; exact dvd_pow_self 2 (by omega)
    have : ¬ 2 ∣ 3 ^ ((Finset.range ℓ).filter (fun i => w i ∈ Sk k)).card := by
      rw [Nat.two_dvd_ne_zero]; exact Nat.odd_iff.mp (Odd.pow (by decide))
    exact this h2

/-! ## Counting `F_k` -/

theorem diffCount_Sk (k : ℕ) :
    (diffCount k (Sk k) : ℝ) * Real.sqrt 2 ^ k ≤ (1 + Real.sqrt 3) ^ k := by
  have hsub : (Finset.range (2 ^ k)).filter (fun r => ¬ (r ∈ Sk k ↔ r % 2 = 1)) ⊆
      (Finset.range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ A k r) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    obtain ⟨hr, hne⟩ := hr
    refine ⟨hr, ?_⟩
    have hC : 2 ^ k ≤ C k r := by
      by_contra h
      apply hne
      simp only [Sk, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro h'; exact h'.2.1
      · intro h'; exact ⟨hr, h', by omega⟩
    have := cmin_le k (rhat k r) k k le_rfl
    have hA : A k (rhat k r) = A k r := A_congr k (rhat_modEq k r)
    unfold E at this
    rw [hA, Nat.sub_self, pow_zero, mul_one] at this
    exact le_trans hC this
  have h1 : (diffCount k (Sk k) : ℝ) ≤ ((Finset.range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ A k r)).card := by
    exact_mod_cast Finset.card_le_card hsub
  have h2 := count_le k k (fun r => 2 ^ k ≤ 3 ^ A k r) (fun r h => h)
  calc (diffCount k (Sk k) : ℝ) * Real.sqrt 2 ^ k
      ≤ ((Finset.range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ A k r)).card * Real.sqrt 2 ^ k :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ (1 + Real.sqrt 3) ^ k := h2

/-- the rate `ρ = (1 + √3)/(2√2) = 0.96593 < 1` -/
noncomputable def ρ : ℝ := (1 + Real.sqrt 3) / (2 * Real.sqrt 2)

lemma ρ_nonneg : 0 ≤ ρ := by unfold ρ; positivity

lemma ρ_lt_one : ρ < 1 := by
  unfold ρ
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_one (by positivity)]
  have hs3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h3 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq : (1 + Real.sqrt 3) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

/-- **`δ_k ≤ ((1 + √3)/(2√2))^k`** for `k ≥ 1` (removals only: `S_k ⊆ 2ℕ − 1`) -/
theorem δ_le (k : ℕ) (hk : 1 ≤ k) : δ k ≤ ρ ^ k := by
  have hmem : (diffCount k (Sk k) : ℝ) / 2 ^ k ∈
      {d : ℝ | ∃ S : Finset ℕ, S ⊆ Finset.range (2 ^ k) ∧ UD k S ∧ d = diffCount k S / 2 ^ k} :=
    ⟨Sk k, Sk_subset k, Sk_UD k hk, rfl⟩
  have hbdd : BddBelow {d : ℝ | ∃ S : Finset ℕ, S ⊆ Finset.range (2 ^ k) ∧ UD k S ∧ d = diffCount k S / 2 ^ k} :=
    ⟨0, by rintro d ⟨S, _, _, rfl⟩; positivity⟩
  refine le_trans (csInf_le hbdd hmem) ?_
  have h := diffCount_Sk k
  unfold ρ
  rw [div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (diffCount k (Sk k) : ℝ) * (2 ^ k * Real.sqrt 2 ^ k)
      = ((diffCount k (Sk k) : ℝ) * Real.sqrt 2 ^ k) * 2 ^ k := by ring
    _ ≤ (1 + Real.sqrt 3) ^ k * 2 ^ k := mul_le_mul_of_nonneg_right h (by positivity)

lemma δ_nonneg (k : ℕ) (hk : 1 ≤ k) : 0 ≤ δ k := by
  unfold δ
  apply le_csInf
  · exact ⟨(diffCount k (Sk k) : ℝ) / 2 ^ k, Sk k, Sk_subset k, Sk_UD k hk, rfl⟩
  · rintro d ⟨S, _, _, rfl⟩
    positivity

/-- **Question 7.12, first half: `δ_k → 0`** -/
theorem δ_tendsto : Tendsto δ atTop (𝓝 0) := by
  have hρ := tendsto_pow_atTop_nhds_zero_of_lt_one ρ_nonneg ρ_lt_one
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hρ
  · filter_upwards [eventually_ge_atTop 1] with k hk using δ_nonneg k hk
  · filter_upwards [eventually_ge_atTop 1] with k hk using δ_le k hk

end Q291
