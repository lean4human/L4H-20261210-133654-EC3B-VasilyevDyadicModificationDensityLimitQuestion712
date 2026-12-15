import Mathlib

/-!
# Q291 base: the ordinary Collatz map, Terras congruence, and the binomial weight identity
-/

namespace Q291

/-- the up step `⌈3x/2⌉` -/
def U (x : ℕ) : ℕ := (3 * x + 1) / 2

/-- the down step `⌈x/2⌉` -/
def D (x : ℕ) : ℕ := (x + 1) / 2

/-- the ordinary (shortcut) Collatz map -/
def Tc (x : ℕ) : ℕ := if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

/-- `A j x`: the number of odd terms among `x, Tc x, …, Tc^(j-1) x` -/
def A : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, x => x % 2 + A j (Tc x)

lemma A_zero (x : ℕ) : A 0 x = 0 := rfl

lemma A_succ (j x : ℕ) : A (j + 1) x = x % 2 + A j (Tc x) := rfl

lemma A_le (j x : ℕ) : A j x ≤ j := by
  induction j generalizing x with
  | zero => simp [A]
  | succ j ih => rw [A_succ]; have := ih (Tc x); omega

lemma two_mul_Tc (x : ℕ) : 2 * Tc x = if x % 2 = 1 then 3 * x + 1 else x := by
  unfold Tc; split_ifs <;> omega

/-- Terras: `Tc` maps residues mod `2^(j+1)` to residues mod `2^j` -/
lemma Tc_modEq {j x y : ℕ} (h : x ≡ y [MOD 2 ^ (j + 1)]) : Tc x ≡ Tc y [MOD 2 ^ j] := by
  have hp : x % 2 = y % 2 := by
    have := Nat.ModEq.of_dvd (show 2 ∣ 2 ^ (j + 1) from dvd_pow_self 2 (by omega)) h
    exact this
  apply Nat.ModEq.mul_left_cancel' (c := 2) (by norm_num)
  rw [← pow_succ']
  rw [two_mul_Tc, two_mul_Tc, hp]
  split_ifs
  · exact Nat.ModEq.add_right 1 (Nat.ModEq.mul_left 3 h)
  · exact h

/-- Terras: the first `j` parities depend only on `x mod 2^j` -/
lemma A_congr : ∀ (j : ℕ) {x y : ℕ}, x ≡ y [MOD 2 ^ j] → A j x = A j y := by
  intro j
  induction j with
  | zero => intro x y _; rfl
  | succ j ih =>
    intro x y h
    have hp : x % 2 = y % 2 :=
      Nat.ModEq.of_dvd (show 2 ∣ 2 ^ (j + 1) from dvd_pow_self 2 (by omega)) h
    rw [A_succ, A_succ, hp, ih (Tc_modEq h)]

lemma A_congr_le {j k x y : ℕ} (hjk : j ≤ k) (h : x ≡ y [MOD 2 ^ k]) : A j x = A j y :=
  A_congr j (Nat.ModEq.of_dvd (pow_dvd_pow 2 hjk) h)

lemma sum_range_two_mul {β : Type*} [AddCommMonoid β] (f : ℕ → β) (n : ℕ) :
    ∑ r ∈ Finset.range (2 * n), f r = ∑ s ∈ Finset.range n, (f (2 * s) + f (2 * s + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]

/-- `s ↦ (3s + 2) mod 2^k` permutes `[0, 2^k)` -/
lemma sum_affine {β : Type*} [AddCommMonoid β] (k : ℕ) (f : ℕ → β) :
    ∑ s ∈ Finset.range (2 ^ k), f ((3 * s + 2) % 2 ^ k) = ∑ t ∈ Finset.range (2 ^ k), f t := by
  have hcop : Nat.Coprime (2 ^ k) 3 := Nat.Coprime.pow_left _ (by norm_num)
  have hinj : Set.InjOn (fun s => (3 * s + 2) % 2 ^ k) (Finset.range (2 ^ k)) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have h1 : 3 * a + 2 ≡ 3 * b + 2 [MOD 2 ^ k] := hab
    have h2 : 3 * a ≡ 3 * b [MOD 2 ^ k] := Nat.ModEq.add_right_cancel' 2 h1
    have h3 : a ≡ b [MOD 2 ^ k] := Nat.ModEq.cancel_left_of_coprime (by simpa [Nat.gcd_comm] using hcop) h2
    unfold Nat.ModEq at h3
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h3
  have himg : (Finset.range (2 ^ k)).image (fun s => (3 * s + 2) % 2 ^ k) = Finset.range (2 ^ k) := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      simp only [Finset.mem_image] at ht
      obtain ⟨s, _, rfl⟩ := ht
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
    · rw [Finset.card_image_of_injOn hinj]
  rw [← Finset.sum_image (f := f) (fun a ha b hb hab => hinj ha hb hab), himg]

/-- the binomial weight identity `∑_{r < 2^k} z^(A k r) = (1+z)^k` -/
theorem sum_pow_A (z : ℝ) : ∀ k : ℕ, ∑ r ∈ Finset.range (2 ^ k), z ^ A k r = (1 + z) ^ k := by
  intro k
  induction k with
  | zero => simp [A]
  | succ k ih =>
    rw [pow_succ', sum_range_two_mul]
    have he : ∀ s, z ^ A (k + 1) (2 * s) = z ^ A k s := by
      intro s
      rw [A_succ]
      have : Tc (2 * s) = s := by unfold Tc; split_ifs <;> omega
      rw [this, show 2 * s % 2 = 0 by omega, zero_add]
    have ho : ∀ s, z ^ A (k + 1) (2 * s + 1) = z * z ^ A k ((3 * s + 2) % 2 ^ k) := by
      intro s
      rw [A_succ]
      have : Tc (2 * s + 1) = 3 * s + 2 := by unfold Tc; split_ifs <;> omega
      rw [this, show (2 * s + 1) % 2 = 1 by omega, pow_add, pow_one,
        A_congr k (Nat.mod_modEq (3 * s + 2) (2 ^ k)).symm]
    simp only [he, ho, Finset.sum_add_distrib, ← Finset.mul_sum, sum_affine k (fun t => z ^ A k t), ih]
    ring

/-- residues whose `k` first parities have `3^a ≥ c · 2^k / ...`: the square-root count -/
theorem count_le (k e : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ r, P r → 2 ^ e ≤ 3 ^ A k r) :
    ((Finset.range (2 ^ k)).filter P).card * Real.sqrt 2 ^ e ≤ (1 + Real.sqrt 3) ^ k := by
  rw [← sum_pow_A (Real.sqrt 3) k]
  have h3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  calc ((Finset.range (2 ^ k)).filter P).card * Real.sqrt 2 ^ e
      = ∑ r ∈ (Finset.range (2 ^ k)).filter P, Real.sqrt 2 ^ e := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ (Finset.range (2 ^ k)).filter P, Real.sqrt 3 ^ A k r := by
        apply Finset.sum_le_sum
        intro r hr
        have hr' := hP r (Finset.mem_filter.mp hr).2
        have hsq : (Real.sqrt 2 ^ e) ^ 2 ≤ (Real.sqrt 3 ^ A k r) ^ 2 := by
          rw [← pow_mul, ← pow_mul, mul_comm e, mul_comm (A k r), pow_mul, pow_mul,
            Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
          exact_mod_cast hr'
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).mp hsq
    _ ≤ ∑ r ∈ Finset.range (2 ^ k), Real.sqrt 3 ^ A k r :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)

end Q291
