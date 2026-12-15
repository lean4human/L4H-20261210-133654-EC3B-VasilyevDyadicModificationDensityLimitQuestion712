import Target
import Q291.Delta

/-!
# Vasilyev's Question 7.12 (first half): `δ_k → 0`

Helpers: `Q291.Base` (Collatz step counts and the Terras identity `Σ_{r<2^k} z^{A k r} = (1+z)^k`) and
`Q291.Delta` (the residue graph, the stopping-time removal sets `S_k`, the future-minimum potential and
`Q291.Sk_UD`: every closed walk of the residue graph of `S_k` has `3^a < 2^ℓ`; `Q291.diffCount_Sk`:
`#(S_k △ odd residues) · √2^k ≤ (1 + √3)^k`).

Closed walks contain the simple cycles of the target's `uniformlyDescending`, so `S_k` is feasible, and the
minimum density is at most `((1 + √3)/(2√2))^k = 0.96593^k → 0`.
The construction of `S_k` and its potential are due to Mira-Cult/math (public note, 23 Nov 2026).
-/

namespace Q291L4H

open Filter Topology Q291

/-- `S_k` as a set of residues in `Fin (2^k)` -/
def SkFin (k : ℕ) : Finset (Fin (VasilyevQuestion712.modulus k)) :=
  Finset.univ.filter (fun r => r.val ∈ Sk k)

lemma mem_SkFin (k : ℕ) (r : Fin (VasilyevQuestion712.modulus k)) : r ∈ SkFin k ↔ r.val ∈ Sk k := by
  simp [SkFin]

lemma successor_eq (k : ℕ) (r : Fin (VasilyevQuestion712.modulus k)) :
    VasilyevQuestion712.baseSuccessor k (SkFin k) r = g k (Sk k) r.val := by
  simp only [VasilyevQuestion712.baseSuccessor, VasilyevQuestion712.positiveRepresentative,
    VasilyevQuestion712.modulus, g, rhat, U, D]
  congr 1
  exact if_congr (mem_SkFin k r) rfl rfl

lemma edge_of (k : ℕ) (hk : 1 ≤ k) (r s : Fin (VasilyevQuestion712.modulus k))
    (h : VasilyevQuestion712.residueEdge k (SkFin k) r s) : Edge k (Sk k) r.val s.val := by
  unfold VasilyevQuestion712.residueEdge at h
  simp only [successor_eq] at h
  have hm : VasilyevQuestion712.modulus k / 2 = 2 ^ (k - 1) := by
    unfold VasilyevQuestion712.modulus
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp [pow_succ]
  rw [hm] at h
  unfold Edge
  simpa [VasilyevQuestion712.modulus] using h

/-- `S_k` is uniformly descending in Lean4Human's (simple-cycle) sense -/
theorem SkFin_UD (k : ℕ) (hk : 1 ≤ k) : VasilyevQuestion712.uniformlyDescending k (SkFin k) := by
  intro ℓ v hℓ hcyc _ hedge
  have h := Sk_UD k hk ℓ (fun i => (v i).val) hℓ (fun i _ => (v i).isLt) (by simp [hcyc])
    (fun i hi => edge_of k hk _ _ (hedge i hi))
  simpa [mem_SkFin] using h

lemma count_eq (k : ℕ) : VasilyevQuestion712.modificationCount k (SkFin k) = diffCount k (Sk k) := by
  unfold VasilyevQuestion712.modificationCount diffCount
  rw [Finset.card_filter, Finset.card_filter]
  have := Fin.sum_univ_eq_sum_range
    (fun r => if ¬ (r ∈ Sk k ↔ r % 2 = 1) then 1 else 0) (2 ^ k)
  rw [← this]
  apply Finset.sum_congr rfl
  intro r _
  simp only [mem_SkFin]
  by_cases h1 : r.val ∈ Sk k <;> by_cases h2 : r.val % 2 = 1 <;> simp [h1, h2]

lemma density_le (k : ℕ) (hk : 1 ≤ k) : VasilyevQuestion712.minimumModificationDensity k ≤ ρ ^ k := by
  unfold VasilyevQuestion712.minimumModificationDensity
  have hle : VasilyevQuestion712.minimumModificationCount k ≤ diffCount k (Sk k) := by
    unfold VasilyevQuestion712.minimumModificationCount
    exact Nat.sInf_le ⟨SkFin k, SkFin_UD k hk, (count_eq k).symm⟩
  have h := diffCount_Sk k
  have hpos : (0 : ℝ) < (VasilyevQuestion712.modulus k : ℝ) := by
    unfold VasilyevQuestion712.modulus; positivity
  calc (VasilyevQuestion712.minimumModificationCount k : ℝ) / (VasilyevQuestion712.modulus k : ℝ)
      ≤ (diffCount k (Sk k) : ℝ) / 2 ^ k := by
        unfold VasilyevQuestion712.modulus
        push_cast
        exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by positivity)
    _ ≤ ρ ^ k := by
        unfold ρ
        rw [div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        calc (diffCount k (Sk k) : ℝ) * (2 ^ k * Real.sqrt 2 ^ k)
            = ((diffCount k (Sk k) : ℝ) * Real.sqrt 2 ^ k) * 2 ^ k := by ring
          _ ≤ (1 + Real.sqrt 3) ^ k * 2 ^ k := mul_le_mul_of_nonneg_right h (by positivity)

/-- the target, proved inside the namespace -/
theorem target_proved : Tendsto (fun n : ℕ => VasilyevQuestion712.minimumModificationDensity (n + 1))
    atTop (𝓝 (0 : ℝ)) := by
  have hρ := tendsto_pow_atTop_nhds_zero_of_lt_one ρ_nonneg ρ_lt_one
  have hρ' : Tendsto (fun n : ℕ => ρ ^ (n + 1)) atTop (𝓝 0) :=
    hρ.comp (tendsto_add_atTop_nat 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hρ'
  · intro n
    unfold VasilyevQuestion712.minimumModificationDensity
    positivity
  · intro n
    exact density_le (n + 1) (by omega)

end Q291L4H
