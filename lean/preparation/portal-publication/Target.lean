import Mathlib

open scoped Topology

def VasilyevQuestion712.modulus (k : ℕ) : ℕ := 2 ^ k

/-- Use the positive representative in `[1, 2^k]`, as in Definition 5.3. -/
def VasilyevQuestion712.positiveRepresentative (k : ℕ)
    (r : Fin (VasilyevQuestion712.modulus k)) : ℕ :=
  if r.val = 0 then VasilyevQuestion712.modulus k else r.val

/-- The residue after one step from the positive representative. -/
def VasilyevQuestion712.baseSuccessor (k : ℕ)
    (upResidues : Finset (Fin (VasilyevQuestion712.modulus k)))
    (r : Fin (VasilyevQuestion712.modulus k)) : ℕ :=
  let x := VasilyevQuestion712.positiveRepresentative k r
  (if r ∈ upResidues then (3 * x + 1) / 2 else (x + 1) / 2) %
    VasilyevQuestion712.modulus k

/-- The two edges of the residue graph for each starting residue. -/
def VasilyevQuestion712.residueEdge (k : ℕ)
    (upResidues : Finset (Fin (VasilyevQuestion712.modulus k)))
    (r s : Fin (VasilyevQuestion712.modulus k)) : Prop :=
  let m := VasilyevQuestion712.modulus k
  let g := VasilyevQuestion712.baseSuccessor k upResidues r
  s.val = g ∨ s.val = (g + m / 2) % m

/-- Each nonempty simple directed cycle satisfies the strict inequality of Definition 5.10. -/
def VasilyevQuestion712.uniformlyDescending (k : ℕ)
    (upResidues : Finset (Fin (VasilyevQuestion712.modulus k))) : Prop :=
  ∀ (length : ℕ) (vertex : ℕ → Fin (VasilyevQuestion712.modulus k)),
    0 < length → vertex length = vertex 0 →
    (∀ i j : ℕ, i < length → j < length → vertex i = vertex j → i = j) →
    (∀ i : ℕ, i < length →
      VasilyevQuestion712.residueEdge k upResidues (vertex i) (vertex (i + 1))) →
    let upCount := ((Finset.range length).filter fun i => vertex i ∈ upResidues).card
    (3 : ℕ) ^ upCount < (2 : ℕ) ^ length

/-- The cardinality of the symmetric difference with the odd residues. -/
def VasilyevQuestion712.modificationCount (k : ℕ)
    (upResidues : Finset (Fin (VasilyevQuestion712.modulus k))) : ℕ :=
  ((Finset.univ : Finset (Fin (VasilyevQuestion712.modulus k))).filter fun r =>
    (r ∈ upResidues ∧ r.val % 2 ≠ 1) ∨ (r ∉ upResidues ∧ r.val % 2 = 1)).card

/-- The set of feasible counts has a minimum, since the empty up-residue set is feasible. -/
noncomputable def VasilyevQuestion712.minimumModificationCount (k : ℕ) : ℕ :=
  sInf { count : ℕ |
    ∃ upResidues : Finset (Fin (VasilyevQuestion712.modulus k)),
      VasilyevQuestion712.uniformlyDescending k upResidues ∧
        count = VasilyevQuestion712.modificationCount k upResidues }

/-- The minimum count normalized by the total number of residue classes. -/
noncomputable def VasilyevQuestion712.minimumModificationDensity (k : ℕ) : ℝ :=
  (VasilyevQuestion712.minimumModificationCount k : ℝ) /
    (VasilyevQuestion712.modulus k : ℝ)

/-- The first question of Vasilyev's Question 7.12, with positive exponents indexed by `n + 1`. -/
def wishpool_target_prop : Prop :=
  Filter.Tendsto (fun n : ℕ => VasilyevQuestion712.minimumModificationDensity (n + 1))
    Filter.atTop (𝓝 (0 : ℝ))
