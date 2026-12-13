import SQInduction
import SQFinite

namespace SignedSquares

/-- The exact natural-residue classification of unordered, primitive,
    distinct-root, zero-subsums-free signed square representations. -/
theorem classification (N j : ℕ) (pos : 0<N) :
    (Representations N j).Infinite ↔
      5≤j ∨ (j=3 ∧ N%8≠3 ∧ N%8≠5) ∨ (j=4 ∧ N%8≠4) := by
  have h : Allowed N j ↔
      5≤j ∨ (j=3 ∧ N%8≠3 ∧ N%8≠5) ∨ (j=4 ∧ N%8≠4) := by
    unfold Allowed
    omega
  rw [←h]
  constructor
  · intro inf
    by_contra bad
    exact inf (finite_of_not_allowed N j pos bad)
  · exact infinite_of_allowed N j pos

theorem low_finite (N j : ℕ) (pos : 0<N) (low : j≤2) :
    (Representations N j).Finite :=
  finite_of_not_allowed N j pos (by unfold Allowed; omega)

/-- All object-level conditions, with positive roots and no order on the summands. -/
theorem raw (N j : ℕ) (pos : 0<N) :
    {s : Finset (ℕ × Bool) | s.card=j ∧
      (∀ u ∈ s, 0<u.1) ∧
      (∀ a ∈ s, ∀ b ∈ s, a≠b → a.1≠b.1 ∧ a.1.Coprime b.1) ∧
      (∑ u ∈ s, if u.2 then (u.1:ℤ)^2 else -(u.1:ℤ)^2)=(N:ℤ) ∧
      ∀ t : Finset (ℕ × Bool), t ⊆ s → t.Nonempty →
        (∑ u ∈ t, if u.2 then (u.1:ℤ)^2 else -(u.1:ℤ)^2) ≠ 0}.Infinite ↔
      5≤j ∨ (j=3 ∧ N%8≠3 ∧ N%8≠5) ∨ (j=4 ∧ N%8≠4) :=
  classification N j pos

end SignedSquares
