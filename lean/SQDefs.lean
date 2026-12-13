import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.PrimeFin

namespace SignedSquares

/-- A root and a sign. The sign true means plus. -/
abbrev Term := ℕ × Bool
abbrev Word := Finset Term

def value (u : Term) : ℤ :=
  if u.2 then (u.1:ℤ)^2 else -(u.1:ℤ)^2

def Separate (s : Word) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → a.1 ≠ b.1 ∧ a.1.Coprime b.1

def Representations (N j : ℕ) : Set Word :=
  {s | s.card=j ∧ (∀ u ∈ s, 0<u.1) ∧ Separate s ∧
    (∑ u ∈ s, value u)=(N:ℤ) ∧
    ∀ t : Word, t ⊆ s → t.Nonempty → (∑ u ∈ t, value u) ≠ 0}

def Allowed (K : ℤ) (j : ℕ) : Prop :=
  5≤j ∨ (j=3 ∧ K%8≠3 ∧ K%8≠5) ∨ (j=4 ∧ K%8≠4)

def Clear (B x : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → 7≤p → p≤B → ¬p ∣ x

/-- Every nonempty proper part must stay far from zero. -/
def Distant (B : ℕ) (s : Word) : Prop :=
  ∀ t : Word, t ⊆ s →
    t=∅ ∨ t=s ∨ (B:ℤ)<∑ u ∈ t, value u ∨ (∑ u ∈ t, value u)< -(B:ℤ)

structure Strong (K : ℤ) (j B : ℕ) (s : Word) : Prop where
  card : s.card=j
  large : ∀ u ∈ s, B<u.1
  clear : ∀ u ∈ s, Clear B u.1
  sep : Separate s
  total : (∑ u ∈ s, value u)=K
  far : Distant B s

lemma separate_insert {u : Term} {s : Word} (h : Separate s)
    (link : ∀ v ∈ s, u.1≠v.1 ∧ u.1.Coprime v.1) : Separate (insert u s) := by
  intro a ha b hb ne
  rcases Finset.mem_insert.mp ha with rfl|hx <;> rcases Finset.mem_insert.mp hb with rfl|hy
  · exact False.elim (ne rfl)
  · exact link _ hy
  · exact ⟨(link _ hx).1.symm,(link _ hx).2.symm⟩
  · exact h a hx b hy ne

lemma odd_sq {z : ℕ} (e : z%2=1) : (z:ℤ)^2%8=1 := by
  have m : (z:ℤ)=2*(↑(z/2):ℤ)+1 := by omega
  let a : ℤ := ↑(z/2)
  change (z:ℤ)=2*a+1 at m
  rw [m]
  have b : a=2*(a/2) ∨ a=2*(a/2)+1 := by omega
  rcases b with b|b
  · rw [show (2*a+1)^2 = 8*(2*(a/2)^2+(a/2))+1 by
          conv => lhs; rw [b]
          ring]
    omega
  · rw [show (2*a+1)^2 = 8*(2*(a/2)^2+3*(a/2)+1)+1 by
          conv => lhs; rw [b]
          ring]
    omega

lemma even_sq {z : ℕ} (e : z%2=0) : (z:ℤ)^2%2=0 := by
  have h : (z:ℤ)=2*(↑(z/2):ℤ) := by omega
  rw [h,mul_pow]
  norm_num
  omega

end SignedSquares
