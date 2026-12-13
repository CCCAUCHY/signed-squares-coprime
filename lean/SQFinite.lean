import SQResidues
import Mathlib.Data.Finset.Prod
namespace SignedSquares
open Finset

variable {N j : ℕ} {s : Word}

lemma square_bound {u : Term} (p : 0<value u) (b : value u≤N) : u.1≤N := by
  unfold value at p b
  split at p <;> rename_i h
  · rw [ite_eq_left h] at b
    by_contra bad
    have l : (N:ℤ)<u.1 := by omega
    nlinarith only [b,l,show (0:ℤ)≤N by omega]
  · nlinarith only [p]

lemma positive_bound (h : s ∈ Representations N j) (pos : ∀ a ∈ s, 0<value a) :
    ∀ a ∈ s, a.1≤N := by
  intro a ha
  apply square_bound (pos a ha)
  have e := h.2.2.2.1
  rw [← e,← sum_erase_add s value ha]
  exact le_add_of_nonneg_left (sum_nonneg (fun b hb =>
    (pos b (mem_of_mem_erase hb)).le))

lemma difference_bound {a b : ℕ} (hp : 0<N)
    (e : (a:ℤ)^2-(b:ℤ)^2=N) : a≤N ∧ b≤N := by
  have gt : (b:ℤ)<a := by
    by_contra bad
    nlinarith only [e,show (0:ℤ)<N by omega,
      mul_nonneg (show (0:ℤ)≤(b:ℤ)-a by omega) (show (0:ℤ)≤(b:ℤ)+a by omega)]
  have le : (a:ℤ)+b≤N := by
    nlinarith only [e,mul_nonneg (show (0:ℤ)≤(a:ℤ)-b-1 by omega)
      (show (0:ℤ)≤(a:ℤ)+b by omega)]
  omega

lemma two_bound (pos : 0<N) (m : s ∈ Representations N 2) :
    ∀ u ∈ s, u.1≤N := by
  obtain ⟨card,_,_,eq,_⟩ := m
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp card
  rw [sum_pair ne] at eq
  have limits : a.1≤N ∧ b.1≤N := by
    unfold value at eq
    split at eq <;> split at eq
    · have h : (0:ℤ)<N := by omega
      constructor
      · by_contra bad
        nlinarith only [eq,show (N:ℤ)<a.1 by omega,h,sq_nonneg (b.1:ℤ)]
      · by_contra bad
        nlinarith only [eq,show (N:ℤ)<b.1 by omega,h,sq_nonneg (a.1:ℤ)]
    · exact difference_bound pos (by linarith)
    · exact (difference_bound (a:=b.1) (b:=a.1) pos (by linarith)).symm
    · exfalso
      nlinarith only [eq,show (0:ℤ)<N by omega,sq_nonneg (a.1:ℤ),sq_nonneg (b.1:ℤ)]
  simpa [forall_mem_insert] using limits

theorem bounded_of_not_allowed (pos : 0<N) (bad : ¬Allowed N j)
    (m : s ∈ Representations N j) : ∀ u ∈ s, u.1≤N := by
  unfold Allowed at bad
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · have e := card_eq_zero.mp m.1
    simp [e]
  · obtain ⟨a,rfl⟩ := card_eq_one.mp m.1
    have e := m.2.2.2.1
    rw [sum_singleton] at e
    apply positive_bound m
    simpa using (show 0<value a by omega)
  · exact two_bound pos m
  · exact positive_bound m (positive_three pos m (by omega))
  · exact positive_bound m (positive_four pos m (by omega))

theorem finite_of_not_allowed (N j : ℕ) (pos : 0<N) (bad : ¬Allowed N j) :
    (Representations N j).Finite := by
  let pool : Word := (range (N+1)) ×ˢ (univ : Finset Bool)
  apply pool.powerset.finite_toSet.subset
  intro s hs
  apply mem_powerset.mpr
  intro u hu
  have b := bounded_of_not_allowed pos bad hs u hu
  exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_univ _⟩

theorem no_four_four : Representations 4 4 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro s m
  have all := positive_four (by decide : 0<4) m (by decide)
  obtain ⟨card,_,sep,eq,_⟩ := m
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := card_eq_four.mp card
  rw [sum_insert (by simp [ab,ac,ad]),sum_insert (by simp [bc,bd]),sum_pair cd] at eq
  have ne := (sep a (by simp) b (by simp) ab).1
  have val1 (x : Term) (e : value x=1) : x.1=1 := by
    unfold value at e
    split at e
    · by_contra bad
      have : (x.1:ℤ)=0 ∨ 2≤(x.1:ℤ) := by omega
      rcases this with t|t <;> nlinarith
    · nlinarith
  have pa := all a (by simp)
  have pb := all b (by simp)
  have pc := all c (by simp)
  have pd := all d (by simp)
  exact ne ((val1 a (by omega)).trans (val1 b (by omega)).symm)

end SignedSquares
