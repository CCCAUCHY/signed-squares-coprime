import SQDefs
namespace SignedSquares
open Finset

variable {s : Word} {N j : ℕ}

private lemma odd_value (u : Term) (a : u.1%2=1) :
    (u.1:ℤ)^2=value u ∧ value u%8=1 ∨ value u<0 ∧ value u%8=7 := by
  have q := odd_sq a
  have p : 1≤(u.1:ℤ)^2 := by nlinarith only [show 1≤(u.1:ℤ) by omega]
  unfold value
  split <;> omega

private lemma odd_or (sep : Separate s) {x y : Term}
    (hx : x ∈ s) (hy : y ∈ s) (ne : x≠y) :
    value x%2=1 ∨ value y%2=1 := by
  have f (u : Term) (h : value u%2≠1) : 2 ∣ u.1 := by
    by_contra b
    have p := odd_value u (by omega)
    omega
  by_cases h : value x%2=1
  · exact .inl h
  right
  by_contra h'
  have d := Nat.dvd_gcd (f x h) (f y h')
  rw [show Nat.gcd x.1 y.1=1 from (sep _ hx _ hy ne).2] at d
  omega

private lemma signed_residue (u : Term) (h : value u%2=1) :
    (0<value u ∧ value u%8=1) ∨ (value u<0 ∧ value u%8=7) := by
  have odd : u.1%2=1 := by
    by_contra b
    have e := even_sq (show u.1%2=0 by omega)
    unfold value at h
    split at h <;> omega
  have p := odd_value u odd
  have := sq_nonneg (u.1:ℤ)
  omega

private lemma residue_three {a b c : ℤ} (pos : 0<a+b+c)
    (bad : (a+b+c)%8=3 ∨ (a+b+c)%8=5)
    (x : 0<a ∧ a%8=1 ∨ a<0 ∧ a%8=7)
    (y : 0<b ∧ b%8=1 ∨ b<0 ∧ b%8=7)
    (z : 0<c ∧ c%8=1 ∨ c<0 ∧ c%8=7) :
    0<a ∧ 0<b ∧ 0<c := by
  rcases x with x|x <;> rcases y with y|y <;> rcases z with z|z <;> omega

private lemma residue_four {a b c d : ℤ} (pos : 0<a+b+c+d)
    (bad : (a+b+c+d)%8=4)
    (x : 0<a ∧ a%8=1 ∨ a<0 ∧ a%8=7)
    (y : 0<b ∧ b%8=1 ∨ b<0 ∧ b%8=7)
    (z : 0<c ∧ c%8=1 ∨ c<0 ∧ c%8=7)
    (w : 0<d ∧ d%8=1 ∨ d<0 ∧ d%8=7) :
    0<a ∧ 0<b ∧ 0<c ∧ 0<d := by
  rcases x with x|x <;> rcases y with y|y <;> rcases z with z|z <;>
    rcases w with w|w <;> omega

theorem positive_three (pos : 0<N) (m : s ∈ Representations N 3)
    (bad : (N:ℤ)%8=3 ∨ (N:ℤ)%8=5) : ∀ u ∈ s, 0<value u := by
  obtain ⟨card,_,sep,eq,_⟩ := m
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp card
  rw [sum_insert (by simp [ab,ac]),sum_pair bc,← add_assoc] at eq
  have ha : a ∈ ({a,b,c} : Word) := by simp
  have hb : b ∈ ({a,b,c} : Word) := by simp
  have hc : c ∈ ({a,b,c} : Word) := by simp
  have pair1 := odd_or sep ha hb ab
  have pair2 := odd_or sep ha hc ac
  have pair3 := odd_or sep hb hc bc
  have e := residue_three (a:=value a) (b:=value b) (c:=value c)
    (by omega) (by rw [eq]; exact bad)
    (signed_residue _ (by omega)) (signed_residue _ (by omega)) (signed_residue _ (by omega))
  simpa [forall_mem_insert] using e

theorem positive_four (pos : 0<N) (m : s ∈ Representations N 4)
    (bad : (N:ℤ)%8=4) : ∀ u ∈ s, 0<value u := by
  obtain ⟨card,_,sep,eq,_⟩ := m
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := card_eq_four.mp card
  rw [sum_insert (by simp [ab,ac,ad]),sum_insert (by simp [bc,bd]),
      sum_pair cd,← add_assoc,← add_assoc] at eq
  have ha : a ∈ ({a,b,c,d} : Word) := by simp
  have hb : b ∈ ({a,b,c,d} : Word) := by simp
  have hc : c ∈ ({a,b,c,d} : Word) := by simp
  have hd : d ∈ ({a,b,c,d} : Word) := by simp
  have p1 := odd_or sep ha hb ab
  have p2 := odd_or sep ha hc ac
  have p3 := odd_or sep ha hd ad
  have p4 := odd_or sep hb hc bc
  have p5 := odd_or sep hb hd bd
  have p6 := odd_or sep hc hd cd
  have e := residue_four (a:=value a) (b:=value b) (c:=value c) (d:=value d)
    (by omega) (by rw [eq]; exact bad)
    (signed_residue _ (by omega)) (signed_residue _ (by omega))
    (signed_residue _ (by omega)) (signed_residue _ (by omega))
  simpa [forall_mem_insert] using e

end SignedSquares
