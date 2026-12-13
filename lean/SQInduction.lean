import SQThree

namespace SignedSquares
open Finset

theorem sign_step {K : ℤ} {j p : ℕ} (a : Allowed K (j+1)) (hj : 3≤j)
    (odd : p%2=1) : ∃ e : Bool, Allowed (K-value (p,e)) j := by
  have sq := odd_sq odd
  by_cases b : Allowed (K-(p:ℤ)^2) j
  · exact ⟨true,b⟩
  refine ⟨false,?_⟩
  change Allowed (K- -((p:ℤ)^2)) j
  unfold Allowed at *
  omega

lemma far_insert {B C : ℕ} {a : Term} {s : Word} (no : a ∉ s)
    (old : Distant C s) (allOld : Far B (∑ u ∈ s, value u))
    (big : Far B (value a))
    (mx : (B:ℤ)+value a≤C) (mn : (B:ℤ)-value a≤C) :
    Distant B (insert a s) := by
  have weak : B≤C := by omega
  intro t h
  rcases parts h with sub|⟨r,sub,rfl⟩
  · rcases old t sub with empty|rfl|hi|lo
    · exact .inl empty
    · exact .inr (.inr allOld)
    · exact .inr (.inr (.inl (by omega)))
    · exact .inr (.inr (.inr (by omega)))
  · have nr : a ∉ r := fun h => no (sub h)
    rcases old r sub with rfl|rfl|hi|lo
    · right; right; rw [sum_insert nr, sum_empty,add_zero]; exact big
    · exact .inr (.inl rfl)
    · right; right; left; rw [sum_insert nr]; omega
    · right; right; right; rw [sum_insert nr]; omega

theorem extend {K : ℤ} {j B p : ℕ} {e : Bool} {s : Word}
    (pr : p.Prime) (large : B+K.natAbs+7<p)
    (h : Strong (K-value (p,e)) j (B+p^2+p) s) :
    Strong K (j+1) B (insert (p,e) s) := by
  have no : (p,e) ∉ s := by
    intro mem
    have b : B+p^2+p<p := h.large _ mem
    omega
  have p2 : (B:ℤ)+K.natAbs+7 < (p:ℤ)^2 := by
    have u : (B:ℤ)+K.natAbs+7 < (p:ℤ) := by omega
    nlinarith only [u,show (2:ℤ)≤p by have := pr.two_le;omega]
  have choice : value (p,e)=(p:ℤ)^2 ∨ value (p,e)= -(p:ℤ)^2 := by cases e <;> simp [value]
  refine ⟨by rw [card_insert_of_notMem no,h.card],?_,?_,?_,?_,?_⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl|g
    · exact (show B<p by omega)
    · have := h.large u g
      omega
  · intro u hu q pq qlo qhi
    rcases mem_insert.mp hu with rfl|g
    · intro bad
      have eq := (pr.dvd_iff_eq pq.ne_one).mp (show q ∣ p from bad)
      omega
    · exact h.clear u g q pq qlo (by omega)
  · apply separate_insert h.sep
    intro v hv
    have := h.large v hv
    exact ⟨show p≠v.1 by omega,
      pr.coprime_iff_not_dvd.mpr (h.clear v hv p pr (by omega) (by omega))⟩
  · rw [sum_insert no,h.total]
    omega
  · apply far_insert no h.far
    · rw [h.total]; unfold Far; omega
    · unfold Far; omega
    · push_cast; omega
    · push_cast; omega

/-- Existence with an arbitrary lower bound and avoidance of all primes in [7,B]. -/
theorem strong_exists (j : ℕ) (K : ℤ) (B : ℕ) (a : Allowed K j) :
    ∃ s, Strong K j B s := by
  induction j generalizing K B with
  | zero => unfold Allowed at a; omega
  | succ j ih =>
    by_cases first : j=2
    · subst j
      apply base_three
      · unfold Allowed at a; omega
      · unfold Allowed at a; omega
    have hj : 3≤j := by unfold Allowed at a; omega
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (B+K.natAbs+8)
    have odd : p%2=1 := by
      rcases pr.eq_two_or_odd with u|u
      · omega
      · exact u
    obtain ⟨e,ok⟩ := sign_step a hj odd
    obtain ⟨s,hs⟩ := ih _ (B+p^2+p) ok
    exact ⟨_,extend pr (by omega) hs⟩

theorem infinite_of_allowed (N j : ℕ) (pos : 0<N) (ok : Allowed N j) :
    (Representations N j).Infinite := by
  intro fin
  have all := fin.biUnion (t:=fun s => (s : Set Term)) (fun s _ => s.finite_toSet)
  obtain ⟨B,hB⟩ := (all.image Prod.fst).bddAbove
  obtain ⟨s,h⟩ := strong_exists j N B ok
  have hs : s ∈ Representations N j := by
    refine ⟨h.card,fun u hu => Nat.lt_of_le_of_lt (Nat.zero_le _) (h.large u hu),h.sep,h.total,?_⟩
    intro t sub ne
    rcases h.far t sub with emp|rfl|hi|lo
    · exact False.elim (ne.ne_empty emp)
    · rw [h.total]; omega
    · omega
    · omega
  have nonempty : s.Nonempty := card_pos.mp (by rw [h.card]; unfold Allowed at ok; omega)
  obtain ⟨u,hu⟩ := nonempty
  have bound : u.1≤B := hB (Set.mem_image_of_mem Prod.fst
    (Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨hs,hu⟩⟩))
  exact (Nat.not_le.mpr (h.large u hu)) bound

end SignedSquares
