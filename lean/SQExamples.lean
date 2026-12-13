import SignedSquares

namespace SignedSquares.Examples

/-- A bounded form for the sole purpose of checking concrete witnesses. -/
def Check (N j : ℕ) (s : Word) : Prop :=
  s.card=j ∧ (∀ u ∈ s, 0<u.1) ∧ Separate s ∧ (∑ u ∈ s, value u)=(N:ℤ) ∧
    ∀ t ∈ s.powerset, t=∅ ∨ (∑ u ∈ t, value u) ≠ 0

instance (N j : ℕ) (s : Word) : Decidable (Check N j s) := by
  unfold Check Separate
  infer_instance

theorem sound {N j : ℕ} {s : Word} (h : Check N j s) : s ∈ Representations N j := by
  obtain ⟨a,b,c,d,e⟩ := h
  exact ⟨a,b,c,d,fun t sub ne => (e t (Finset.mem_powerset.mpr sub)).resolve_left ne.ne_empty⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

theorem witness_1_3 :
    {(7,true),(11,true),(13,false)} ∈ Representations 1 3 :=
  sound (by decide +kernel)

theorem witness_2_3 :
    {(5,true),(11,true),(12,false)} ∈ Representations 2 3 :=
  sound (by decide +kernel)

theorem witness_7_3 :
    {(5,false),(7,false),(9,true)} ∈ Representations 7 3 :=
  sound (by decide +kernel)

theorem witness_3_4 :
    {(1,true),(5,true),(11,true),(12,false)} ∈ Representations 3 4 :=
  sound (by decide +kernel)

theorem witness_4_5 :
    {(1,true),(2,false),(5,false),(7,false),(9,true)} ∈ Representations 4 5 :=
  sound (by decide +kernel)

theorem witness_35_3 :
    {(1,true),(3,true),(5,true)} ∈ Representations 35 3 :=
  sound (by decide +kernel)

theorem witness_15_2 :
    {(1,false),(4,true)} ∈ Representations 15 2 :=
  sound (by decide +kernel)

theorem witness_4_3 :
    {(1,false),(2,false),(3,true)} ∈ Representations 4 3 :=
  sound (by decide +kernel)

theorem finite_nonempty :
    (Representations 35 3).Finite ∧ (Representations 35 3).Nonempty :=
  ⟨finite_of_not_allowed 35 3 (by decide) (by unfold Allowed; decide),⟨_,witness_35_3⟩⟩

theorem contrast_four :
    Representations 4 4=∅ ∧ (Representations 4 5).Infinite :=
  ⟨no_four_four,(classification 4 5 (by decide)).mpr (by decide)⟩

end SignedSquares.Examples
