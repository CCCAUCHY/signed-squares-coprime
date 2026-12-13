import SQTriple

namespace SignedSquares
open Finset

lemma parts {t s : Word} {a : Term} (sub : t ⊆ insert a s) :
    t ⊆ s ∨ ∃ r : Word, r ⊆ s ∧ t=insert a r := by
  by_cases h : a ∈ t
  · exact .inr ⟨t.erase a,subset_insert_iff.mp sub,(insert_erase h).symm⟩
  left
  intro x hx
  rcases mem_insert.mp (sub hx) with rfl|u
  · exact False.elim (h hx)
  exact u

def Far (B : ℕ) (x : ℤ) : Prop := (B:ℤ)<x ∨ x< -(B:ℤ)

lemma far_three {a b c : Term} {B : ℕ}
    (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (ha : Far B (value a)) (hb : Far B (value b)) (hc : Far B (value c))
    (hab : Far B (value a+value b)) (hac : Far B (value a+value c))
    (hbc : Far B (value b+value c)) : Distant B {a,b,c} := by
  intro t sub
  have eight :
      t=∅ ∨ t={c} ∨ t={b} ∨ t={b,c} ∨ t={a} ∨ t={a,c} ∨ t={a,b} ∨ t={a,b,c} := by
    rcases parts sub with h|⟨s,h,rfl⟩ <;>
      rcases parts h with g|⟨v,g,rfl⟩ <;>
      rcases subset_singleton_iff.mp g with rfl|rfl <;> simp
  rcases eight with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inr (by rw [sum_singleton]; exact hc))
  · exact .inr (.inr (by rw [sum_singleton]; exact hb))
  · exact .inr (.inr (by rw [sum_pair bc]; exact hbc))
  · exact .inr (.inr (by rw [sum_singleton]; exact ha))
  · exact .inr (.inr (by rw [sum_pair ac]; exact hac))
  · exact .inr (.inr (by rw [sum_pair ab]; exact hab))
  · exact .inr (.inl rfl)

lemma from_triple {B x y z : ℕ} {R K : ℤ} (h : Triple B R x y z)
    (e : Bool) (eq : K=if e then R else -R) :
    ∃ s, Strong K 3 B s := by
  have hx := h.order
  have hy := h.gap
  have hz := h.big
  have he := h.eq
  let a : Term := (x,e)
  let b : Term := (y,!e)
  let c : Term := (z,!e)
  have ab : a≠b := fun w => by have t : x=y := congrArg Prod.fst w; omega
  have ac : a≠c := fun w => by have t : x=z := congrArg Prod.fst w; omega
  have bc : b≠c := fun w => by have t : y=z := congrArg Prod.fst w; omega
  have an : a ∉ ({b,c} : Word) := by simp [ab,ac]
  have bn : b ∉ ({c} : Word) := by simp [bc]
  have sc : Separate {c} := by
    intro u hu v hv ne
    exact False.elim (ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm))
  have sb : Separate {b,c} := by
    apply separate_insert sc
    intro v hv
    obtain rfl := mem_singleton.mp hv
    exact ⟨by change y≠z; omega,h.yz⟩
  have sep : Separate {a,b,c} := by
    apply separate_insert sb
    intro v hv
    rcases mem_insert.mp hv with rfl|g
    · exact ⟨by change x≠y; omega,h.xy⟩
    obtain rfl := mem_singleton.mp g
    exact ⟨by change x≠z; omega,h.xz⟩
  refine ⟨{a,b,c},?_,?_,?_,sep,?_,?_⟩
  · rw [card_insert_of_notMem an,card_insert_of_notMem bn,card_singleton]
  · intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl <;> dsimp [a,b,c] <;> omega
  · intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact h.xc
    · exact h.yc
    · exact h.zc
  · rw [sum_insert an,sum_pair bc]
    cases e <;> simp [a,b,c,value] at * <;> omega
  · have zz : (B:ℤ)+R.natAbs<(z:ℤ)^2 := by
      have zle : (B:ℤ)+R.natAbs+20<(z:ℤ) := by omega
      nlinarith only [zle,show (0:ℤ)≤B by omega,show (0:ℤ)≤R.natAbs by omega]
    have yy : (z:ℤ)^2+(B:ℤ)<(y:ℤ)^2 := by
      have big : 2*(z:ℤ)<(y:ℤ) := by omega
      nlinarith only [big,zz,show (0:ℤ)≤z by omega,show (0:ℤ)≤R.natAbs by omega]
    have xx : (y:ℤ)^2<(x:ℤ)^2 := by
      nlinarith only [show (y:ℤ)<x by omega,show (0:ℤ)≤y by omega]
    apply far_three ab ac bc <;> cases e <;> simp [a,b,c,value,Far] <;> omega

theorem base_three (K : ℤ) (B : ℕ) (u : K%8≠3) (v : K%8≠5) :
    ∃ s, Strong K 3 B s := by
  by_cases even : K%2=0
  · obtain ⟨x,y,z,h⟩ := triple_exists B K 1 (.inl ⟨rfl,even⟩)
    exact from_triple h true rfl
  by_cases seven : K%8=7
  · obtain ⟨x,y,z,h⟩ := triple_exists B K 2 (.inr ⟨rfl,seven⟩)
    exact from_triple h true rfl
  have r : (-K)%8=7 := by omega
  obtain ⟨x,y,z,h⟩ := triple_exists B (-K) 2 (.inr ⟨rfl,r⟩)
  exact from_triple h false (by simp)

end SignedSquares
