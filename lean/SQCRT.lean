import SQDefs
import Mathlib.Data.Nat.Factorial.Basic
namespace SignedSquares

private lemma avoid_two {p : ℕ} (hp : p.Prime) (large : 7≤p) (d : ℤ) :
    ((¬(p:ℤ) ∣ d+1) ∧ ¬(p:ℤ) ∣ d+4) ∨
    ((¬(p:ℤ) ∣ d+1) ∧ ¬(p:ℤ) ∣ d+9) ∨
    ((¬(p:ℤ) ∣ d+4) ∧ ¬(p:ℤ) ∣ d+9) := by
  have no3 : ¬ (p:ℤ) ∣ 3 := by
    intro h
    have e : p ∣ 3 := Int.ofNat_dvd.mp h
    have := Nat.le_of_dvd (by decide : 0<3) e
    omega
  have no5 : ¬ (p:ℤ) ∣ 5 := by
    intro h
    have e : p ∣ 5 := Int.ofNat_dvd.mp h
    have := Nat.le_of_dvd (by decide : 0<5) e
    omega
  have no8 : ¬ (p:ℤ) ∣ 8 := by
    intro h
    have e : p ∣ 8 := Int.ofNat_dvd.mp h
    have w := hp.dvd_of_dvd_pow (show p ∣ 2^3 from e)
    have := Nat.le_of_dvd (by decide : 0<2) w
    omega
  by_cases one : (p:ℤ) ∣ d+1
  · exact .inr (.inr ⟨fun h => no3 (by simpa only [show d+4-(d+1)=3 by omega] using dvd_sub h one),
      fun h => no8 (by simpa only [show d+9-(d+1)=8 by omega] using dvd_sub h one)⟩)
  by_cases four : (p:ℤ) ∣ d+4
  · exact .inr (.inl ⟨one,
      fun h => no5 (by simpa only [show d+9-(d+4)=5 by omega] using dvd_sub h four)⟩)
  exact .inl ⟨one,four⟩

private def Local (p : ℕ) (A C : ℤ) (r : ℕ) : Prop :=
  (¬p ∣ r) ∧ (7≤p → (¬ (p:ℤ) ∣ A+(r:ℤ)^2) ∧ ¬ (p:ℤ) ∣ C+(r:ℤ)^2)

private theorem choose_residue {p : ℕ} (hp : p.Prime) (A C : ℤ) :
    ∃ r, Local p A C r := by
  by_cases sm : p<7
  · exact ⟨1,hp.not_dvd_one,fun h => by omega⟩
  have large : 7≤p := by omega
  have a (u : ¬ (p:ℤ) ∣ A+1) (v : ¬ (p:ℤ) ∣ C+1) : ∃ r, Local p A C r :=
    ⟨1,hp.not_dvd_one,fun _ => by norm_num; exact ⟨u,v⟩⟩
  have b (u : ¬ (p:ℤ) ∣ A+4) (v : ¬ (p:ℤ) ∣ C+4) : ∃ r, Local p A C r :=
    ⟨2,fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega,
       fun _ => by norm_num; exact ⟨u,v⟩⟩
  have c (u : ¬ (p:ℤ) ∣ A+9) (v : ¬ (p:ℤ) ∣ C+9) : ∃ r, Local p A C r :=
    ⟨3,fun h => by have := Nat.le_of_dvd (by decide : 0<3) h; omega,
       fun _ => by norm_num; exact ⟨u,v⟩⟩
  rcases avoid_two hp large A with ⟨a1,a4⟩|⟨a1,a9⟩|⟨a4,a9⟩ <;>
    rcases avoid_two hp large C with ⟨c1,c4⟩|⟨c1,c9⟩|⟨c4,c9⟩ <;>
    first | exact a a1 c1 | exact b a4 c4 | exact c a9 c9

theorem crt_root (M : ℕ) (A C : ℤ) :
    ∃ z : ℕ, M+20<z ∧ ∀ p : ℕ, p.Prime → p≤M →
    (¬ p ∣ z) ∧ (7≤p → (¬ (p:ℤ) ∣ A+(z:ℤ)^2) ∧ ¬ (p:ℤ) ∣ C+(z:ℤ)^2) := by
  classical
  let S := (Finset.range (M+1)).filter Nat.Prime
  have prop : ∀ p : ℕ, ∃ r, p.Prime → Local p A C r := by
    intro p
    by_cases hp : p.Prime
    · obtain ⟨r,hr⟩ := choose_residue hp A C
      exact ⟨r,fun _ => hr⟩
    exact ⟨1,fun h => False.elim (hp h)⟩
  choose r hr using prop
  have prime {i : ℕ} (hi : i ∈ S) := (Finset.mem_filter.mp hi).2
  obtain ⟨k,hk⟩ := Nat.chineseRemainderOfFinset r id S
    (fun _ hi => (prime hi).ne_zero)
    (fun _ hi _ hj h => (Nat.coprime_primes (prime hi) (prime hj)).mpr h)
  let z := k+(M+21)*M.factorial
  refine ⟨z,?_,?_⟩
  · have le := Nat.mul_le_mul_left (M+21) (Nat.factorial_pos M)
    unfold z
    omega
  intro p hp bound
  have mem : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩
  have mod : z ≡ r p [MOD p] := by
    have h := hk p mem
    have dv : p ∣ (M+21)*M.factorial :=
      dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos bound) _
    have e := (dv.modEq_zero_nat).add_left k
    rw [Nat.add_zero] at e
    exact e.trans h
  obtain ⟨np,nd⟩ := hr p hp
  refine ⟨fun h => np ((mod.dvd_iff (dvd_refl p)).mp h),?_⟩
  intro large
  have u := (Int.natCast_modEq_iff.mpr mod).pow 2
  exact ⟨fun h => (nd large).1 ((u.add_left A).dvd_iff.mp h),
         fun h => (nd large).2 ((u.add_left C).dvd_iff.mp h)⟩

end SignedSquares
