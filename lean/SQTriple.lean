import SQCRT

namespace SignedSquares

structure Triple (B : ℕ) (R : ℤ) (x y z : ℕ) : Prop where
  big : B+R.natAbs+20<z
  gap : 2*z<y
  order : y<x
  xy : x.Coprime y
  xz : x.Coprime z
  yz : y.Coprime z
  xc : Clear B x
  yc : Clear B y
  zc : Clear B z
  eq : (x:ℤ)^2-(y:ℤ)^2-(z:ℤ)^2=R

private theorem avoid {B M z a : ℕ} {d t : ℤ} (bound : B≤M)
    (hd : d≠0) (small : d.natAbs≤M)
    (eq : t*(a:ℤ)=d+(z:ℤ)^2)
    (nz : ∀ p : ℕ, p.Prime → p≤M → ¬p ∣ z)
    (nd : ∀ p : ℕ, p.Prime → p≤M → 7≤p → ¬(p:ℤ) ∣ d+(z:ℤ)^2) :
    Clear B a ∧ a.Coprime z := by
  have lift (p : ℕ) (ha : p ∣ a) : (p:ℤ) ∣ d+(z:ℤ)^2 := by
    rw [← eq]
    exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr ha) _
  constructor
  · intro p hp lo hi bad
    exact nd p hp (by omega) lo (lift p bad)
  · apply Nat.coprime_of_dvd
    intro p hp ha hz
    have hz2 : (p:ℤ) ∣ (z:ℤ)^2 := dvd_pow (Int.ofNat_dvd.mpr hz) (by decide)
    have div : (p:ℤ) ∣ d := by
      have u := dvd_sub (lift p ha) hz2
      rwa [add_sub_cancel_right] at u
    have le := Nat.le_of_dvd (by omega : 0<d.natAbs) (Int.natCast_dvd.mp div)
    exact nz p hp (by omega) hz

private theorem xy_coprime {x y : ℕ} {h : ℤ}
    (eq : (x:ℤ)=(y:ℤ)+h) (par : h=1 ∨ h=2 ∧ y%2=1) : x.Coprime y := by
  apply Nat.coprime_of_dvd
  intro p hp hx hy
  have div : (p:ℤ) ∣ h := by
    have d : (p:ℤ) ∣ (x:ℤ)-(y:ℤ) := dvd_sub (Int.ofNat_dvd.mpr hx) (Int.ofNat_dvd.mpr hy)
    rwa [eq,add_sub_cancel_left] at d
  have le := Nat.le_of_dvd (by omega : 0<h.natAbs) (Int.natCast_dvd.mp div)
  have lo := hp.two_le
  have two : p=2 := by omega
  subst p
  omega

theorem triple_exists (B : ℕ) (R h : ℤ)
    (shape : (h=1 ∧ R%2=0) ∨ (h=2 ∧ R%8=7)) :
    ∃ x y z : ℕ, Triple B R x y z := by
  let M := B+R.natAbs+6
  obtain ⟨z,zb,loc⟩ := crt_root M (R-h^2) (R+h^2)
  have nz : ∀ p : ℕ, p.Prime → p≤M → ¬p ∣ z := fun p a b => (loc p a b).1
  have zodd : z%2=1 := by
    have := nz 2 Nat.prime_two (by unfold M; omega)
    omega
  have zs := odd_sq zodd
  have make : ∃ Y : ℤ, 2*h*Y=R-h^2+(z:ℤ)^2 ∧ (h=1 ∨ h=2 ∧ Y%2=1) := by
    rcases shape with ⟨rfl,hr⟩|⟨rfl,hr⟩
    · refine ⟨(R-1+(z:ℤ)^2)/2,?_,.inl rfl⟩
      norm_num
      omega
    · refine ⟨(R-4+(z:ℤ)^2)/4,?_,.inr ⟨rfl,?_⟩⟩
      · norm_num
        omega
      · omega
  obtain ⟨Y,eq,par⟩ := make
  have zlarge : 20<(z:ℤ) := by omega
  have Rlow : -(z:ℤ)<R := by unfold M at zb; omega
  have le : 2*(z:ℤ)<Y := by
    rcases shape with ⟨rfl,_⟩|⟨rfl,_⟩ <;> nlinarith
  let y := Y.toNat
  let x := (Y+h).toNat
  have cy : (y:ℤ)=Y := Int.toNat_of_nonneg (by omega)
  have cx : (x:ℤ)=Y+h := Int.toNat_of_nonneg (by omega)
  have eqy : 2*h*(y:ℤ)=R-h^2+(z:ℤ)^2 := by rw [cy,eq]
  have eqx : 2*h*(x:ℤ)=R+h^2+(z:ℤ)^2 := by rw [cx]; linarith
  have hs : h^2=1 ∧ R%2=0 ∨ h^2=4 ∧ R%8=7 := by
    rcases shape with ⟨rfl,hr⟩|⟨rfl,hr⟩ <;> norm_num <;> exact hr
  have bound : B≤M := by unfold M; omega
  obtain ⟨yc,yz⟩ := avoid bound (by omega : R-h^2≠0) (by unfold M; omega) eqy nz
    (fun p hp hi lo => ((loc p hp hi).2 lo).1)
  obtain ⟨xc,xz⟩ := avoid bound (by omega : R+h^2≠0) (by unfold M; omega) eqx nz
    (fun p hp hi lo => ((loc p hp hi).2 lo).2)
  refine ⟨x,y,z,by unfold M at zb; omega, by omega,by omega,
    xy_coprime (h:=h) (by omega) (by omega),xz,yz,xc,yc,
    fun p hp _ hi => nz p hp (by omega),?_⟩
  rw [cx,cy]
  linarith

end SignedSquares
