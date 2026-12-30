import Mathlib
import Target

namespace ShallitPosition

/-- A nonzero decimal difference that leaves both outer blocks unchanged. -/
def sameOutside (x y i w : Nat) : Prop :=
  x % 10^i = y % 10^i ∧ x / 10^(i+w) = y / 10^(i+w)

private theorem decimalSquareBound {r t : Nat} (hr : 0 < r)
    (hp : List.Perm (Nat.digits 10 (r^2)) (Nat.digits 10 (t^2))) :
    t^2 < 10 * r^2 ∧ t+r < 5*r := by
  have ht : t^2 < 10 * r^2 := calc
    t^2 < 10 ^ (Nat.digits 10 (t^2)).length :=
      Nat.lt_base_pow_length_digits (b:=10) (by decide)
    _ = 10 ^ (Nat.digits 10 (r^2)).length := by rw [hp.length_eq]
    _ ≤ 10 * r^2 :=
      Nat.base_pow_length_digits_le _ _ (by decide) (by positivity)
  constructor
  · exact ht
  · by_contra! h
    have htr : 4*r ≤ t := by omega
    have hsq := Nat.pow_le_pow_left htr 2
    nlinarith

private theorem pow_dvd_five_side {i r t : Nat} (hr5 : ¬ 5 ∣ r)
    (h : 5^i ∣ (((t : ℤ) - r).natAbs * (t+r))) :
    5^i ∣ ((t : ℤ) - r).natAbs ∨ 5^i ∣ t+r := by
  let u := ((t : ℤ) - r).natAbs
  let v := t+r
  change 5^i ∣ u*v at h
  change 5^i ∣ u ∨ 5^i ∣ v
  by_cases hu : u=0
  · exact Or.inl (hu ▸ dvd_zero _)
  by_cases hv : v=0
  · exact Or.inr (hv ▸ dvd_zero _)
  have p5 : (5 : Nat).Prime := by decide
  have not_both : ¬ (5 ∣ u ∧ 5 ∣ v) := by
    rintro ⟨hla,hlb⟩
    have hla' : (5 : Int) ∣ (t : Int) - r := by
      exact (Int.natAbs_dvd_natAbs).mp hla
    have hlb' : (5 : Int) ∣ (t : Int) + r := by exact_mod_cast hlb
    have hbz := dvd_sub hlb' hla'
    have hs : (t : ℤ) + r - ((t : ℤ) - r) = 2 * (r : ℤ) := by ring
    rw [hs] at hbz
    have hb : (5 : Nat) ∣ 2 * r := by exact_mod_cast hbz
    exact (p5.dvd_mul.mp hb).elim (by decide) hr5
  have hval := (p5.pow_dvd_iff_le_factorization (mul_ne_zero hu hv)).mp h
  rw [Nat.factorization_mul hu hv, Finsupp.add_apply] at hval
  by_cases h5u : 5 ∣ u
  · left
    have h5v := Nat.factorization_eq_zero_of_not_dvd (fun he => not_both ⟨h5u,he⟩)
    exact (p5.pow_dvd_iff_le_factorization hu).mpr (by omega)
  · right
    have h5u' := Nat.factorization_eq_zero_of_not_dvd h5u
    exact (p5.pow_dvd_iff_le_factorization hv).mpr (by omega)

private theorem int_abs_diff_le_sum (t r : Nat) :
    ((t : Int)-r).natAbs ≤ t+r := by omega

theorem low_position_factors {k t i : Nat} (hne : t ≠ 2^k)
    (hp : List.Perm (Nat.digits 10 (2^(2*k))) (Nat.digits 10 (t^2)))
    (hmod : (2^(2*k)) % 10^i = t^2 % 10^i) :
    let d := ((t : ℤ)-2^k).natAbs
    let e := t+2^k
    2^((i+1)/2) ∣ d ∧ 2^((i+1)/2) ∣ e ∧ (5^i ∣ d ∨ 5^i ∣ e) := by
  dsimp only
  let r : Nat := 2^k
  let u := ((t : ℤ) - r).natAbs
  let v := t+r
  change 2^((i+1)/2) ∣ u ∧ 2^((i+1)/2) ∣ v ∧ (5^i ∣ u ∨ 5^i ∣ v)
  have hr : 0 < r := by positivity
  have hpow : 2^(2*k) = r^2 := by dsimp [r]; rw [← pow_mul, Nat.mul_comm]
  rw [hpow] at hp hmod
  have ⟨hlen, hsum⟩ := decimalSquareBound hr hp
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hz
    have he := Int.natAbs_eq_zero.mp hz
    exact hne (by change t=r; omega)
  have hv : 0 < v := by dsimp [v]; omega
  have hfac : ((t : ℤ)^2 - (r : ℤ)^2).natAbs = u*v := by
    rw [show (t : ℤ)^2 - (r : ℤ)^2 = ((t : ℤ)-r)*((t : ℤ)+r) by ring, Int.natAbs_mul]
    have hz : (t : ℤ) + r = (v : ℤ) := by simp [v]
    rw [hz, Int.natAbs_natCast]
  have hten : 10^i ∣ u*v := by
    rw [← hfac]
    have hh : (10 : ℤ)^i ∣ (t : ℤ)^2 - (r : ℤ)^2 := by
      exact Nat.modEq_iff_dvd.mp hmod
    simpa using Int.natAbs_dvd_natAbs.mpr hh
  have hi2k : i ≤ 2*k := by
    by_contra! h
    have hle := Nat.pow_le_pow_right (by decide : 0 < (10 : Nat)) h
    have hh : u*v < 10*r^2 := by
      rw [← hfac]
      have ha : 0 < (r:ℤ)^2 := by positivity
      have ht2 : (t:ℤ)^2 < 10*(r:ℤ)^2 := by exact_mod_cast hlen
      have hb : 0 ≤ (t:ℤ)^2 := sq_nonneg _
      have hlt : |(t:ℤ)^2 - (r:ℤ)^2| < 10*(r:ℤ)^2 := abs_lt.mpr ⟨by linarith,by linarith⟩
      have hlt' : (↑(((t:ℤ)^2 - (r:ℤ)^2).natAbs) : ℤ) < ↑(10*r^2 : Nat) := by
        rw [Int.natCast_natAbs]
        push_cast
        exact hlt
      exact_mod_cast hlt'
    have hb : 10*r^2 ≤ (10 : Nat)^(2*k+1) := by
      rw [← hpow,pow_succ]
      have hh' : (2 : Nat)^(2*k) ≤ 10^(2*k) := Nat.pow_le_pow_left (by decide) _
      omega
    have hd := Nat.le_of_dvd (Nat.mul_pos hu hv) hten
    omega
  let c := (i+1)/2
  have hc : c ≤ k := by dsimp [c]; omega
  have htwo : 2^i ∣ u*v := dvd_trans (pow_dvd_pow_of_dvd (by decide : 2 ∣ (10 : Nat)) i) hten
  have hfive : 5^i ∣ u*v := dvd_trans (pow_dvd_pow_of_dvd (by decide : 5 ∣ (10 : Nat)) i) hten
  have hz2 : (2 : ℤ)^i ∣ (t : ℤ)^2 - (r : ℤ)^2 := by
    rw [← hfac] at htwo
    exact Int.natAbs_dvd_natAbs.mp (by simpa using htwo)
  have h2sq : 2^i ∣ t^2 := by
    have har : (2 : Nat)^i ∣ r^2 := by
      rw [← hpow]
      exact pow_dvd_pow _ hi2k
    have haz : (2 : ℤ)^i ∣ (r : ℤ)^2 := by exact_mod_cast har
    have hhh := dvd_add hz2 haz
    rw [sub_add_cancel] at hhh
    exact_mod_cast hhh
  have hct : 2^c ∣ t := by
    by_cases ht0 : t=0
    · simp [ht0]
    have p2 : (2 : Nat).Prime := by decide
    have ha := (p2.pow_dvd_iff_le_factorization (pow_ne_zero 2 ht0)).mp h2sq
    rw [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul] at ha
    refine (p2.pow_dvd_iff_le_factorization ht0).mpr ?_
    dsimp [c]; omega
  have hcr : 2^c ∣ r := pow_dvd_pow _ hc
  have hcu : 2^c ∣ u := by
    have hz : (2 : ℤ)^c ∣ (t : ℤ) - r := by
      apply dvd_sub
      · exact_mod_cast hct
      · exact_mod_cast hcr
    simpa [u] using Int.natAbs_dvd_natAbs.mpr hz
  have hcv : 2^c ∣ v := dvd_add hct hcr
  have hr5 : ¬ 5 ∣ r := fun hd => (by decide : ¬ 5 ∣ (2 : Nat))
    ((by decide : (5 : Nat).Prime).dvd_of_dvd_pow hd)
  exact ⟨hcu, hcv, pow_dvd_five_side hr5 hfive⟩

private theorem two_five_coprime (c i : Nat) : (2^c : Nat).Coprime (5^i) :=
  ((show Nat.Coprime 2 5 by decide).pow_left c).pow_right i

theorem low_position_bound {k t i : Nat} (hne : t ≠ 2^k)
    (hp : List.Perm (Nat.digits 10 (2^(2*k))) (Nat.digits 10 (t^2)))
    (hmod : (2^(2*k)) % 10^i = t^2 % 10^i) :
    2^((i+1)/2) * 5^i < 5 * 2^k := by
  let r : Nat := 2^k
  let u := ((t : ℤ) - r).natAbs
  let v := t+r
  let c := (i+1)/2
  have hr : 0 < r := by positivity
  have hpow : 2^(2*k) = r^2 := by dsimp [r]; rw [← pow_mul, Nat.mul_comm]
  obtain ⟨hdu,hdv,h5⟩ := low_position_factors hne hp hmod
  change 2^c * 5^i < 5*r
  rw [hpow] at hp
  obtain ⟨_, hs⟩ := decimalSquareBound hr hp
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hne (by have he := Int.natAbs_eq_zero.mp hz; change t=r; omega)
  have hv : 0 < v := by dsimp [v]; omega
  rcases h5 with hh | hh
  · exact ((Nat.le_of_dvd hu ((two_five_coprime c i).mul_dvd_of_dvd_of_dvd hdu hh)).trans
      (int_abs_diff_le_sum t r)).trans_lt hs
  · exact (Nat.le_of_dvd hv ((two_five_coprime c i).mul_dvd_of_dvd_of_dvd hdv hh)).trans_lt hs

theorem width_bound_of_five_minus {k t i w : Nat} (hne : t ≠ 2^k)
    (hp : List.Perm (Nat.digits 10 (2^(2*k))) (Nat.digits 10 (t^2)))
    (hw : sameOutside (2^(2*k)) (t^2) i w)
    (hfive : 5^i ∣ ((t : ℤ)-2^k).natAbs) : k+1 ≤ 5*w := by
  let r : Nat := 2^k
  let u := ((t : ℤ) - r).natAbs
  let v := t+r
  let c := (i+1)/2
  have htwo5 : 2^c * 5^i ∣ u :=
    (two_five_coprime c i).mul_dvd_of_dvd_of_dvd (low_position_factors hne hp hw.1).1 hfive
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hne (by have he := Int.natAbs_eq_zero.mp hz; change t=r; omega)
  have hpow : 2^(2*k) = r^2 := by dsimp [r]; rw [← pow_mul, Nat.mul_comm]
  have hbig : 2^c * 5^i * r ≤ u*v := by
    exact Nat.mul_le_mul (Nat.le_of_dvd hu htwo5) (by dsimp [v]; omega)
  have hf : u*v = ((t : ℤ)^2 - (r : ℤ)^2).natAbs := by
    rw [show (t : ℤ)^2 - (r : ℤ)^2 = ((t : ℤ)-r)*((t : ℤ)+r) by ring, Int.natAbs_mul]
    have hz : (t : ℤ) + r = (v : ℤ) := by simp [v]
    rw [hz, Int.natAbs_natCast]
  have htop := hw.2
  rw [hpow] at htop
  have hm := Nat.mod_add_div (r^2) (10^(i+w))
  have hn := Nat.mod_add_div (t^2) (10^(i+w))
  have hmod := Nat.mod_lt (r^2) (by positivity : 0 < (10 : Nat)^(i+w))
  have hmod' := Nat.mod_lt (t^2) (by positivity : 0 < (10 : Nat)^(i+w))
  rw [htop] at hm
  have hlt : u*v < (10 : Nat)^(i+w) := by
    rw [hf]
    have hnz : ((t : ℤ)^2 - (r : ℤ)^2) =
        ((t^2 % 10^(i+w) : Nat) : ℤ) - ((r^2 % 10^(i+w) : Nat) : ℤ) := by
      have hmn : t^2+(r^2 % 10^(i+w)) = r^2+(t^2 % 10^(i+w)) := by omega
      have hmz : (t : ℤ)^2 + ((r^2 % 10^(i+w) : Nat) : ℤ) =
        (r : ℤ)^2 + ((t^2 % 10^(i+w) : Nat) : ℤ) := by exact_mod_cast hmn
      omega
    rw [hnz]
    omega
  have hdec : (10 : Nat)^w ≤ 2^(4*w) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hmid : 2^c * 5^i * r < (10 : Nat)^(i+w) := hbig.trans_lt hlt
  rw [pow_add (10 : Nat), show (10 : Nat)^i = 2^i * 5^i by rw [← mul_pow]; rfl,
    show 2^c*5^i*r = 5^i * 2^(c+k) by rw [pow_add]; dsimp [r]; ac_rfl,
    show (2 : Nat)^i*5^i*10^w = 5^i * (2^i * 10^w) by ac_rfl] at hmid
  have hcanc : (2 : Nat)^(c+k) < 2^i * 10^w := lt_of_mul_lt_mul_left hmid (by positivity)
  have hpos : c+k < i + 4*w := by
    have hb := hcanc.trans_le (Nat.mul_le_mul_left (2^i) hdec)
    rw [← pow_add] at hb
    exact (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : Nat))).mp hb
  have hs0 := low_position_bound hne hp hw.1
  have hs1 : (2 : Nat)^(2*i+c) < 2^(k+3) := by
    rw [pow_add, pow_mul, show (2 : Nat)^2 = 4 by decide, mul_comm (4^i),
        pow_add, show (2 : Nat)^3 = 8 by decide, mul_comm (2^k)]
    have ha : (4 : Nat)^i ≤ 5^i := Nat.pow_le_pow_left (by decide) _
    exact (Nat.mul_le_mul_left (2^c) ha).trans_lt
      (hs0.trans_le (Nat.mul_le_mul_right (2^k) (by decide)))
  have hh := (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : Nat))).mp hs1
  dsimp [c] at hpos hh
  omega


theorem high_position_bound {k t j : Nat} (hne : t ≠ 2^k)
    (hdiv : (2^(2*k)) / 10^j = t^2 / 10^j) :
    2 * 2^k - 1 < 10^j := by
  let r : Nat := 2^k
  have hr : 0 < r := by positivity
  have hpow : 2^(2*k) = r^2 := by dsimp [r]; rw [← pow_mul, Nat.mul_comm]
  rw [hpow] at hdiv
  have hd : 0 < (10 : Nat)^j := by positivity
  have hx := Nat.mod_add_div (r^2) (10^j)
  have hy := Nat.mod_add_div (t^2) (10^j)
  rw [hdiv] at hx
  have hx' := Nat.mod_lt (r^2) hd
  have hy' := Nat.mod_lt (t^2) hd
  rcases lt_or_gt_of_ne hne with ht | ht
  · change 2*r-1 < 10^j
    have ht' : t*(r-1) ≤ (r-1)*(r-1) := Nat.mul_le_mul_right _ (by omega)
    have ht'' : t*t ≤ t*(r-1) := Nat.mul_le_mul_left _ (by omega)
    have hd'' : t^2 + (10 : Nat)^j > r^2 := by omega
    have hs' : (r-1)*(r-1) + (2*r-1) = r*r := by
      obtain ⟨b,hb'⟩ : ∃ b, r=b+1 := ⟨r-1, by omega⟩
      rw [hb',show b+1-1=b by omega,show 2*(b+1)-1=2*b+1 by omega]
      ring
    nlinarith
  · change 2*r-1 < 10^j
    have hb : r+1 ≤ t := by omega
    have hs := Nat.pow_le_pow_left hb 2
    have hgt : t^2 < r^2 + (10:Nat)^j := by omega
    have hsmall : 2*r-1 ≤ 2*r := Nat.sub_le _ _
    nlinarith

theorem window_bounds {k t i w : Nat} (hnot : ¬ ∃ a : Nat, t=2^a)
    (hp : List.Perm (Nat.digits 10 (2^(2*k))) (Nat.digits 10 (t^2)))
    (hw : sameOutside (2^(2*k)) (t^2) i w) :
    2^((i+1)/2) * 5^i < 5 * 2^k ∧ 2 * 2^k - 1 < 10^(i+w) := by
  have hne : t ≠ 2^k := fun e => hnot ⟨k,e⟩
  exact ⟨low_position_bound hne hp hw.1, high_position_bound hne hw.2⟩

theorem window_width_or_sum_divisible {k t i w : Nat} (hnot : ¬ ∃ a : Nat, t=2^a)
    (hp : List.Perm (Nat.digits 10 (2^(2*k))) (Nat.digits 10 (t^2)))
    (hw : sameOutside (2^(2*k)) (t^2) i w) :
    k+1 ≤ 5*w ∨ 5^i ∣ t+2^k := by
  have hne : t ≠ 2^k := fun e => hnot ⟨k,e⟩
  exact (low_position_factors hne hp hw.1).2.2.imp
    (width_bound_of_five_minus hne hp hw) id

#print axioms ShallitPosition.low_position_factors
#print axioms ShallitPosition.width_bound_of_five_minus
#print axioms ShallitPosition.window_width_or_sum_divisible
#print axioms ShallitPosition.low_position_bound
#print axioms ShallitPosition.high_position_bound
#print axioms ShallitPosition.window_bounds

end ShallitPosition
