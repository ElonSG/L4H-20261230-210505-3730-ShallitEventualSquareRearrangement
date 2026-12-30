import Position

namespace ShallitLinearWindow

/-- Rational-place norm product for Evertse (2.2), with coordinates (t,r). -/
def localProduct (t r : Nat) : ℚ :=
  |(t : ℚ)^2 - (r : ℚ)^2| * padicNorm 2 t * padicNorm 2 r *
    padicNorm 5 ((t : ℚ)^2 - (r : ℚ)^2)

/-- A concrete two-coordinate consequence of the p-adic Subspace Theorem.
The exponent 10 writes the negative height exponent -1/10 without real powers. -/
def SubspaceRatios : Prop :=
  ∃ Q : Finset ℚ, ∀ t r : Nat, 0 < t → 0 < r →
    localProduct t r ^ 10 * (max t r : ℚ) ≤ 1 → (t : ℚ) / r ∈ Q

private theorem padic_dvd_bound {p a : Nat} [Fact p.Prime] {z : ℤ}
    (hf : (p : ℤ)^a ∣ z) :
    padicNorm p (z : ℚ) * (p : ℚ)^a ≤ 1 := by
  have hp : 0 < (p : ℚ) := by
    exact_mod_cast (Fact.out : p.Prime).pos
  have hz : (↑(p ^ a) : ℤ) ∣ z := by exact_mod_cast hf
  have h := (padicNorm.dvd_iff_norm_le (p := p)).mp hz
  rw [zpow_neg, zpow_natCast] at h
  have hscaled := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (p : ℚ)^a)
  rwa [inv_mul_cancel₀ (by positivity : (p : ℚ)^a ≠ 0)] at hscaled


private def distSq (t r : Nat) := ((t : ℤ)^2 - (r : ℤ)^2).natAbs

private theorem distSq_factors (t r : Nat) :
    distSq t r = ((t : ℤ) - r).natAbs * (t + r) := by
  unfold distSq
  rw [show (t : ℤ)^2 - (r : ℤ)^2 = ((t : ℤ)-r)*((t : ℤ)+r) by ring,
    Int.natAbs_mul]
  rw [← Nat.cast_add, Int.natAbs_natCast]

private theorem window_dist {r t i w : Nat}
    (hw : ShallitPosition.sameOutside (r^2) (t^2) i w) :
    distSq t r < 10^(i+w) := by
  let m : Nat := 10^(i+w)
  have hm : 0 < m := by dsimp [m]; positivity
  have h₁ := Nat.mod_add_div (t^2) m
  have h₂ := Nat.mod_add_div (r^2) m
  have hq : r^2 / m = t^2 / m := hw.2
  rw [hq] at h₂
  have ht := Nat.mod_lt (t^2) hm
  have hr := Nat.mod_lt (r^2) hm
  have hh : (t : ℤ)^2 - (r : ℤ)^2 = (↑(t^2 % m) : ℤ) - ↑(r^2 % m) := by
    have hnat : t^2 + r^2 % m = r^2 + t^2 % m := by omega
    have hz : (t : ℤ)^2 + ↑(r^2 % m) =
        (r : ℤ)^2 + ↑(t^2 % m) := by exact_mod_cast hnat
    omega
  unfold distSq
  rw [hh]
  omega

private theorem exp_position {k i : Nat}
    (h : 2^((i+1)/2) * 5^i < 5 * 2^k) :
    2*i + (i+1)/2 < k+3 := by
  have hsmall : (2 : Nat)^(2*i) ≤ 5^i := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hbig : 5 * (2 : Nat)^k ≤ 2^(k+3) := by
    rw [pow_add]
    calc
      5 * (2 : Nat)^k ≤ 8 * 2^k := Nat.mul_le_mul_right _ (by decide)
      _ = 2^k * 2^3 := by ring
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mp
  calc
    2^(2*i + (i+1)/2) = 2^((i+1)/2) * 2^(2*i) := by rw [pow_add, mul_comm]
    _ ≤ 2^((i+1)/2) * 5^i := Nat.mul_le_mul_left _ hsmall
    _ < 5 * 2^k := h
    _ ≤ 2^(k+3) := hbig

private theorem max_bound {r t : Nat} (hr : 0 < r)
    (hp : List.Perm (Nat.digits 10 (r^2)) (Nat.digits 10 (t^2))) :
    max t r ≤ 4*r := by
  have ht : t^2 < 10 * r^2 := calc
    t^2 < 10 ^ (Nat.digits 10 (t^2)).length :=
      Nat.lt_base_pow_length_digits (b:=10) (by decide)
    _ = 10 ^ (Nat.digits 10 (r^2)).length := by rw [hp.length_eq]
    _ ≤ 10 * r^2 := Nat.base_pow_length_digits_le _ _ (by decide) (by positivity)
  apply max_le (show t ≤ 4*r by
    by_contra! he
    have hm := Nat.pow_lt_pow_left he (by decide : 2 ≠ 0)
    nlinarith)
  omega


private theorem base_interval {k t i w : Nat} (hne : t ≠ 2^k)
    (hi : i ≤ 2*k)
    (hp : List.Perm (Nat.digits 10 (2^(2*k))) (Nat.digits 10 (t^2)))
    (hw : ShallitPosition.sameOutside (2^(2*k)) (t^2) i w) :
    let r := 2^k
    let c := (i+1)/2
    localProduct t r * (2 : ℚ)^(c+k) ≤ (2 : ℚ)^i * (10 : ℚ)^w := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  dsimp only
  let r : Nat := 2^k
  let c := (i+1)/2
  let z : Int := (t : ℤ)^2 - (r : ℤ)^2
  change localProduct t r * (2 : ℚ)^(c+k) ≤ (2 : ℚ)^i * (10 : ℚ)^w
  have hpow : (2 : Nat)^(2*k) = r^2 := by dsimp [r]; rw [← pow_mul, Nat.mul_comm]
  have ⟨hdu, _, hfive⟩ := ShallitPosition.low_position_factors hne hp hw.1
  change 2^c ∣ ((t : ℤ) - (r : ℤ)).natAbs at hdu
  change 5^i ∣ ((t : ℤ) - (r : ℤ)).natAbs ∨ 5^i ∣ t+r at hfive
  have hr2 : (2 : ℤ)^k ∣ (r : ℤ) := by simp [r]
  have ht2 : (2 : ℤ)^c ∣ (t : ℤ) := by
    have hl : (2 : ℤ)^c ∣ (t : ℤ) - r := by
      apply (Int.natAbs_dvd_natAbs).mp
      simpa [Int.natAbs_pow] using hdu
    have hrc : (2 : ℤ)^c ∣ (r : ℤ) := dvd_trans (pow_dvd_pow _ (by dsimp [c]; omega)) hr2
    simpa using dvd_add hl hrc
  have hz5 : (5 : ℤ)^i ∣ z := by
    apply (Int.natAbs_dvd_natAbs).mp
    rw [Int.natAbs_pow]
    change 5^i ∣ distSq t r
    rw [distSq_factors]
    exact hfive.elim (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
  have h₂ := padic_dvd_bound ht2
  have h₂r := padic_dvd_bound hr2
  have h₅ := padic_dvd_bound hz5
  have hpow5 : (5 : ℚ)^i * ((2 : ℚ)^i * (10 : ℚ)^w) = (10 : ℚ)^(i+w) := by
    rw [pow_add, ← mul_assoc, ← mul_pow]
    norm_num
  have hwin : ShallitPosition.sameOutside (r^2) (t^2) i w := by simpa only [hpow] using hw
  have habs : |(z : ℚ)| ≤ (10 : ℚ)^(i+w) := by
    have hlt := (window_dist hwin).le
    have cast_abs : |(z : ℚ)| = (distSq t r : ℚ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      rfl
    rw [cast_abs]
    exact_mod_cast hlt
  suffices hscaled : (localProduct t r * (2 : ℚ)^(c+k)) * 5^i ≤ (10 : ℚ)^(i+w) by
    apply le_of_mul_le_mul_left ?_ (by positivity : 0 < (5 : ℚ)^i)
    rw [hpow5, mul_comm ((5 : ℚ)^i)]
    exact hscaled
  have hrewrite : (localProduct t r * (2 : ℚ)^(c+k)) * (5 : ℚ)^i =
      |(z : ℚ)| * (padicNorm 2 (t : ℚ) * (2 : ℚ)^c) *
        (padicNorm 2 (r : ℚ) * (2 : ℚ)^k) * (padicNorm 5 (z : ℚ) * (5 : ℚ)^i) := by
    unfold localProduct
    push_cast [z]
    rw [pow_add]
    ring
  rw [hrewrite]
  have h₂' : padicNorm 2 (t : ℚ) * (2 : ℚ)^c ≤ 1 := by exact_mod_cast h₂
  have h₂r' : padicNorm 2 (r : ℚ) * (2 : ℚ)^k ≤ 1 := by exact_mod_cast h₂r
  have h₅' : padicNorm 5 (z : ℚ) * (5 : ℚ)^i ≤ 1 := by exact_mod_cast h₅
  have n₂r := mul_nonneg (padicNorm.nonneg (p := 2) (r : ℚ))
    (by positivity : 0 ≤ (2 : ℚ)^k)
  have n₂ := mul_nonneg (padicNorm.nonneg (p := 2) (t : ℚ))
    (by positivity : 0 ≤ (2 : ℚ)^c)
  have n₅ := mul_nonneg (padicNorm.nonneg (p := 5) (z : ℚ))
    (by positivity : 0 ≤ (5 : ℚ)^i)
  simpa using mul_le_mul (mul_le_mul (mul_le_mul habs h₂' n₂ (by positivity))
    h₂r' n₂r (by positivity)) h₅' n₅ (by positivity)


private theorem product_small {k t i w : Nat} (hk : 40 ≤ k) (hwk : 5*w ≤ k)
    (hne : t ≠ 2^k)
    (hp : List.Perm (Nat.digits 10 (2^(2*k))) (Nat.digits 10 (t^2)))
    (hw : ShallitPosition.sameOutside (2^(2*k)) (t^2) i w) :
    localProduct t (2^k)^10 * (max t (2^k : Nat) : ℚ) ≤ 1 := by
  let c := (i+1)/2
  have hpos := exp_position (ShallitPosition.low_position_bound hne hp hw.1)
  have hi : i ≤ 2*k := by omega
  have hc : c = (i+1)/2 := rfl
  have hpos' : 5*i ≤ 5*c+k+2 := by omega
  have hexp : 10*i+34*w+(k+2) ≤ (c+k)*10 := by omega
  have hpow : (2 : Nat)^(2*k) = (2^k)^2 := by rw [← pow_mul, Nat.mul_comm]
  have hmax : (max t (2^k : Nat) : ℚ) ≤ 2^(k+2) := by
    rw [hpow] at hp
    have hm := max_bound (by positivity : 0 < (2 : Nat)^k) hp
    have hm' : max t (2^k) ≤ 2^(k+2) := by
      rw [pow_add]
      simpa [mul_comm] using hm
    exact_mod_cast hm'
  have hband := base_interval hne hi hp hw
  change localProduct t (2^k) * (2 : ℚ)^(c+k) ≤ (2 : ℚ)^i * (10 : ℚ)^w at hband
  have hdec : (10 : ℚ)^(w*10) ≤ 2^(34*w) := by
    rw [Nat.mul_comm w 10, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hb : ((2 : ℚ)^i * (10 : ℚ)^w)^10 * (max t (2^k : Nat) : ℚ) ≤ 2^((c+k)*10) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    calc
      (2 : ℚ)^(i*10) * 10^(w*10) * (max t (2^k : Nat) : ℚ) ≤
        2^(i*10)*2^(34*w)*2^(k+2) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hdec (by positivity)) hmax
            (by positivity) (by positivity)
      _ = 2^(10*i+34*w+(k+2)) := by
        rw [← pow_add, ← pow_add, Nat.mul_comm i 10]
      _ ≤ 2^((c+k)*10) := pow_le_pow_right₀ (by decide) hexp
  have hn : 0 ≤ localProduct t (2^k) := by
    unfold localProduct
    exact mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (padicNorm.nonneg _))
      (padicNorm.nonneg _)) (padicNorm.nonneg _)
  apply le_of_mul_le_mul_right (a := (2 : ℚ)^((c+k)*10)) ?_ (by positivity)
  rw [one_mul]
  calc
    localProduct t (2^k)^10 * (max t (2^k : Nat) : ℚ) * (2 : ℚ)^((c+k)*10) =
      (localProduct t (2^k) * (2 : ℚ)^(c+k))^10 * (max t (2^k : Nat) : ℚ) := by rw [pow_mul, mul_pow]; ring
    _ ≤ ((2 : ℚ)^i * (10 : ℚ)^w)^10 * (max t (2^k : Nat) : ℚ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hn (by positivity)) hband _)
        (by positivity)
    _ ≤ (2 : ℚ)^((c+k)*10) := hb


private theorem fixed_ratio_pos {q : ℚ} (hq : q ≠ 1) :
    0 < ((q.num : ℤ)^2 - (q.den : ℤ)^2).natAbs ∨ q ≤ 0 := by
  by_cases hpos : 0 < q
  · left
    apply Nat.pos_of_ne_zero
    intro hn
    have hsq := Int.natAbs_eq_zero.mp hn
    have hd : 0 < (q.den : ℤ) := by exact_mod_cast q.pos
    have hp : 0 < q.num := Rat.num_pos.mpr hpos
    have hnd : q.num = q.den := by nlinarith
    apply hq
    calc
      q = (q.num : ℚ) / q.den := by exact (Rat.num_div_den q).symm
      _ = 1 := by
        rw [hnd]
        push_cast
        exact div_self (by exact_mod_cast q.pos.ne')
  · exact Or.inr (le_of_not_gt hpos)

private theorem fixed_ratio_position {k t i w : Nat} {q : ℚ}
    (hq : q = (t : ℚ) / (2^k : Nat))
    (hpos : 0 < t) (hne : t ≠ 2^k)
    (hp : List.Perm (Nat.digits 10 (2^(2*k))) (Nat.digits 10 (t^2)))
    (hw : ShallitPosition.sameOutside (2^(2*k)) (t^2) i w) :
    i ≤ ((q.num : ℤ)^2 - (q.den : ℤ)^2).natAbs := by
  let r : Nat := 2^k
  let a : ℤ := q.num
  let b : ℤ := q.den
  have hr : 0 < r := by dsimp [r]; positivity
  have hq' : 0 < q := by rw [hq]; positivity
  have hqne : q ≠ 1 := by
    intro h
    have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
    change q = (t : ℚ) / r at hq
    rw [h] at hq
    have htr := (eq_div_iff hr').mp hq
    rw [one_mul] at htr
    exact hne (by exact_mod_cast htr.symm)
  have ha : 0 < (a^2-b^2).natAbs :=
    (fixed_ratio_pos hqne).resolve_right (not_le.mpr hq')
  have hde : (b : ℚ) ≠ 0 := by
    dsimp [b]
    exact_mod_cast q.pos.ne'
  have hcross : a * (r : ℤ) = b * (t : ℤ) := by
    change q = (t : ℚ) / r at hq
    rw [← Rat.num_div_den q] at hq
    have hq₂ : (a : ℚ) / (b : ℚ) = (t : ℚ) / r := by simpa [a,b] using hq
    have hrr : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
    have hmul := (div_eq_div_iff hde hrr).mp hq₂
    rw [mul_comm (t : ℚ)] at hmul
    exact_mod_cast hmul
  have hs : b^2 * ((t : ℤ)^2 - (r : ℤ)^2) = (a^2-b^2) * (r : ℤ)^2 := by
    have hcs := congrArg (fun u : ℤ => u^2) hcross
    nlinarith [mul_pow a (r : ℤ) 2, mul_pow b (t : ℤ) 2]
  have hpre := (ShallitPosition.low_position_factors hne hp hw.1).2.2
  change 5^i ∣ ((t : ℤ) - (r : ℤ)).natAbs ∨ 5^i ∣ t+r at hpre
  have hf : 5^i ∣ distSq t r := by
    rw [distSq_factors]
    exact hpre.elim (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)
  have hf' : (5 : ℤ)^i ∣ (t : ℤ)^2 - (r : ℤ)^2 := by
    exact (Int.natAbs_dvd_natAbs).mp (by simpa [distSq,Int.natAbs_pow] using hf)
  have hprod : (5 : ℤ)^i ∣ (a^2-b^2) * (r : ℤ)^2 := by
    rw [← hs]
    exact dvd_mul_of_dvd_right hf' _
  have hprod' : (5 : ℕ)^i ∣ (a^2-b^2).natAbs * r^2 := by
    have hh := (Int.natAbs_dvd_natAbs).mpr hprod
    simpa [Int.natAbs_mul, Int.natAbs_pow] using hh
  have hcop : Nat.Coprime (5^i) (r^2) := by
    change Nat.Coprime (5^i) ((2^k)^2)
    rw [← pow_mul]
    exact Nat.Coprime.pow _ _ (by decide)
  exact (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < (5 : Nat)))).trans
    (Nat.le_of_dvd ha (hcop.dvd_of_dvd_mul_right hprod'))


/-- An eventually linear window lower bound for every witness for the
frozen predicate, conditional on the stated Subspace Theorem instance. -/
theorem window_eventually_linear (htheorem : SubspaceRatios) :
    ∃ K : Nat, ∀ k t i w : Nat, K ≤ k → 0 < t →
      (¬ ∃ j : Nat, t = 2^j) →
      List.Perm (Nat.digits 10 (2^(2*k))) (Nat.digits 10 (t^2)) →
      ShallitPosition.sameOutside (2^(2*k)) (t^2) i w →
      k < 5*w := by
  obtain ⟨Q, hQ⟩ := htheorem
  let height : ℚ → Nat := fun q => ((q.num : ℤ)^2 - (q.den : ℤ)^2).natAbs
  let M := Q.sup height
  refine ⟨max 40 (20*M+1), ?_⟩
  intro k t i w hk ht hnot hp hw
  by_contra! hsmall
  have hne : t ≠ 2^k := fun h => hnot ⟨k,h⟩
  have h40 : 40 ≤ k := (le_max_left _ _).trans hk
  have hlarge : 20*M+1 ≤ k := (le_max_right _ _).trans hk
  let q : ℚ := (t : ℚ) / (2^k : Nat)
  have hq : q ∈ Q := hQ t (2^k) ht (by positivity) (product_small h40 hsmall hne hp hw)
  have hi : i ≤ M :=
    (fixed_ratio_position (q := q) rfl ht hne hp hw).trans (Finset.le_sup (f := height) hq)
  have hgap := ShallitPosition.high_position_bound hne hw.2
  have hpows : (2 : Nat)^k ≤ 2*2^k - 1 := by
    have hpos : 0 < (2 : Nat)^k := by positivity
    omega
  have hten : (10 : Nat)^(i+w) ≤ 2^(4*(i+w)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hineq : k < 4*(i+w) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mp
      ((hpows.trans_lt hgap).trans_le hten)
  omega

#print axioms window_eventually_linear

end ShallitLinearWindow
