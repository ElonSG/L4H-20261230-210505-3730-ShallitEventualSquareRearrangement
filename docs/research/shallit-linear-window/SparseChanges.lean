import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace ShallitSparseChanges

/-- Difference of the valuations at 2 and 5, which cancels each decimal power. -/
def delta (q : ℚ) : ℤ := padicValRat 2 q - padicValRat 5 q

private theorem delta_mul {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    delta (x*y) = delta x + delta y := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  unfold delta
  simp only [padicValRat.mul hx hy]
  ring

private theorem delta_zpow (q : ℚ) (e : ℤ) :
    delta (q^e) = e * delta q := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  unfold delta
  simp only [padicValRat.zpow]
  ring

private theorem delta_div {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    delta (x/y) = delta x - delta y := by
  rw [div_eq_mul_inv, delta_mul hx (inv_ne_zero hy), ← zpow_neg_one, delta_zpow]
  ring

private theorem delta_pow (q : ℚ) (e : ℕ) :
    delta (q^e) = (e : ℤ) * delta q := by
  rw [← zpow_natCast, delta_zpow]

private lemma delta_ten : delta 10 = 0 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ht : (10 : ℚ) = 2*5 := by norm_num
  have h22 : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (p := 2) (by decide)
  have h55 : padicValRat 5 (5 : ℚ) = 1 := padicValRat.self (p := 5) (by decide)
  have h25 : padicValRat 2 (5 : ℚ) = 0 := by
    change padicValRat 2 ((5 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat, padicValNat_primes (by decide : 2 ≠ 5)]
    rfl
  have h52 : padicValRat 5 (2 : ℚ) = 0 := by
    change padicValRat 5 ((2 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat, padicValNat_primes (by decide : 5 ≠ 2)]
    rfl
  unfold delta
  rw [ht, padicValRat.mul (by norm_num) (by norm_num),
    padicValRat.mul (by norm_num) (by norm_num), h22, h55, h25, h52]
  decide

private lemma delta_four : delta 4 = 2 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have he : (4 : ℚ) = 2^2 := by norm_num
  have h22 : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (p := 2) (by decide)
  have h52 : padicValRat 5 (2 : ℚ) = 0 := by
    change padicValRat 5 ((2 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat, padicValNat_primes (by decide : 5 ≠ 2)]
    rfl
  rw [he, delta_pow]
  unfold delta
  rw [h22, h52]
  decide

private theorem delta_prod {ι : Type} (S : Finset ι) (v : ι → ℚ)
    (hv : ∀ j ∈ S, v j ≠ 0) :
    delta (∏ j ∈ S, v j) = ∑ j ∈ S, delta (v j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [delta]
  | @insert a S ha ih =>
    have hz : (∏ j ∈ S, v j) ≠ 0 := Finset.prod_ne_zero_iff.mpr
      (fun j hj => hv j (Finset.mem_insert_of_mem hj))
    rw [Finset.prod_insert ha, Finset.sum_insert ha, delta_mul (hv a (Finset.mem_insert_self a S)) hz]
    rw [ih (fun j hj => hv j (Finset.mem_insert_of_mem hj))]

/-- A monomial equation among terms normalized by the original square. -/
theorem top_normalized_relation {ι : Type} (S : Finset ι)
    (d : ι → ℚ) (i : ι → ℕ) (a : ι → ℤ) (k : ℕ) (C : ℚ)
    (hd : ∀ j ∈ S, d j ≠ 0)
    (hR : (∏ j ∈ S, (d j * (10 : ℚ)^(i j) / (4 : ℚ)^k)^(a j)) = C) :
    (∑ j ∈ S, a j * delta (d j)) - (2*(k : ℤ)) * (∑ j ∈ S, a j) = delta C := by
  have h := congrArg delta hR
  rw [delta_prod] at h
  · rw [← h, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [delta_zpow, delta_div (mul_ne_zero (hd j hj) (by positivity)) (by positivity),
      delta_mul (hd j hj) (by positivity), delta_pow, delta_pow, delta_four, delta_ten]
    ring
  · intro j hj
    exact zpow_ne_zero _ (div_ne_zero (mul_ne_zero (hd j hj) (by positivity)) (by positivity))


private theorem relation_growth {A B : ℤ} (hA : A ≠ 0) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (2*(k : ℤ))*A ≠ B := by
  refine ⟨B.natAbs+1, ?_⟩
  intro k hk he
  have h := congrArg Int.natAbs he
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at h
  have hAp : 0 < A.natAbs := Nat.pos_of_ne_zero (by simpa using hA)
  have hle := Nat.le_mul_of_pos_right (2*k) hAp
  change 2*k*A.natAbs = B.natAbs at h
  omega

structure UpperRelation (m : ℕ) where
  exponents : Fin m → ℤ
  value : ℚ

def UpperRelation.Relevant {m : ℕ} (R : UpperRelation m) : Prop :=
  (∑ j, R.exponents j) ≠ 0

def UpperRelation.Holds {m : ℕ} (R : UpperRelation m)
    (d : Fin m → ℚ) (i : Fin m → ℕ) (k : ℕ) : Prop :=
  (∏ j, (d j * (10 : ℚ)^(i j) / (4 : ℚ)^k)^(R.exponents j)) = R.value

theorem upper_escape {m : ℕ} (d : Fin m → ℚ) (hd : ∀ j, d j ≠ 0)
    (R : UpperRelation m) (hR : R.Relevant) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i : Fin m → ℕ, ¬R.Holds d i k := by
  let A := ∑ j, R.exponents j
  let B := (∑ j, R.exponents j * delta (d j)) - delta R.value
  obtain ⟨K, hK⟩ := relation_growth (A := A) (B := B) hR
  refine ⟨K, ?_⟩
  intro k hk i he
  have hp := top_normalized_relation Finset.univ d i R.exponents k R.value
    (fun j _ => hd j) he
  apply hK k hk
  dsimp [A,B]
  linarith

/-- Relations among decimal terms normalized by the lowest changed digit and
one additional term for the original square. -/
theorem bottom_normalized_relation {ι : Type} (S : Finset ι)
    {d₀ : ℚ} (hd₀ : d₀ ≠ 0)
    (d : ι → ℚ) (gap : ι → ℕ) (a : ι → ℤ) (k i : ℕ)
    (b : ℤ) (C : ℚ)
    (hd : ∀ j ∈ S, d j ≠ 0)
    (hR : (∏ j ∈ S, (d j / d₀ * (10 : ℚ)^(gap j))^(a j)) *
      ((4 : ℚ)^k / (d₀ * (10 : ℚ)^i))^b = C) :
    (∑ j ∈ S, a j * (delta (d j) - delta d₀)) +
      b * (2*(k : ℤ) - delta d₀) = delta C := by
  have hn : ∀ j ∈ S, (d j / d₀ * (10 : ℚ)^(gap j))^(a j) ≠ 0 :=
    fun j hj => zpow_ne_zero _ (mul_ne_zero (div_ne_zero (hd j hj) hd₀) (by positivity))
  have h := congrArg delta hR
  rw [delta_mul (Finset.prod_ne_zero_iff.mpr hn)
    (zpow_ne_zero _ (div_ne_zero (by positivity) (mul_ne_zero hd₀ (by positivity)))),
    delta_prod S _ hn] at h
  rw [← h, delta_zpow, delta_div (by positivity) (mul_ne_zero hd₀ (by positivity)),
    delta_mul hd₀ (by positivity), delta_pow (4 : ℚ), delta_pow (10 : ℚ),
    delta_four, delta_ten, mul_zero, add_zero]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [delta_zpow, delta_mul (div_ne_zero (hd j hj) hd₀) (by positivity),
      delta_pow, delta_ten, delta_div (hd j hj) hd₀, mul_zero, add_zero]
  · ring

structure LowerRelation (m : ℕ) where
  exponents : Fin m → ℤ
  squareExponent : ℤ
  value : ℚ

def LowerRelation.Holds {m : ℕ} (R : LowerRelation m) (d₀ : ℚ)
    (d : Fin m → ℚ) (gap : Fin m → ℕ) (i k : ℕ) : Prop :=
  (∏ j, (d j / d₀ * (10 : ℚ)^(gap j))^(R.exponents j)) *
    ((4 : ℚ)^k / (d₀ * (10 : ℚ)^i))^R.squareExponent = R.value

theorem lower_escape {m : ℕ} {d₀ : ℚ} (hd₀ : d₀ ≠ 0)
    (d : Fin m → ℚ) (hd : ∀ j, d j ≠ 0)
    (R : LowerRelation m) (hR : R.squareExponent ≠ 0) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i : ℕ, ∀ gap : Fin m → ℕ, ¬R.Holds d₀ d gap i k := by
  let A := R.squareExponent
  let B := delta R.value - (∑ j, R.exponents j * (delta (d j) - delta d₀)) +
    A * delta d₀
  obtain ⟨K, hK⟩ := relation_growth (A := A) (B := B) hR
  refine ⟨K, ?_⟩
  intro k hk i gap he
  have hp := bottom_normalized_relation Finset.univ hd₀ d gap R.exponents k i
    R.squareExponent R.value (fun j _ => hd j) he
  apply hK k hk
  dsimp [A,B]
  nlinarith

#print axioms upper_escape
#print axioms lower_escape


theorem upper_escape_cover {m : ℕ} (d : Fin m → ℚ) (hd : ∀ j, d j ≠ 0)
    (S : Finset (UpperRelation m)) (hs : ∀ R ∈ S, R.Relevant) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i : Fin m → ℕ,
      ∀ R ∈ S, ¬R.Holds d i k := by
  classical
  let bound (R : UpperRelation m) : ℕ :=
    if hr : R.Relevant then Classical.choose (upper_escape d hd R hr) else 0
  refine ⟨S.sup bound, ?_⟩
  intro k hk i R hR
  have hbound : bound R ≤ k := (Finset.le_sup (f := bound) hR).trans hk
  have hK : Classical.choose (upper_escape d hd R (hs R hR)) ≤ k := by
    simpa [bound, hs R hR] using hbound
  exact Classical.choose_spec (upper_escape d hd R (hs R hR)) k hK i

theorem lower_escape_cover {m : ℕ} {d₀ : ℚ} (hd₀ : d₀ ≠ 0)
    (d : Fin m → ℚ) (hd : ∀ j, d j ≠ 0)
    (S : Finset (LowerRelation m)) (hs : ∀ R ∈ S, R.squareExponent ≠ 0) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ i : ℕ, ∀ gap : Fin m → ℕ,
      ∀ R ∈ S, ¬R.Holds d₀ d gap i k := by
  classical
  let bound (R : LowerRelation m) : ℕ :=
    if hr : R.squareExponent ≠ 0 then Classical.choose (lower_escape hd₀ d hd R hr) else 0
  refine ⟨S.sup bound, ?_⟩
  intro k hk i gap R hR
  have hbound : bound R ≤ k := (Finset.le_sup (f := bound) hR).trans hk
  have hK : Classical.choose (lower_escape hd₀ d hd R (hs R hR)) ≤ k := by
    simpa [bound, hs R hR] using hbound
  exact Classical.choose_spec (lower_escape hd₀ d hd R (hs R hR)) k hK i gap

#print axioms upper_escape_cover
#print axioms lower_escape_cover

end ShallitSparseChanges
