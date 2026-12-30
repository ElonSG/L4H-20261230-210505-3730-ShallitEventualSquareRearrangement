import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

namespace ShallitSeparatedSwap

/-- Normalized larger decimal term and original square in a two-position swap. -/
def x (h : ℕ) : ℚ := -(10 : ℚ)^h

def y (d : ℚ) (k i : ℕ) : ℚ := (4 : ℚ)^k / (d * (10 : ℚ)^i)

structure Relation where
  a : ℤ
  b : ℤ
  value : ℚ

def Relation.Proper (R : Relation) : Prop := R.a ≠ 0 ∨ R.b ≠ 0

def Relation.Holds (R : Relation) (d : ℚ) (k i h : ℕ) : Prop :=
  x h ^ R.a * y d k i ^ R.b = R.value

private theorem val2x (h : ℕ) : padicValRat 2 (x h) = h := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  simp only [x, padicValRat.neg, padicValRat.pow (10 : ℚ)]
  have h10 : padicValRat 2 (10 : ℚ) = 1 := by
    have he : (10 : ℚ) = 2 * 5 := by norm_num
    rw [he, padicValRat.mul (by norm_num) (by norm_num)]
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    have h2 : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (p:=2) (by decide)
    have h5 : padicValRat 2 (5 : ℚ) = 0 := by
      change padicValRat 2 ((5 : ℕ) : ℚ) = 0
      rw [padicValRat.of_nat, padicValNat_primes (by decide : 2 ≠ 5)]
      rfl
    omega
  rw [h10, mul_one]

private theorem val5x (h : ℕ) : padicValRat 5 (x h) = h := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  simp only [x, padicValRat.neg, padicValRat.pow (10 : ℚ)]
  have h10 : padicValRat 5 (10 : ℚ) = 1 := by
    have he : (10 : ℚ) = 5 * 2 := by norm_num
    rw [he, padicValRat.mul (by norm_num) (by norm_num)]
    let : Fact (Nat.Prime 2) := ⟨by decide⟩
    have h5 : padicValRat 5 (5 : ℚ) = 1 := padicValRat.self (p:=5) (by decide)
    have h2 : padicValRat 5 (2 : ℚ) = 0 := by
      change padicValRat 5 ((2 : ℕ) : ℚ) = 0
      rw [padicValRat.of_nat, padicValNat_primes (by decide : 5 ≠ 2)]
      rfl
    omega
  rw [h10, mul_one]

private theorem val2y {d : ℚ} (hd : d ≠ 0) (k i : ℕ) :
    padicValRat 2 (y d k i) = 2*(k : ℤ)-padicValRat 2 d-i := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  rw [y, padicValRat.div (by positivity) (mul_ne_zero hd (by positivity)),
    padicValRat.mul hd (by positivity), padicValRat.pow (4 : ℚ),
    padicValRat.pow (10 : ℚ)]
  have h4 : padicValRat 2 (4 : ℚ) = 2 := by
    have he : (4 : ℚ) = 2^2 := by norm_num
    rw [he, padicValRat.pow]
    have hh : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (p:=2) (by decide)
    rw [hh]
    norm_num
  have h10 : padicValRat 2 (10 : ℚ) = 1 := by
    have he : (10 : ℚ) = 2 * 5 := by norm_num
    rw [he, padicValRat.mul (by norm_num) (by norm_num)]
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    have h2 : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (p:=2) (by decide)
    have h5 : padicValRat 2 (5 : ℚ) = 0 := by
      change padicValRat 2 ((5 : ℕ) : ℚ) = 0
      rw [padicValRat.of_nat, padicValNat_primes (by decide : 2 ≠ 5)]
      rfl
    omega
  rw [h4, h10]
  ring

private theorem val5y {d : ℚ} (hd : d ≠ 0) (k i : ℕ) :
    padicValRat 5 (y d k i) = -padicValRat 5 d-i := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [y, padicValRat.div (by positivity) (mul_ne_zero hd (by positivity)),
    padicValRat.mul hd (by positivity), padicValRat.pow (4 : ℚ),
    padicValRat.pow (10 : ℚ)]
  have h4 : padicValRat 5 (4 : ℚ) = 0 := by
    let : Fact (Nat.Prime 2) := ⟨by decide⟩
    have he : (4 : ℚ) = 2^2 := by norm_num
    have ho : padicValRat 5 (2 : ℚ) = 0 := by
      change padicValRat 5 ((2 : ℕ) : ℚ) = 0
      rw [padicValRat.of_nat, padicValNat_primes (by decide : 5 ≠ 2)]
      rfl
    rw [he, padicValRat.pow, ho, mul_zero]
  have h10 : padicValRat 5 (10 : ℚ) = 1 := by
    have he : (10 : ℚ) = 5 * 2 := by norm_num
    rw [he, padicValRat.mul (by norm_num) (by norm_num)]
    let : Fact (Nat.Prime 2) := ⟨by decide⟩
    have h5 : padicValRat 5 (5 : ℚ) = 1 := padicValRat.self (p:=5) (by decide)
    have h2 : padicValRat 5 (2 : ℚ) = 0 := by
      change padicValRat 5 ((2 : ℕ) : ℚ) = 0
      rw [padicValRat.of_nat, padicValNat_primes (by decide : 5 ≠ 2)]
      rfl
    omega
  rw [h4, h10]
  ring

theorem relation_difference {R : Relation} {d : ℚ} (hd : d ≠ 0) {k i h : ℕ}
    (hR : R.Holds d k i h) :
    R.b * (2*(k : ℤ)-padicValRat 2 d+padicValRat 5 d) =
      padicValRat 2 R.value - padicValRat 5 R.value := by
  have hx : x h ≠ 0 := by unfold x; exact neg_ne_zero.mpr (by positivity)
  have hy : y d k i ≠ 0 := by unfold y; exact div_ne_zero (by positivity) (mul_ne_zero hd (by positivity))
  have h₂ := congrArg (padicValRat 2) hR
  have h₅ := congrArg (padicValRat 5) hR
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [padicValRat.mul (zpow_ne_zero _ hx) (zpow_ne_zero _ hy),
    padicValRat.zpow, padicValRat.zpow, val2x, val2y hd] at h₂
  rw [padicValRat.mul (zpow_ne_zero _ hx) (zpow_ne_zero _ hy),
    padicValRat.zpow, padicValRat.zpow, val5x, val5y hd] at h₅
  nlinarith

theorem relation_bound {R : Relation} (hRp : R.Proper) {d : ℚ} (hd : d ≠ 0) :
    ∃ K : ℕ, ∀ k i h : ℕ, 5*h+5 ≥ k → K ≤ k → ¬R.Holds d k i h := by
  by_cases hb : R.b = 0
  · have ha : R.a ≠ 0 := hRp.resolve_right (fun h => h hb)
    refine ⟨5*(padicValRat 2 R.value).natAbs+6, ?_⟩
    intro k i h hh hk hR
    have h₂ := congrArg (padicValRat 2) hR
    let : Fact (Nat.Prime 2) := ⟨by decide⟩
    simp only [hb, zpow_zero, mul_one, padicValRat.zpow, val2x] at h₂
    have hn := congrArg Int.natAbs h₂
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hn
    have ha_pos : 0 < R.a.natAbs := Nat.pos_of_ne_zero (by simpa using ha)
    have he := Nat.le_mul_of_pos_left h ha_pos
    omega
  · let D := padicValRat 2 R.value - padicValRat 5 R.value
    let E := -padicValRat 2 d+padicValRat 5 d
    refine ⟨D.natAbs+E.natAbs+1, ?_⟩
    intro k i h _ hk hR
    have hdiff := relation_difference hd hR
    have hd' : R.b * (2*(k : ℤ)+E) = D := by
      dsimp [D,E]
      nlinarith
    have hn := congrArg Int.natAbs hd'
    rw [Int.natAbs_mul] at hn
    have hb_pos : 0 < R.b.natAbs := Nat.pos_of_ne_zero (by simpa using hb)
    have hlt : (D.natAbs : ℤ) < 2*(k : ℤ)+E := by omega
    have hnat : D.natAbs < (2*(k : ℤ)+E).natAbs := by omega
    have he := Nat.le_mul_of_pos_left (2*(k : ℤ)+E).natAbs hb_pos
    omega

#print axioms relation_bound

/-- For fixed coefficient d, the normalized two-term points escape every
finite union of proper multiplicative relations as k grows and h ≥ k/5 − 1. -/
theorem escapes_finite_relations {d : ℚ} (hd : d ≠ 0) (rs : Finset Relation)
    (hproper : ∀ R ∈ rs, R.Proper) :
    ∃ K : ℕ, ∀ k i h : ℕ, 5*h+5 ≥ k → K ≤ k →
      ∀ R ∈ rs, ¬R.Holds d k i h := by
  classical
  let bound (R : Relation) : Nat :=
    if hr : R.Proper then Classical.choose (relation_bound hr hd) else 0
  refine ⟨rs.sup bound, ?_⟩
  intro k i h hh hk R hR
  have hk' : bound R ≤ k := (Finset.le_sup (f := bound) hR).trans hk
  have hk'' : Classical.choose (relation_bound (hproper R hR) hd) ≤ k := by
    simpa [bound, hproper R hR] using hk'
  exact Classical.choose_spec (relation_bound (hproper R hR) hd) k i h hh hk''

#print axioms escapes_finite_relations
end ShallitSeparatedSwap
