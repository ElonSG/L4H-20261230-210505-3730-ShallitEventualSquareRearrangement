import WindowSubspace
import SwapRelations

namespace ShallitSeparatedSwap

/-- A two-position exchange gives this square difference with $d$ the signed
difference of the two original digits and $h$ their distance. -/
def swapDifference (d : ℤ) (k t i h : ℕ) : Prop :=
  (t : ℤ)^2 - (4 : ℤ)^k = d * (10 : ℤ)^i * (1 - (10 : ℤ)^h)

/-- Consequence of the Corvaja–Zannier dominant-term theorem on the normalized
equation: for each nonzero signed digit difference, the indicated square
points at large exponent lie in finitely many proper multiplicative relations. -/
def DominantSquareCover : Prop :=
  ∀ d : ℤ, d ≠ 0 → d.natAbs ≤ 9 →
    ∃ K : ℕ, ∃ rs : Finset Relation, (∀ R ∈ rs, R.Proper) ∧
      ∀ k t i h : ℕ, K ≤ k → 0 < t → 5*h+5 ≥ k →
        2*i ≤ k+2 → i+h ≤ 2*k → swapDifference d k t i h →
        ∃ R ∈ rs, R.Holds d k i h

private theorem position_bound {k t i w : ℕ}
    (hne : t ≠ 2^k)
    (hp : List.Perm (Nat.digits 10 (2^(2*k))) (Nat.digits 10 (t^2)))
    (hw : ShallitPosition.sameOutside (2^(2*k)) (t^2) i w) :
    2*i ≤ k+2 := by
  have H := ShallitPosition.low_position_bound hne hp hw.1
  have htwo : (2 : ℕ)^(2*i) ≤ 5^i := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hpow : (2 : ℕ)^(2*i) < 2^(k+3) := calc
    2^(2*i) ≤ 5^i := htwo
    _ ≤ 2^((i+1)/2)*5^i := Nat.le_mul_of_pos_left _ (by positivity)
    _ < 5*2^k := H
    _ ≤ 2^(k+3) := by
      simp [pow_add, mul_comm]
  have he := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hpow
  omega

private theorem upper_changed_index {k n : ℕ}
    (hn : n < (Nat.digits 10 (2^(2*k))).length) : n ≤ 2*k := by
  have hl := (Nat.lt_digits_length_iff (by decide : 1 < (10 : ℕ)) _).mp hn
  have hr : (2 : ℕ)^(2*k) ≤ 10^(2*k) := Nat.pow_le_pow_left (by decide) _
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (10 : ℕ))).mp (hl.trans hr)

/-- Given the two explicit literature inputs, no differing pair of decimal
positions can be swapped to give a witness when the exponent is large enough. -/
theorem eventually_no_two_position_swap
    (hlinear : ShallitLinearWindow.SubspaceRatios) (hcover : DominantSquareCover) :
    ∃ K : ℕ, ∀ k t i h : ℕ, K ≤ k → 0 < t →
      (¬ ∃ j : ℕ, t = 2^j) →
      List.Perm (Nat.digits 10 (2^(2*k))) (Nat.digits 10 (t^2)) →
      ShallitPosition.sameOutside (2^(2*k)) (t^2) i (h+1) →
      i+h < (Nat.digits 10 (2^(2*k))).length →
      ∀ d : ℤ, d ≠ 0 → d.natAbs ≤ 9 → ¬swapDifference d k t i h := by
  classical
  have each (d : ℤ) (hd : d ≠ 0) (hsmall : d.natAbs ≤ 9) :
      ∃ N : ℕ, ∀ k t i h : ℕ, N ≤ k → 0 < t → 5*h+5 ≥ k →
        2*i ≤ k+2 → i+h ≤ 2*k → ¬swapDifference d k t i h := by
    obtain ⟨K, rs, hs, hc⟩ := hcover d hd hsmall
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    obtain ⟨M, hm⟩ := escapes_finite_relations hdq rs hs
    refine ⟨max K M, ?_⟩
    intro k t i h hk ht hh hi hij hswap
    obtain ⟨R, hR, he⟩ := hc k t i h ((le_max_left _ _).trans hk) ht hh hi hij hswap
    exact hm k i h hh ((le_max_right _ _).trans hk) R hR he
  let ds := (Finset.Icc (-9 : ℤ) 9).erase 0
  have dcond (d : ℤ) (hd : d ∈ ds) : d ≠ 0 ∧ d.natAbs ≤ 9 := by
    simp only [ds, Finset.mem_erase, Finset.mem_Icc] at hd
    omega
  let bound (d : ℤ) : ℕ :=
    if hd : d ∈ ds then Classical.choose (each d (dcond d hd).1 (dcond d hd).2) else 0
  obtain ⟨L, hL⟩ := ShallitLinearWindow.window_eventually_linear hlinear
  refine ⟨max L (ds.sup bound), ?_⟩
  intro k t i h hk ht hp hperm hwin hin d hd hsmall
  have hm : d ∈ ds := by
    simp only [ds, Finset.mem_erase, Finset.mem_Icc]
    omega
  have hwall : k < 5*(h+1) := hL k t i (h+1) ((le_max_left _ _).trans hk) ht hp hperm hwin
  have hb : bound d ≤ k := (Finset.le_sup (f := bound) hm).trans ((le_max_right _ _).trans hk)
  have hbound : Classical.choose (each d (dcond d hm).1 (dcond d hm).2) ≤ k := by
    simpa [bound, hm] using hb
  exact Classical.choose_spec (each d (dcond d hm).1 (dcond d hm).2) k t i h
    hbound ht (by omega) (position_bound (fun he => hp ⟨k,he⟩) hperm hwin) (upper_changed_index hin)

#print axioms eventually_no_two_position_swap
end ShallitSeparatedSwap
