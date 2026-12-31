import Target
import Mathlib

namespace ShallitParity

/-- Separate decimal digits at even and odd positions, counting from the units digit. -/
def splitParity : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | d :: ds =>
    let p := splitParity ds
    (d :: p.2, p.1)

private theorem cast_ofDigits (ds : List ℕ) :
    ((Nat.ofDigits 10 ds : ℕ) : ZMod 11) =
      (splitParity ds).1.sum - (splitParity ds).2.sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [Nat.ofDigits_cons, Nat.cast_add, Nat.cast_mul, splitParity,
      List.sum_cons, Nat.cast_ofNat]
    rw [ih, show (10 : ZMod 11) = -1 by decide]
    ring

private theorem no_neg_pow_four_square (k t : ℕ) :
    (t : ZMod 11) ^ 2 ≠ -(4 : ZMod 11) ^ k := by
  intro ht
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hpow : (4 : ZMod 11) ^ k = ((2 : ZMod 11) ^ k) ^ 2 := by
    rw [show (4 : ZMod 11) = (2 : ZMod 11) ^ 2 by decide, pow_right_comm]
  have hne : (2 : ZMod 11) ^ k ≠ 0 := pow_ne_zero _ (by decide)
  have hres : ((t : ZMod 11) / (2 : ZMod 11) ^ k) ^ 2 = -1 := by
    rw [div_pow, ht, hpow, neg_div, div_self (pow_ne_zero _ hne)]
  exact (show ∀ z : ZMod 11, z ^ 2 ≠ -1 by decide) _ hres

/-- A rearrangement interchanging the multiset of even-position digits
with that of odd-position digits cannot give a square. -/
theorem no_square_from_parity_swap (k t : ℕ)
    (heven : List.Perm (splitParity (Nat.digits 10 (4 ^ k))).1
      (splitParity (Nat.digits 10 (t ^ 2))).2)
    (hodd : List.Perm (splitParity (Nat.digits 10 (4 ^ k))).2
      (splitParity (Nat.digits 10 (t ^ 2))).1) : False := by
  have hs := cast_ofDigits (Nat.digits 10 (4 ^ k))
  have ht := cast_ofDigits (Nat.digits 10 (t ^ 2))
  rw [Nat.ofDigits_digits, Nat.cast_pow, Nat.cast_ofNat] at hs
  rw [Nat.ofDigits_digits, Nat.cast_pow, ← hodd.sum_eq, ← heven.sum_eq] at ht
  exact no_neg_pow_four_square k t (by rw [ht, hs]; ring)

/-- The numeric value of an odd block rotation in an even-length decimal string
of a power of four cannot be any square. In the least-significant-first decimal
list, this covers interchanging any two contiguous odd-length blocks. -/
theorem odd_rotation_not_square (k t : ℕ) (left right : List ℕ)
    (hs : Nat.digits 10 (4 ^ k) = left ++ right)
    (hl : Odd left.length) (hr : Odd right.length) :
    Nat.ofDigits 10 (right ++ left) ≠ t ^ 2 := by
  intro ht
  have hp (l : List ℕ) (h : Odd l.length) : (10 : ZMod 11) ^ l.length = -1 := by
    rw [show (10 : ZMod 11) = -1 by decide, h.neg_one_pow]
  have hfour : (4 ^ k : ℕ) = Nat.ofDigits 10 (left ++ right) := by
    rw [← hs, Nat.ofDigits_digits]
  have heq := congrArg (fun n : ℕ => (n : ZMod 11)) hfour
  have hrotate := congrArg (fun n : ℕ => (n : ZMod 11)) ht
  simp only [Nat.ofDigits_append, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    hp left hl, hp right hr] at heq hrotate
  exact no_neg_pow_four_square k t (by rw [← hrotate, heq]; ring)

-- A shift is supplied by its canonical offset, from zero through length minus one.
theorem odd_rotate_not_square (k t shift : ℕ)
    (hlen : Even (Nat.digits 10 (4 ^ k)).length)
    (hshift : Odd shift) (hlt : shift < (Nat.digits 10 (4 ^ k)).length) :
    Nat.ofDigits 10 ((Nat.digits 10 (4 ^ k)).rotate shift) ≠ t ^ 2 := by
  let ds := Nat.digits 10 (4 ^ k)
  change Nat.ofDigits 10 (ds.rotate shift) ≠ t ^ 2
  rw [List.rotate_eq_drop_append_take hlt.le]
  apply odd_rotation_not_square k t (ds.take shift) (ds.drop shift) (List.take_append_drop shift ds).symm
  · have hle : shift ≤ ds.length := hlt.le
    simpa [Nat.min_eq_left hle] using hshift
  · rw [List.length_drop]
    have ⟨m, hm⟩ := hlen
    have ⟨j, hj⟩ := hshift
    have hlen' : ds.length = m + m := hm
    exact ⟨m - j - 1, by omega⟩

#print axioms odd_rotate_not_square
private theorem cast_reverse (l : List ℕ) :
    ((Nat.ofDigits 10 l.reverse : ℕ) : ZMod 11) =
      (-1 : ZMod 11) ^ (l.length + 1) * ((Nat.ofDigits 10 l : ℕ) : ZMod 11) := by
  induction l with
  | nil => simp [Nat.ofDigits]
  | cons d l ih =>
    rw [List.reverse_cons, Nat.ofDigits_append, Nat.ofDigits_singleton, Nat.ofDigits_cons]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, List.length_reverse,
      List.length_cons, ih, show (10 : ZMod 11) = -1 by decide]
    rw [show l.length + 1 + 1 = l.length + 2 by omega, pow_add _ _ 2,
      show (-1 : ZMod 11) ^ 2 = 1 by decide, mul_one, pow_succ (-1 : ZMod 11)]
    ring

/-- Reversing any even-length decimal expansion of a power of four cannot yield a square. -/
theorem even_length_reverse_not_square (k t : ℕ)
    (hlen : Even (Nat.digits 10 (4 ^ k)).length) :
    Nat.ofDigits 10 (Nat.digits 10 (4 ^ k)).reverse ≠ t ^ 2 := by
  intro ht
  have heq := cast_reverse (Nat.digits 10 (4 ^ k))
  have hh : Odd ((Nat.digits 10 (4 ^ k)).length + 1) := hlen.add_one
  rw [ht, Nat.ofDigits_digits, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    hh.neg_one_pow, neg_one_mul] at heq
  exact no_neg_pow_four_square k t heq

#print axioms even_length_reverse_not_square

#print axioms no_square_from_parity_swap
#print axioms odd_rotation_not_square

end ShallitParity
