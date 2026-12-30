import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.List.Perm.Basic

def shallitSquare (n : ℕ) : Prop :=
  ∃ t : ℕ, 0 < t ∧ (¬ ∃ j : ℕ, t = 2 ^ j) ∧
    List.Perm (Nat.digits 10 (2 ^ n)) (Nat.digits 10 (t ^ 2))

def wishpool_target_prop : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 ∣ n → shallitSquare n
