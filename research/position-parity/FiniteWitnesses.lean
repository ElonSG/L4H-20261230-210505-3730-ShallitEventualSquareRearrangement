import Target
import Mathlib

namespace ShallitFiniteWitnesses

private theorem certify (n t k : ℕ) (hlo : 2 ^ k < t) (hhi : t < 2 ^ (k + 1))
    (hperm : List.Perm (Nat.digits 10 (2 ^ n)) (Nat.digits 10 (t ^ 2))) :
    shallitSquare n := by
  refine ⟨t, (Nat.zero_le _).trans_lt hlo, ?_, hperm⟩
  rintro ⟨j, rfl⟩
  by_cases hj : j ≤ k
  · exact hlo.not_ge (Nat.pow_le_pow_right (by decide) hj)
  · exact hhi.not_ge (Nat.pow_le_pow_right (by decide) (by omega))

private theorem certifyEven (m t k : ℕ) (hlo : 2 ^ k < t) (hhi : t < 2 ^ (k + 1))
    (hperm : List.Perm (Nat.digits 10 ((2 ^ m) ^ 2)) (Nat.digits 10 (t ^ 2))) :
    shallitSquare (m * 2) := by
  apply certify (m * 2) t k hlo hhi
  rw [pow_mul]
  exact hperm

theorem exp226 : shallitSquare 226 :=
  certify 226 10384593717069655257060992623528678 112 (by decide) (by decide) (by decide)

theorem exp244 : shallitSquare 244 :=
  certify 244 5316911983139663491615228241070983047 121 (by decide) (by decide) (by decide)

theorem exp248 : shallitSquare 248 :=
  certify 248 21267647932558653966460912964482075481 123 (by decide) (by decide) (by decide)

theorem exp254 : shallitSquare 254 :=
  certify 254 170141183460469231731687303715795114979 126 (by decide) (by decide) (by decide)

theorem exp256 : shallitSquare 256 :=
  certify 256 340282366920938463463374607431765306148 127 (by decide) (by decide) (by decide)

theorem exp258 : shallitSquare 258 :=
  certifyEven 129 680564733841876926926749214863539921016 129 (by decide) (by decide) (by decide)

theorem exp260 : shallitSquare 260 :=
  certifyEven 130 1361129467683753853853498429727119527843 130 (by decide) (by decide) (by decide)

theorem exp268 : shallitSquare 268 :=
  certifyEven 134 21778071482940061661655974875633177047469 134 (by decide) (by decide) (by decide)

theorem exp270 : shallitSquare 270 :=
  certifyEven 135 43556142965880123323311949751266323447312 134 (by decide) (by decide) (by decide)

theorem exp274 : shallitSquare 274 :=
  certifyEven 137 174224571863520493293247799005065316985785 136 (by decide) (by decide) (by decide)

theorem exp276 : shallitSquare 276 :=
  certifyEven 138 348449143727040986586495598010130620557385 137 (by decide) (by decide) (by decide)

theorem exp278 : shallitSquare 278 :=
  certifyEven 139 696898287454081973172991196020261282598600 138 (by decide) (by decide) (by decide)

#print axioms exp226
#print axioms exp244
#print axioms exp248
#print axioms exp254
#print axioms exp256
#print axioms exp258
#print axioms exp260
#print axioms exp268
#print axioms exp270
#print axioms exp274
#print axioms exp276
#print axioms exp278

end ShallitFiniteWitnesses
