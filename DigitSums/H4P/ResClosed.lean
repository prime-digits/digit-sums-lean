import Mathlib
import DigitSums.H4P.Resonant
import DigitSums.H4P.Rational

/-!
# `H4P.ResClosed`: `cor:res` integer count and the `g = 1` case, exactly as stated in `H4P.Spec`

`H4P/Spec.lean` is not edited. The two theorems below have, by `type_of%`, exactly the types of
`H4P.Spec.res_integers` and `H4P.Spec.res_coprime`, and are proved without `sorry`:

* `res_integers_closed`: the resonant law for integers, integer-valued `P ∈ ℚ[x]`, power-saving
  error (gaps M3 + M5).
* `res_coprime_closed`: `g = 1`, integers (`ℚ[x]`) and primes (`ℤ[x]`), power-saving errors
  (gaps M3 + M4).
-/

namespace H4P.Spec

theorem res_integers_closed : type_of% @H4P.Spec.res_integers :=
  fun b hb P hP hd hlead D hD m hm a =>
    res_integers_of_Z b m hm a (fun Q hQd hQl => res_integers_Z b hb Q hQd hQl m hm a)
      P hP hd hlead D hD

theorem res_coprime_closed : type_of% @H4P.Spec.res_coprime :=
  res_coprime_full

end H4P.Spec

#print axioms H4P.Spec.res_integers_closed
#print axioms H4P.Spec.res_coprime_closed
