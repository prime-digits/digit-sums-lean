import DigitSums.H4P.SpecD5.Window

/-!
# H4P.SpecD5.WindowNodes — App. L lemmas behind `thm:window-autocorr`, first closures

Paper 4 v8, App. L (l.1455–1617). This file PROVES (no `sorry`, standard axioms only):
* `appJ_lin`  — `lem:appJ-lin` (exact window linearization, l.1488–1497), for every `Q ∈ ℤ[x]`,
  in the abstract form `m = b^μ`, `n = b^L`, `n ∣ m` (i.e. `μ ≥ L`);
* `appJ_top`  — `lem:appJ-top` (top-digit formula, l.1499–1508), quadratic `Q`, abstract form
  `p = b^{μ-L}`, `n = b^L`, `n² ∣ p` (i.e. `μ ≥ 3L`).
It does NOT prove `Spec_thm_window_autocorr`.
-/

open Polynomial

namespace H4P.SpecD5.WindowNodes

/-- **`lem:appJ-lin`**, abstract form. With `m = b^μ`, `n = b^L`, `n ∣ m` (`μ ≥ L`), `mn = b^ν`:
`Q(u + mt) mod mn = (Q(u) mod m) + m·((c(u) + κ(u) t) mod n)`, where
`c(u) = ⌊(Q(u) mod mn)/m⌋` and `κ(u) = Q'(u) mod n`. -/
theorem appJ_lin (m n : ℤ) (hm : 0 < m) (hn : 0 < n) (hnm : n ∣ m) (Q : ℤ[X]) (u t : ℤ) :
    Q.eval (u + m * t) % (m * n) =
      Q.eval u % m + m * ((Q.eval u % (m * n) / m + Q.derivative.eval u % n * t) % n) := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion Q u (m * t)
  obtain ⟨j, hj⟩ := hnm
  set R := Q.eval u with hRdef
  set D := Q.derivative.eval u with hDdef
  set c := R % (m * n) / m with hc
  set w := (c + D % n * t) % n with hw
  have hmn : 0 < m * n := mul_pos hm hn
  -- decompositions
  have h1 : R % (m * n) + m * n * (R / (m * n)) = R := by linarith [Int.mul_ediv_add_emod R (m * n)]
  have h2 : R % (m * n) % m + m * c = R % (m * n) := by linarith [Int.mul_ediv_add_emod (R % (m * n)) m]
  have h3 : R % (m * n) % m = R % m := Int.emod_emod_of_dvd R (Dvd.intro n rfl)
  have h4 : D % n + n * (D / n) = D := by linarith [Int.mul_ediv_add_emod D n]
  have h5 : (c + D % n * t) % n + n * ((c + D % n * t) / n) = c + D % n * t := by
    linarith [Int.mul_ediv_add_emod (c + D % n * t) n]
  have hr0 : 0 ≤ R % m := Int.emod_nonneg _ (ne_of_gt hm)
  have hr1 : R % m < m := Int.emod_lt_of_pos _ hm
  have hw0 : 0 ≤ w := Int.emod_nonneg _ (ne_of_gt hn)
  have hw1 : w < n := Int.emod_lt_of_pos _ hn
  have hV0 : 0 ≤ R % m + m * w := by positivity
  have hV1 : R % m + m * w < m * n := by nlinarith
  have hdvd : m * n ∣ (R % m + m * w) - Q.eval (u + m * t) := by
    refine ⟨-(R / (m * n)) - (D / n) * t - k * j * t ^ 2 - (c + D % n * t) / n, ?_⟩
    linear_combination (-1 : ℤ) * hk + m * h5 + h1 + h2 - h3 + (m * t) * h4 - (k * m * t ^ 2) * hj
  have hmod : Q.eval (u + m * t) % (m * n) = (R % m + m * w) % (m * n) :=
    Int.modEq_iff_dvd.2 hdvd
  rw [hmod, Int.emod_eq_of_lt hV0 hV1]

/-- **`lem:appJ-top`**, abstract form, quadratic `Q = Ax² + Bx + C`. With `p = b^{μ-L}`, `n = b^L`,
`n² ∣ p` (`μ ≥ 3L`), `b^μ = pn`, `b^ν = pn²`, and `u = ū + p v`:
`κ(u) = Q'(ū) mod n` and `c(u) = ⌊((y₀ + k̄ v) mod n²)/n⌋` with `y₀ = ⌊Q(ū)/p⌋ mod n²`,
`k̄ = Q'(ū) mod n²` (the ranges `0 ≤ ū < p`, `0 ≤ v < n` of the paper are not needed). -/
theorem appJ_top (p n : ℤ) (hp : 0 < p) (hn : 0 < n) (hnp : n * n ∣ p) (A B C ub v : ℤ) :
    (2 * A * (ub + p * v) + B) % n = (2 * A * ub + B) % n ∧
    quadZ A B C (ub + p * v) % (p * (n * n)) / (p * n) =
      ((quadZ A B C ub / p % (n * n) + (2 * A * ub + B) % (n * n) * v) % (n * n)) / n := by
  obtain ⟨i, hi⟩ := hnp
  have hnn : 0 < n * n := mul_pos hn hn
  constructor
  · apply Int.ModEq.eq
    apply Int.modEq_iff_dvd.2
    exact ⟨-(2 * A * n * i * v), by rw [hi]; ring⟩
  set F := quadZ A B C ub / p with hF
  set kb := (2 * A * ub + B) % (n * n) with hkb
  set Y := (F % (n * n) + kb * v) % (n * n) with hY
  have e1 : p * F + quadZ A B C ub % p = quadZ A B C ub := Int.mul_ediv_add_emod _ p
  have e2 : n * n * (F / (n * n)) + F % (n * n) = F := Int.mul_ediv_add_emod F (n * n)
  have e3 : n * n * ((2 * A * ub + B) / (n * n)) + kb = 2 * A * ub + B :=
    Int.mul_ediv_add_emod _ (n * n)
  have e4 : n * n * ((F % (n * n) + kb * v) / (n * n)) + Y = F % (n * n) + kb * v :=
    Int.mul_ediv_add_emod _ (n * n)
  have hr0 : 0 ≤ quadZ A B C ub % p := Int.emod_nonneg _ (ne_of_gt hp)
  have hr1 : quadZ A B C ub % p < p := Int.emod_lt_of_pos _ hp
  have hY0 : 0 ≤ Y := Int.emod_nonneg _ (ne_of_gt hnn)
  have hY1 : Y < n * n := Int.emod_lt_of_pos _ hnn
  have hV0 : 0 ≤ quadZ A B C ub % p + p * Y := by positivity
  have hV1 : quadZ A B C ub % p + p * Y < p * (n * n) := by nlinarith
  have hdvd : p * (n * n) ∣ (quadZ A B C ub % p + p * Y) - quadZ A B C (ub + p * v) := by
    refine ⟨-(F / (n * n)) - ((2 * A * ub + B) / (n * n)) * v
      - (F % (n * n) + kb * v) / (n * n) - A * i * v ^ 2, ?_⟩
    simp only [quadZ] at e1 ⊢
    linear_combination e1 + p * e2 + (p * v) * e3 + p * e4 - (A * p * v ^ 2) * hi
  have hmod : quadZ A B C (ub + p * v) % (p * (n * n)) = quadZ A B C ub % p + p * Y := by
    rw [Int.ModEq.eq (Int.modEq_iff_dvd.2 hdvd), Int.emod_eq_of_lt hV0 hV1]
  rw [hmod]
  have e5 : n * (Y / n) + Y % n = Y := Int.mul_ediv_add_emod Y n
  have hpn : p * n ≠ 0 := ne_of_gt (mul_pos hp hn)
  have hx0 : 0 ≤ quadZ A B C ub % p + p * (Y % n) := by
    have := Int.emod_nonneg Y (ne_of_gt hn); positivity
  have hx1 : quadZ A B C ub % p + p * (Y % n) < p * n := by
    have := Int.emod_lt_of_pos Y hn; nlinarith
  have hsplit : quadZ A B C ub % p + p * Y =
      (quadZ A B C ub % p + p * (Y % n)) + (Y / n) * (p * n) := by
    linear_combination (-p) * e5
  rw [hsplit, Int.add_mul_ediv_right _ _ hpn, Int.ediv_eq_zero_of_lt hx0 hx1, zero_add]

/-- The set counted by `N(k̄)` in `lem:appJ-mult`: `v ∈ (-n, n)` with `|k̄v - mn²| < n` for some `m`. -/
noncomputable def multSet (n kb : ℤ) : Finset ℤ := by
  classical
  exact (Finset.Ioo (-n) n).filter (fun v => ∃ m : ℤ, |kb * v - m * (n * n)| < n)

/-- **`lem:appJ-mult`(a)**: for fixed `y₀, k̄`, each value `c` of
`v ↦ ⌊((y₀ + k̄v) mod n²)/n⌋` is attained by at most `N(k̄) = |multSet n k̄|` values `v ∈ [0, n)`. -/
theorem appJ_mult_a (n y0 kb c : ℤ) (hn : 0 < n) :
    ((Finset.Ico 0 n).filter (fun v => (y0 + kb * v) % (n * n) / n = c)).card ≤
      (multSet n kb).card := by
  classical
  set Fib := (Finset.Ico 0 n).filter (fun v => (y0 + kb * v) % (n * n) / n = c) with hFib
  rcases Fib.eq_empty_or_nonempty with h | ⟨v0, hv0⟩
  · rw [h]; exact Nat.zero_le _
  have hnn : 0 < n * n := mul_pos hn hn
  refine Finset.card_le_card_of_injOn (fun v => v - v0) ?_ ?_
  · intro v hv
    have hv' := Finset.mem_filter.1 hv
    have hv0' := Finset.mem_filter.1 hv0
    have hr1 := Finset.mem_Ico.1 hv'.1
    have hr0 := Finset.mem_Ico.1 hv0'.1
    unfold multSet
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ioo]
    refine ⟨⟨by linarith, by linarith⟩, (y0 + kb * v) / (n * n) - (y0 + kb * v0) / (n * n), ?_⟩
    set A := (y0 + kb * v) % (n * n)
    set A0 := (y0 + kb * v0) % (n * n)
    have e1 : n * n * ((y0 + kb * v) / (n * n)) + A = y0 + kb * v := Int.mul_ediv_add_emod _ _
    have e2 : n * n * ((y0 + kb * v0) / (n * n)) + A0 = y0 + kb * v0 := Int.mul_ediv_add_emod _ _
    have f1 : n * (A / n) + A % n = A := Int.mul_ediv_add_emod _ _
    have f2 : n * (A0 / n) + A0 % n = A0 := Int.mul_ediv_add_emod _ _
    have g1 : 0 ≤ A % n := Int.emod_nonneg _ (ne_of_gt hn)
    have g2 : A % n < n := Int.emod_lt_of_pos _ hn
    have g3 : 0 ≤ A0 % n := Int.emod_nonneg _ (ne_of_gt hn)
    have g4 : A0 % n < n := Int.emod_lt_of_pos _ hn
    have hc1 : A / n = c := hv'.2
    have hc0 : A0 / n = c := hv0'.2
    have hdiff : kb * (v - v0) - ((y0 + kb * v) / (n * n) - (y0 + kb * v0) / (n * n)) * (n * n)
        = A % n - A0 % n := by
      rw [hc1] at f1; rw [hc0] at f2
      linear_combination -e1 + e2 - f1 + f2
    rw [hdiff, abs_lt]
    constructor <;> linarith
  · intro x _ y _ h
    simpa using h

end H4P.SpecD5.WindowNodes
