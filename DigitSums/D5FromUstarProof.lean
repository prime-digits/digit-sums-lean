import DigitSums.UstarFinal
import DigitSums.D8Exhaustive
import DigitSums.LemmaA2

/-!
# D5: results that rest on the proof (not the statement) of Theorem U*

Paper (staged): `notes/round4-2026-11-25/papers-staging/D5-prime-plus-integer/
prime_plus_integer_every_n.tex`, Sections `sec:e34-short`, `sec:bot57-run`, `sec:top`.

What is here (see the report B8 for what each paper statement needs and what is left):

* `lemma_e34_P` (Lemma `lem:e34-P`, "Parity of carries"): `Q(m) = Σ_{t ≤ m} (-1)^{s(t)+s(m-t)}`
  equals `(-2)^a` for `m = 2^a - 1` and satisfies `|Q(m)| ≤ (3/5)(m+1)` otherwise; hence each
  parity of `s(t) - s(m-t)` occurs for at least `(m+1)/5` values of `t ≤ m` (`parity_count`).
  Elementary; fully proved.
* `facts_c1`, `facts_c2`: Lemma `lem:e34-facts` (c); `carry_f0`: the carry property of
  `f₀ = e(β s(·))` with constant `1` (part of (b)); `sum_f0_prod`, `facts_a`: the product formula
  and the bound of (a), i.e. `f₀ ∈ 𝓕(γ_β, c)` for every `c` (the (7)-part of (b)).
* `e34A_frame`: the frame of Theorem `thm:e34-A` — MU26's Lemmas 6.1 and 6.4 (`UstarBlock.lemma1`,
  `UstarBlock.lemma3`) are generic in `g`, so `thm:e34-A` reduces to the paper's type I and type II
  statements (`lem:e34-typeI`, `prop:e34-typeII`), which are **not** proved here.

Not formalized (see B8): `prop:e34-typeII`, `lem:e34-typeI`, `thm:e34-A/B/L/C`, `thm:bot57-run`,
`prop:jtop-rebalance`, `thm:jtop-Utop`, `cor:jtop-top43`.
-/

namespace DigitSums.D5FromUstarProof

open Finset Real DigitSums

/-! ## Lemma `lem:e34-P` -/

/-- `Q(m) = Σ_{t=0}^{m} (-1)^{s(t)+s(m-t)}`. -/
def Q (m : ℕ) : ℤ := ∑ t ∈ range (m + 1), (-1 : ℤ) ^ (s t + s (m - t))

/-- `Σ_{t<2k} f(t) = Σ_{i<k} (f(2i) + f(2i+1))`. -/
theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
    ∑ t ∈ range (2 * k), f t = ∑ i ∈ range k, (f (2 * i) + f (2 * i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

theorem Q_zero : Q 0 = 1 := by simp [Q]

/-- `Q(2j+1) = -2 Q(j)`. -/
theorem Q_odd (j : ℕ) : Q (2 * j + 1) = -2 * Q j := by
  unfold Q
  rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, sum_range_two_mul, mul_sum]
  refine sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ j := by rw [mem_range] at hi; omega
  rw [show 2 * j + 1 - 2 * i = 2 * (j - i) + 1 by omega,
    show 2 * j + 1 - (2 * i + 1) = 2 * (j - i) by omega,
    s_two_mul, s_two_mul_add_one, s_two_mul_add_one, s_two_mul]
  rw [show s i + (s (j - i) + 1) = s i + s (j - i) + 1 by ring,
    show s i + 1 + s (j - i) = s i + s (j - i) + 1 by ring, pow_succ]
  ring

/-- `Q(2j) = Q(j) + Q(j-1)` for `j ≥ 1`. -/
theorem Q_even {j : ℕ} (hj : 1 ≤ j) : Q (2 * j) = Q j + Q (j - 1) := by
  unfold Q
  rw [sum_range_succ, show 2 * j = 2 * (j - 1 + 1) by omega, sum_range_two_mul,
    sum_add_distrib, show j - 1 + 1 = j by omega]
  have h1 : ∀ i ∈ range j, (-1 : ℤ) ^ (s (2 * i) + s (2 * j - 2 * i)) =
      (-1 : ℤ) ^ (s i + s (j - i)) := by
    intro i hi
    rw [show 2 * j - 2 * i = 2 * (j - i) by omega, s_two_mul, s_two_mul]
  have h2 : ∀ i ∈ range j, (-1 : ℤ) ^ (s (2 * i + 1) + s (2 * j - (2 * i + 1))) =
      (-1 : ℤ) ^ (s i + s (j - 1 - i)) := by
    intro i hi
    rw [mem_range] at hi
    rw [show 2 * j - (2 * i + 1) = 2 * (j - 1 - i) + 1 by omega, s_two_mul_add_one,
      s_two_mul_add_one, show s i + 1 + (s (j - 1 - i) + 1) = s i + s (j - 1 - i) + 2 by ring,
      pow_add]
    norm_num
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_range_succ (n := j), Nat.sub_self, Nat.sub_self,
    s_two_mul]
  ring

/-- `Q(2^a - 1) = (-2)^a`. -/
theorem Q_two_pow_sub_one (a : ℕ) : Q (2 ^ a - 1) = (-2) ^ a := by
  induction a with
  | zero => simp [Q_zero]
  | succ a ih =>
    have : 2 ^ (a + 1) - 1 = 2 * (2 ^ a - 1) + 1 := by
      have := Nat.one_le_two_pow (n := a); rw [pow_succ]; omega
    rw [this, Q_odd, ih, pow_succ]; ring

/-- `3 Q(2^a - 2) = 1 - (-2)^a` for `a ≥ 1`. -/
theorem Q_two_pow_sub_two {a : ℕ} (ha : 1 ≤ a) : 3 * Q (2 ^ a - 2) = 1 - (-2) ^ a := by
  induction a with
  | zero => omega
  | succ a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha'
    · simp [Q_zero]
    · have h2 : 2 ≤ 2 ^ a := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha'
      have e : 2 ^ (a + 1) - 2 = 2 * (2 ^ a - 1) := by rw [pow_succ]; omega
      rw [e, Q_even (by omega), Q_two_pow_sub_one, show 2 ^ a - 1 - 1 = 2 ^ a - 2 by omega]
      have := ih ha'
      rw [pow_succ]; linarith

/-- `3 Q(2^a) = -(5 + (-2)^a)`. -/
theorem Q_two_pow (a : ℕ) : 3 * Q (2 ^ a) = -(5 + (-2) ^ a) := by
  induction a with
  | zero =>
    have : Q 1 = -2 := by
      have := Q_odd 0; simp only [mul_zero, zero_add] at this; rw [this, Q_zero]; norm_num
    simp [this]
  | succ a ih =>
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    rw [show 2 ^ (a + 1) = 2 * 2 ^ a by ring, Q_even h1, Q_two_pow_sub_one]
    rw [pow_succ]; linarith

/-- `m` is of the form `2^a - 1`. -/
def IsMersenne (m : ℕ) : Prop := ∃ a : ℕ, m = 2 ^ a - 1

theorem two_pow_ge_of_ne {a : ℕ} (ha : 1 ≤ a) : (2 : ℤ) ≤ 2 ^ a := by
  calc (2 : ℤ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha

theorem abs_neg_two_pow (a : ℕ) : |((-2 : ℤ)) ^ a| = 2 ^ a := by
  rw [abs_pow]; norm_num

/-- **Lemma `lem:e34-P`** (D5 §14.4, label `lem:e34-P`), the bound: if `m` is not of the form
`2^a - 1`, then `5|Q(m)| ≤ 3(m+1)`. (The value `Q(2^a - 1) = (-2)^a` is `Q_two_pow_sub_one`.) -/
theorem lemma_e34_P : ∀ m : ℕ, ¬ IsMersenne m → 5 * |Q m| ≤ 3 * ((m : ℤ) + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · -- `m = 2j`, `j ≥ 1`
      have hj : 1 ≤ j := by
        by_contra h; apply hm; exact ⟨0, by omega⟩
      by_cases hjM : IsMersenne j
      · obtain ⟨a, ha⟩ := hjM
        have ha1 : 1 ≤ a := by
          by_contra h; have : a = 0 := by omega
          subst this; simp at ha; omega
        have hpa : 2 ≤ 2 ^ a := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha1
        rw [Q_even hj, ha, Q_two_pow_sub_one, show 2 ^ a - 1 - 1 = 2 ^ a - 2 by omega]
        have h3 := Q_two_pow_sub_two ha1
        have hP := abs_neg_two_pow a
        have hpz := two_pow_ge_of_ne ha1
        have hcast : ((2 * (2 ^ a - 1) : ℕ) : ℤ) = 2 * (2 : ℤ) ^ a - 2 := by
          push_cast [Nat.cast_sub (Nat.one_le_two_pow)]; ring
        rw [hcast]
        rcases abs_cases ((-2 : ℤ) ^ a) with ⟨h, _⟩ | ⟨h, _⟩ <;>
        rcases abs_cases ((-2 : ℤ) ^ a + Q (2 ^ a - 2)) with ⟨h', _⟩ | ⟨h', _⟩ <;>
        · rw [h']; linarith
      · by_cases hjM' : IsMersenne (j - 1)
        · obtain ⟨a, ha⟩ := hjM'
          -- `j = 2^a`, and `a ≥ 1` since `j = 1` is of the form `2^1 - 1`
          have hj2 : j = 2 ^ a := by have := Nat.one_le_two_pow (n := a); omega
          have ha1 : 1 ≤ a := by
            by_contra h; have : a = 0 := by omega
            subst this; apply hjM; exact ⟨1, by simp at hj2; omega⟩
          have hmeq : 2 * j = 2 ^ (a + 1) := by rw [hj2, pow_succ]; ring
          rw [hmeq]
          have h3 := Q_two_pow (a + 1)
          have hpz := two_pow_ge_of_ne (show 1 ≤ a + 1 by omega)
          have hpz' : (4 : ℤ) ≤ 2 ^ (a + 1) := by
            calc (4 : ℤ) = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ (a + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have hP := abs_neg_two_pow (a + 1)
          push_cast
          rcases abs_cases ((-2 : ℤ) ^ (a + 1)) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          rcases abs_cases (Q (2 ^ (a + 1))) with ⟨h', _⟩ | ⟨h', _⟩ <;>
          · rw [h']; linarith
        · have h1 := ih j (by omega) hjM
          have h2 := ih (j - 1) (by omega) hjM'
          rw [Q_even hj]
          have hc : (((j - 1 : ℕ)) : ℤ) = (j : ℤ) - 1 := by push_cast [Nat.cast_sub hj]; ring
          rw [hc] at h2
          push_cast
          have := abs_add_le (Q j) (Q (j - 1))
          linarith
    · -- `m = 2j + 1`
      have hjM : ¬ IsMersenne j := by
        rintro ⟨a, ha⟩; apply hm; refine ⟨a + 1, ?_⟩
        have := Nat.one_le_two_pow (n := a); rw [pow_succ]; omega
      have h1 := ih j (by omega) hjM
      rw [Q_odd, abs_mul]
      push_cast
      norm_num
      linarith

/-- The two parity classes: `#{t ≤ m : s(t)+s(m-t) even} - #{… odd} = Q(m)`. -/
theorem Q_eq_card_sub (m : ℕ) :
    Q m = (((range (m + 1)).filter (fun t => Even (s t + s (m - t)))).card : ℤ) -
      (((range (m + 1)).filter (fun t => ¬ Even (s t + s (m - t)))).card : ℤ) := by
  unfold Q
  rw [← sum_filter_add_sum_filter_not (range (m + 1)) (fun t => Even (s t + s (m - t)))]
  have e1 : ∑ t ∈ (range (m + 1)).filter (fun t => Even (s t + s (m - t))),
      (-1 : ℤ) ^ (s t + s (m - t)) =
      ∑ t ∈ (range (m + 1)).filter (fun t => Even (s t + s (m - t))), (1 : ℤ) :=
    sum_congr rfl (fun t ht => (mem_filter.1 ht).2.neg_one_pow)
  have e2 : ∑ t ∈ (range (m + 1)).filter (fun t => ¬ Even (s t + s (m - t))),
      (-1 : ℤ) ^ (s t + s (m - t)) =
      ∑ t ∈ (range (m + 1)).filter (fun t => ¬ Even (s t + s (m - t))), (-1 : ℤ) :=
    sum_congr rfl (fun t ht => (Nat.not_even_iff_odd.1 (mem_filter.1 ht).2).neg_one_pow)
  rw [e1, e2]; simp; ring

/-- **Lemma `lem:e34-P`**, last statement: for `m` not of the form `2^a - 1`, each parity of
`D_m(t) = s(t) - s(m-t)` (equivalently of `s(t) + s(m-t)`) occurs for at least `(m+1)/5` values
of `t ∈ {0, …, m}`. -/
theorem parity_count {m : ℕ} (hm : ¬ IsMersenne m) :
    m + 1 ≤ 5 * ((range (m + 1)).filter (fun t => Even (s t + s (m - t)))).card ∧
    m + 1 ≤ 5 * ((range (m + 1)).filter (fun t => ¬ Even (s t + s (m - t)))).card := by
  have hb := lemma_e34_P m hm
  have hQ := Q_eq_card_sub m
  have htot := card_filter_add_card_filter_not (s := range (m + 1))
    (fun t => Even (s t + s (m - t)))
  rw [card_range] at htot
  set A := ((range (m + 1)).filter (fun t => Even (s t + s (m - t)))).card
  set B := ((range (m + 1)).filter (fun t => ¬ Even (s t + s (m - t)))).card
  have htotz : (A : ℤ) + B = m + 1 := by exact_mod_cast htot
  constructor
  · have : (m : ℤ) + 1 ≤ 5 * A := by
      rcases abs_cases (Q m) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hb <;> linarith
    exact_mod_cast this
  · have : (m : ℤ) + 1 ≤ 5 * B := by
      rcases abs_cases (Q m) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at hb <;> linarith
    exact_mod_cast this

/-- The parity of `s(t) - s(m-t)` is that of `s(t) + s(m-t)`. -/
theorem even_D_iff (m t : ℕ) : Even ((s t : ℤ) - s (m - t)) ↔ Even (s t + s (m - t)) := by
  rw [Int.even_sub, ← Int.even_add]; exact_mod_cast Iff.rfl


/-! ## Lemma `lem:e34-facts` -/

/-- `f₀(n) = e(β s(n))`. -/
noncomputable def f0 (β : ℝ) (n : ℕ) : ℂ := ee (β * (s n : ℝ))

/-- `f(n) = c(T(n)) f₀(v(n))`, `T(n) = ⌊n/2^ℓ⌋`, `v(n) = n mod 2^ℓ`. -/
noncomputable def fc (c : ℕ → ℂ) (β : ℝ) (ℓ n : ℕ) : ℂ := c (n / 2 ^ ℓ) * f0 β (n % 2 ^ ℓ)

theorem norm_f0 (β : ℝ) (n : ℕ) : ‖f0 β n‖ = 1 := norm_ee _

/-- `s(n) = s(n mod 2^k) + s(⌊n/2^k⌋)`. -/
theorem s_mod_div (n k : ℕ) : s n = s (n % 2 ^ k) + s (n / 2 ^ k) := by
  conv_lhs => rw [← Nat.mod_add_div n (2 ^ k)]
  exact D8Exhaustive.s_add_two_pow_mul k _ _ (Nat.mod_lt _ (by positivity))

/-- If `⌊a/2^k⌋ = ⌊a'/2^k⌋` then `f₀(a') conj f₀(a) = f₀(a' mod 2^k) conj f₀(a mod 2^k)`. -/
theorem f0_quot {β : ℝ} {k a a' : ℕ} (h : a / 2 ^ k = a' / 2 ^ k) :
    f0 β a' * starRingEnd ℂ (f0 β a) = f0 β (a' % 2 ^ k) * starRingEnd ℂ (f0 β (a % 2 ^ k)) := by
  unfold f0
  rw [UstarTypeIIa.ee_mul_conj_ee, UstarTypeIIa.ee_mul_conj_ee, s_mod_div a' k, s_mod_div a k, h]
  congr 1; push_cast; ring

/-- **Lemma `lem:e34-facts` (c)**, first part: for `j ≤ ℓ` and `u < 2^j`, `f(u) = c(0) f₀(u)`;
so `f_j = c(0)(f₀)_j`. -/
theorem facts_c1 (c : ℕ → ℂ) (β : ℝ) {j ℓ u : ℕ} (hj : j ≤ ℓ) (hu : u < 2 ^ j) :
    fc c β ℓ u = c 0 * f0 β u := by
  have hu' : u < 2 ^ ℓ := lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) hj)
  unfold fc; rw [Nat.div_eq_of_lt hu', Nat.mod_eq_of_lt hu']

/-- **Lemma `lem:e34-facts` (c)**, second part: if `|c| = 1`, `j ≤ ℓ` and
`⌊a/2^j⌋ = ⌊a'/2^j⌋`, then `f(a') conj f(a) = f_j(a') conj f_j(a)`, where `f_j(b) = f(b mod 2^j)`. -/
theorem facts_c2 {c : ℕ → ℂ} (hc : ∀ t, ‖c t‖ = 1) (β : ℝ) {j ℓ a a' : ℕ} (hj : j ≤ ℓ)
    (h : a / 2 ^ j = a' / 2 ^ j) :
    fc c β ℓ a' * starRingEnd ℂ (fc c β ℓ a) =
      fc c β ℓ (a' % 2 ^ j) * starRingEnd ℂ (fc c β ℓ (a % 2 ^ j)) := by
  have hpow : 2 ^ ℓ = 2 ^ j * 2 ^ (ℓ - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  have hT : a / 2 ^ ℓ = a' / 2 ^ ℓ := by
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]
  have hv : a % 2 ^ ℓ / 2 ^ j = a' % 2 ^ ℓ / 2 ^ j := by
    rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, h]
  have hcc : ∀ t, c t * starRingEnd ℂ (c t) = 1 := by
    intro t
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc t]; norm_num
  rw [facts_c1 c β hj (Nat.mod_lt _ (by positivity)), facts_c1 c β hj (Nat.mod_lt _ (by positivity))]
  unfold fc
  rw [map_mul, map_mul, hT]
  have key := f0_quot (β := β) hv
  have em1 : a' % 2 ^ ℓ % 2 ^ j = a' % 2 ^ j := by rw [hpow, Nat.mod_mul_right_mod]
  have em2 : a % 2 ^ ℓ % 2 ^ j = a % 2 ^ j := by rw [hpow, Nat.mod_mul_right_mod]
  rw [em1, em2] at key
  calc c (a' / 2 ^ ℓ) * f0 β (a' % 2 ^ ℓ) * (starRingEnd ℂ (c (a' / 2 ^ ℓ)) *
        starRingEnd ℂ (f0 β (a % 2 ^ ℓ)))
      = (c (a' / 2 ^ ℓ) * starRingEnd ℂ (c (a' / 2 ^ ℓ))) *
          (f0 β (a' % 2 ^ ℓ) * starRingEnd ℂ (f0 β (a % 2 ^ ℓ))) := by ring
    _ = (c 0 * starRingEnd ℂ (c 0)) *
          (f0 β (a' % 2 ^ j) * starRingEnd ℂ (f0 β (a % 2 ^ j))) := by rw [hcc, hcc, key]
    _ = _ := by ring

/-- The arithmetic of the carry count: if `ℓ' mod 2^ρ ≠ 2^ρ - 1` and `k₁, k₂ < 2^κ`, then
`ℓ'2^κ + k₁` and `ℓ'2^κ + k₁ + k₂` have the same quotient by `2^{κ+ρ}`. -/
theorem quot_eq_of_not_last {κ ρ ℓ' k₁ k₂ : ℕ} (hk₁ : k₁ < 2 ^ κ) (hk₂ : k₂ < 2 ^ κ)
    (hℓ : ℓ' % 2 ^ ρ ≠ 2 ^ ρ - 1) :
    (ℓ' * 2 ^ κ + k₁) / 2 ^ (κ + ρ) = (ℓ' * 2 ^ κ + k₁ + k₂) / 2 ^ (κ + ρ) := by
  have hK : 0 < 2 ^ κ := by positivity
  have hP : 0 < 2 ^ ρ := by positivity
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  have e1 : (ℓ' * 2 ^ κ + k₁) / 2 ^ κ = ℓ' := by
    rw [show ℓ' * 2 ^ κ + k₁ = k₁ + 2 ^ κ * ℓ' by ring, Nat.add_mul_div_left _ _ hK,
      Nat.div_eq_of_lt hk₁, zero_add]
  rw [e1]
  have e2 : (ℓ' * 2 ^ κ + k₁ + k₂) / 2 ^ κ = ℓ' + (k₁ + k₂) / 2 ^ κ := by
    rw [show ℓ' * 2 ^ κ + k₁ + k₂ = (k₁ + k₂) + 2 ^ κ * ℓ' by ring, Nat.add_mul_div_left _ _ hK,
      add_comm]
  rw [e2]
  have hlt : (k₁ + k₂) / 2 ^ κ < 2 := (Nat.div_lt_iff_lt_mul hK).2 (by omega)
  rcases Nat.lt_or_ge ((k₁ + k₂) / 2 ^ κ) 1 with h0 | h1
  · rw [Nat.lt_one_iff.1 h0, add_zero]
  · rw [le_antisymm (Nat.lt_succ_iff.1 hlt) h1]
    have hr := Nat.mod_lt ℓ' hP
    have hdm := Nat.div_add_mod ℓ' (2 ^ ρ)
    set q := ℓ' / 2 ^ ρ
    set r := ℓ' % 2 ^ ρ
    set X := 2 ^ ρ * q
    symm
    apply Nat.div_eq_of_lt_le
    · rw [show q * 2 ^ ρ = X by rw [mul_comm]]; omega
    · rw [Nat.succ_mul, show q * 2 ^ ρ = X by rw [mul_comm]]; omega

/-- **Lemma `lem:e34-facts` (b)**, the carry part: `f₀ = e(β s(·))` has the carry property with
constant `1` (`CarryConst 1`): the exceptional `ℓ' < 2^λ` all have `ℓ' ≡ -1 (mod 2^ρ)`. -/
theorem carry_f0 (β : ℝ) : CarryConst 1 (f0 β) := by
  intro lam κ ρ hρ
  classical
  set bad := (range (2 ^ lam)).filter (fun ℓ => ∃ k₁ < 2 ^ κ, ∃ k₂ < 2 ^ κ,
      f0 β (ℓ * 2 ^ κ + k₁ + k₂) * starRingEnd ℂ (f0 β (ℓ * 2 ^ κ + k₁)) ≠
        f0 β ((ℓ * 2 ^ κ + k₁ + k₂) % 2 ^ (κ + ρ)) *
          starRingEnd ℂ (f0 β ((ℓ * 2 ^ κ + k₁) % 2 ^ (κ + ρ))))
  have hsub : bad ⊆ (range (2 ^ lam)).filter (fun ℓ => ℓ % 2 ^ ρ = 2 ^ ρ - 1) := by
    intro ℓ hℓ
    rw [mem_filter] at hℓ ⊢
    refine ⟨hℓ.1, ?_⟩
    by_contra hne
    obtain ⟨k₁, hk₁, k₂, hk₂, hneq⟩ := hℓ.2
    exact hneq (f0_quot (quot_eq_of_not_last hk₁ hk₂ hne))
  have hcard : ((range (2 ^ lam)).filter (fun ℓ => ℓ % 2 ^ ρ = 2 ^ ρ - 1)).card ≤ 2 ^ (lam - ρ) := by
    have hP : 0 < 2 ^ ρ := by positivity
    calc _ ≤ (range (2 ^ (lam - ρ))).card := by
          apply card_le_card_of_injOn (fun ℓ => ℓ / 2 ^ ρ)
          · intro ℓ hℓ
            rw [coe_filter, Set.mem_setOf_eq, mem_range] at hℓ
            rw [coe_range, Set.mem_Iio, Nat.div_lt_iff_lt_mul hP, ← pow_add,
              Nat.sub_add_cancel hρ.le]
            exact hℓ.1
          · intro ℓ₁ h₁ ℓ₂ h₂ heq
            rw [coe_filter, Set.mem_setOf_eq] at h₁ h₂
            have e1 := Nat.div_add_mod ℓ₁ (2 ^ ρ)
            have e2 := Nat.div_add_mod ℓ₂ (2 ^ ρ)
            simp only at heq
            rw [h₁.2] at e1; rw [h₂.2] at e2; rw [heq] at e1; omega
      _ = 2 ^ (lam - ρ) := card_range _
  have := (card_le_card hsub).trans hcard
  rw [one_mul]; exact_mod_cast this

/-! ### Lemma `lem:e34-facts` (a) -/

/-- `cos x ≤ exp(-x²/2)` on `[0, π/2]` (copied from the elementary argument: `cos x · e^{x²/2}`
is non-increasing there). -/
theorem cos_le_exp_neg_sq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 2) :
    Real.cos x ≤ Real.exp (-(x ^ 2 / 2)) := by
  have hanti : AntitoneOn (fun x : ℝ => Real.cos x * Real.exp (x ^ 2 / 2)) (Set.Icc 0 (π / 2)) := by
    have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.cos x * Real.exp (x ^ 2 / 2))
        (-Real.sin x * Real.exp (x ^ 2 / 2) + Real.cos x * (Real.exp (x ^ 2 / 2) * x)) x := by
      intro x
      have h1 := Real.hasDerivAt_cos x
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
        have := (hasDerivAt_pow 2 x).div_const 2
        convert this using 1; push_cast; ring
      have h3 := (Real.hasDerivAt_exp (x ^ 2 / 2)).comp x h2
      exact h1.mul h3
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (π / 2))
    · exact (Continuous.continuousOn (by fun_prop))
    · intro x _; exact (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      obtain ⟨hx0, hx1⟩ := hx
      rw [(hd x).deriv]
      have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩
      have ht := Real.le_tan hx0.le hx1
      rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
      have he := Real.exp_pos (x ^ 2 / 2)
      nlinarith
  have h := hanti ⟨le_rfl, by positivity⟩ ⟨h0, h1⟩ h0
  simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, Real.exp_zero, mul_one] at h
  calc Real.cos x = Real.cos x * Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ 1 * Real.exp (-(x ^ 2 / 2)) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := one_mul _

/-- `|cos πx| ≤ exp(-π²‖x‖²/2)`. -/
theorem abs_cos_pi_le (x : ℝ) : |Real.cos (Real.pi * x)| ≤ Real.exp (-(Real.pi ^ 2 * dnorm x ^ 2 / 2)) := by
  have h1 := abs_cos_le_cos_of_dnorm (dnorm_nonneg x) le_rfl
  have hd : dnorm x ≤ 1 / 2 := abs_sub_round x
  have h2 := cos_le_exp_neg_sq (x := Real.pi * dnorm x) (by have := dnorm_nonneg x; positivity)
    (by nlinarith [Real.pi_pos])
  refine h1.trans (h2.trans (le_of_eq ?_)); congr 1; ring

/-- Two consecutive factors: `|cos π(β - 2^{2k}t)| |cos π(β - 2^{2k+1}t)| ≤ exp(-π²‖β‖²/10)`. -/
theorem pair_cos_le (β t : ℝ) (k : ℕ) :
    |Real.cos (Real.pi * (β - 2 ^ (2 * k) * t))| * |Real.cos (Real.pi * (β - 2 ^ (2 * k + 1) * t))| ≤
      Real.exp (-(Real.pi ^ 2 * dnorm β ^ 2 / 10)) := by
  set x := β - 2 ^ (2 * k) * t
  set y := β - 2 ^ (2 * k + 1) * t
  have hβ : β = 2 * x - y := by simp only [x, y]; rw [pow_succ]; ring
  have hdb : dnorm β ≤ 2 * dnorm x + dnorm y := by
    rw [hβ]; exact (dnorm_sub_le _ _).trans (by linarith [dnorm_two_mul_le x])
  have h5 : dnorm β ^ 2 ≤ 5 * (dnorm x ^ 2 + dnorm y ^ 2) := by
    have := dnorm_nonneg β
    have := dnorm_nonneg x; have := dnorm_nonneg y
    nlinarith [sq_nonneg (dnorm x - 2 * dnorm y)]
  calc |Real.cos (Real.pi * x)| * |Real.cos (Real.pi * y)|
      ≤ Real.exp (-(Real.pi ^ 2 * dnorm x ^ 2 / 2)) * Real.exp (-(Real.pi ^ 2 * dnorm y ^ 2 / 2)) :=
        mul_le_mul (abs_cos_pi_le x) (abs_cos_pi_le y) (abs_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (-(Real.pi ^ 2 * (dnorm x ^ 2 + dnorm y ^ 2) / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        have := Real.pi_pos
        nlinarith [sq_nonneg Real.pi]

/-- The product formula of (a): `Σ_{u<2^λ} f₀(u2^κ) e(-ut) = Π_{i<λ} (1 + e(β - 2^i t))`. -/
theorem sum_f0_prod (β : ℝ) (κ : ℕ) : ∀ (lam : ℕ) (t : ℝ),
    ∑ u ∈ range (2 ^ lam), f0 β (u * 2 ^ κ) * ee (-(u * t)) =
      ∏ i ∈ range lam, (1 + ee (β - 2 ^ i * t)) := by
  have hs : ∀ u, f0 β (u * 2 ^ κ) = f0 β u := by
    intro u; unfold f0
    rw [mul_comm u, D8Exhaustive.s_two_pow_mul]
  intro lam
  induction lam with
  | zero => intro t; rw [pow_zero, sum_range_one, prod_range_zero]; simp [f0]
  | succ lam ih =>
    intro t
    rw [show 2 ^ (lam + 1) = 2 * 2 ^ lam by ring, sum_range_two_mul, prod_range_succ']
    have e : ∀ w ∈ range (2 ^ lam), f0 β (2 * w * 2 ^ κ) * ee (-((2 * w : ℕ) * t)) +
        f0 β ((2 * w + 1) * 2 ^ κ) * ee (-((2 * w + 1 : ℕ) * t)) =
        (1 + ee (β - t)) * (f0 β (w * 2 ^ κ) * ee (-(w * (2 * t)))) := by
      intro w _
      rw [hs, hs, hs]; unfold f0
      rw [s_two_mul, s_two_mul_add_one]
      have e1 : ee (-(((2 * w : ℕ) : ℝ) * t)) = ee (-((w : ℝ) * (2 * t))) := by
        congr 1; push_cast; ring
      have e2 : ee (β * ((s w + 1 : ℕ) : ℝ)) * ee (-(((2 * w + 1 : ℕ) : ℝ) * t)) =
          ee (β - t) * (ee (β * (s w : ℝ)) * ee (-((w : ℝ) * (2 * t)))) := by
        rw [← ee_add, ← ee_add, ← ee_add]; congr 1; push_cast; ring
      rw [e1, e2]; ring
    rw [sum_congr rfl e, ← mul_sum, ih (2 * t)]
    have hp : ∏ i ∈ range lam, (1 + ee (β - 2 ^ i * (2 * t))) =
        ∏ i ∈ range lam, (1 + ee (β - 2 ^ (i + 1) * t)) :=
      prod_congr rfl (fun i _ => by congr 2; rw [pow_succ]; ring)
    rw [hp, pow_zero, one_mul, mul_comm]

/-- `γ_β(λ) = π²/(10 ln 2) ‖β‖² ⌊λ/2⌋`. -/
noncomputable def gammaBeta (β : ℝ) (l : ℝ) : ℝ :=
  Real.pi ^ 2 / (10 * Real.log 2) * dnorm β ^ 2 * (⌊l / 2⌋₊ : ℝ)

theorem gammaBeta_mono (β : ℝ) : Monotone (gammaBeta β) := by
  intro x y hxy
  unfold gammaBeta
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast Nat.floor_le_floor (by linarith : x / 2 ≤ y / 2)

/-- **Lemma `lem:e34-facts` (a)** and the (7)-part of (b): for all `κ, λ` and real `t`,
`|Σ_{u<2^λ} f₀(u2^κ) e(-ut)| = 2^λ Π_{i<λ}|cos π(β - 2^i t)| ≤ 2^{λ - γ_β(λ)}`. So `f₀ ∈ 𝓕(γ_β, c)`
for every `c` (`InF (gammaBeta β) c (f0 β)`). -/
theorem facts_a (β : ℝ) (c : ℝ) : InF (gammaBeta β) c (f0 β) := by
  intro κ lam _ t
  rw [sum_f0_prod]
  have hnorm : ∀ i, ‖1 + ee (β - 2 ^ i * t)‖ = 2 * |Real.cos (Real.pi * (β - 2 ^ i * t))| := by
    intro i
    have := norm_ee_add_ee 0 (β - 2 ^ i * t)
    rw [ee_zero, sub_zero] at this; exact this
  rw [norm_prod]
  simp_rw [hnorm]
  rw [prod_mul_distrib, prod_const, card_range]
  set E := Real.exp (-(Real.pi ^ 2 * dnorm β ^ 2 / 10)) with hE
  set a : ℕ → ℝ := fun i => |Real.cos (Real.pi * (β - 2 ^ i * t))| with ha
  have ha0 : ∀ i, 0 ≤ a i := fun i => abs_nonneg _
  have ha1 : ∀ i, a i ≤ 1 := fun i => abs_cos_le_one _
  -- pairing
  have hpairs : ∀ m, ∏ i ∈ range (2 * m), a i = ∏ k ∈ range m, (a (2 * k) * a (2 * k + 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, prod_range_succ, prod_range_succ, ih,
        prod_range_succ, mul_assoc]
  have hsplit : ∏ i ∈ range lam, a i ≤ ∏ i ∈ range (2 * (lam / 2)), a i := by
    have hle : 2 * (lam / 2) ≤ lam := Nat.mul_div_le lam 2
    rw [← prod_range_mul_prod_Ico a hle]
    calc (∏ i ∈ range (2 * (lam / 2)), a i) * ∏ i ∈ Ico (2 * (lam / 2)) lam, a i
        ≤ (∏ i ∈ range (2 * (lam / 2)), a i) * 1 := by
          apply mul_le_mul_of_nonneg_left (prod_le_one₀ (fun i _ => ha0 i) (fun i _ => ha1 i))
          exact prod_nonneg fun i _ => ha0 i
      _ = _ := mul_one _
  have hpow : ∏ k ∈ range (lam / 2), (a (2 * k) * a (2 * k + 1)) ≤ E ^ (lam / 2) := by
    calc ∏ k ∈ range (lam / 2), (a (2 * k) * a (2 * k + 1)) ≤ ∏ k ∈ range (lam / 2), E :=
          Finset.prod_le_prod₀ (fun k _ => mul_nonneg (ha0 _) (ha0 _))
            (fun k _ => pair_cos_le β t k)
      _ = E ^ (lam / 2) := by rw [prod_const, card_range]
  have hprod : ∏ i ∈ range lam, a i ≤ E ^ (lam / 2) := by
    rw [hpairs] at hsplit; exact hsplit.trans hpow
  have hEpow : E ^ (lam / 2) = (2 : ℝ) ^ (-gammaBeta β lam) := by
    rw [hE, ← Real.exp_nat_mul, Real.rpow_def_of_pos (by norm_num)]
    congr 1
    unfold gammaBeta
    have hfl : ⌊(lam : ℝ) / 2⌋₊ = lam / 2 := by
      have := Nat.floor_div_eq_div (K := ℝ) lam 2; simpa using this
    rw [hfl]
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp
  calc (2 : ℝ) ^ lam * ∏ i ∈ range lam, a i ≤ (2 : ℝ) ^ lam * (2 : ℝ) ^ (-gammaBeta β lam) := by
        rw [← hEpow]; exact mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (2 : ℝ) ^ ((lam : ℝ) - gammaBeta β lam) := by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_natCast]


/-! ## The frame of Theorem `thm:e34-A`: Lemmas 6.1 and 6.4 of MU26 are generic -/

/-- **Frame of Theorem `thm:e34-A`** (D5 §14, proof of `thm:e34-A`): MU26's Lemma 6.4
(`UstarBlock.lemma3`, via `HypT2_of_L3`) and Lemma 6.1 (`UstarBlock.lemma1`) hold for *any*
`g : ℕ → ℂ` (they use neither the carry property nor (7)). So for `g(n) = c(T(n)) e(βs(v(n)) + ϑn)`
the bound of Theorem `thm:e34-A` reduces to
* the type I hypothesis `HypT1 g x U_I` (the paper's Lemma `lem:e34-typeI`, which rests on
  [MR10, Lemme 2] = `UstarBlock.lemma2`), and
* the type II hypothesis `HypL3 g x V` (the paper's Proposition `prop:e34-typeII`, which reruns the
  proof of MU26's Proposition 2* for `g`),
giving `|Σ_{x/2<n≤x} Λ(n) g(n)| ≤ (1.32 log₂x + 5.8)(log x) max(U_I, (12/π)(1 + log 2x) V)`.
The final numerical step to `1000 L⁴ 2^{L - γ_β(2⌊L/60⌋)/20}` (with the paper's `U_I`, `V`) is not
done here. The two hypotheses are the paper's own statements, not published inputs; they are not
proved in Lean (see the report B8). -/
theorem e34A_frame (g : ℕ → ℂ) {x UI V : ℝ} (hx : (2 : ℝ) ^ (75 : ℕ) ≤ x) (hUI : 0 ≤ UI)
    (hV : 0 ≤ V) (hT1 : UstarBlock.HypT1 g x UI) (hL3 : UstarBlock.HypL3 g x V) :
    ‖∑ n ∈ UstarTools.dyad x, (ArithmeticFunction.vonMangoldt n : ℂ) * g n‖ ≤
      (1.32 * Real.logb 2 x + 5.8) * Real.log x *
        max UI (12 / Real.pi * (1 + Real.log (2 * x)) * V) := by
  set U := max UI (12 / Real.pi * (1 + Real.log (2 * x)) * V)
  have hx10 : (2 : ℝ) ^ (10 : ℕ) ≤ x := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hx
  have hT2 := UstarBlock.HypT2_of_L3 g hx hV hL3
  have hT1' : UstarBlock.HypT1 g x U := fun M h1 h2 t ht => (hT1 M h1 h2 t ht).trans (le_max_left _ _)
  have hT2' : UstarBlock.HypT2 g x U := fun M h1 h2 a b ha hb =>
    (hT2 M h1 h2 a b ha hb).trans (le_max_right _ _)
  exact UstarBlock.lemma1 g hx10 (hUI.trans (le_max_left _ _)) hT1' hT2'

end DigitSums.D5FromUstarProof

#print axioms DigitSums.D5FromUstarProof.Q_two_pow_sub_one
#print axioms DigitSums.D5FromUstarProof.lemma_e34_P
#print axioms DigitSums.D5FromUstarProof.parity_count
#print axioms DigitSums.D5FromUstarProof.facts_c1
#print axioms DigitSums.D5FromUstarProof.facts_c2
#print axioms DigitSums.D5FromUstarProof.carry_f0
#print axioms DigitSums.D5FromUstarProof.sum_f0_prod
#print axioms DigitSums.D5FromUstarProof.facts_a
#print axioms DigitSums.D5FromUstarProof.e34A_frame
