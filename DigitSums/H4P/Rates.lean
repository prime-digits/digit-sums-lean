import Mathlib
import DigitSums.H4P.SpecLinear

/-!
# `H4P.Rates`: gap M4 of `SPEC-DIFF.md` (power-saving errors for `g = (m, b − 1) = 1`)

Added beside `H4P/Spec.lean` (not edited). For `P ∈ ℤ[x]` of every degree `d ≥ 1`:

* `res_coprime_int_rate`: `|#{1 ≤ n ≤ x : s_b(P(n)) ≡ a (m)} − x/m| ≤ C x^{1−c'}`;
* `res_coprime_prime_rate`: `|#{p ≤ x : s_b(P(p)) ≡ a (m)} − π(x)/m| ≤ C x^{1−c'}`.

Together these are the `P ∈ ℤ[x]` case of `H4P.Spec.res_coprime` (`res_coprime_Z`). The
integer-valued `P ∈ ℚ[x]` case of the integer half is gap M3.
-/

open Polynomial Finset Filter
open H4L.Spec (sb e IsWeight)

namespace H4P.Spec

/-- the per-polynomial bound for every weight and every degree `d ≥ 1` (PROVED). -/
theorem glbound_all (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (w : H4.Spec.Weight) : H4.GLBound w b P := by
  rcases (show P.natDegree = 1 ∨ 2 ≤ P.natDegree by omega) with h1 | h2
  · exact glbound_linear b hb P h1 hlead w
  · exact H4L.Main.glbound_of_pair b hb P h2 hlead (fun γ hγ u hu =>
      H4L.Main.pairEst_ge2_of_harm H4L.PQ.mixed_harm b hb P h2 hlead γ hγ u hu) w

/-- one exponent for finitely many power-saving bounds. -/
lemma uniform_terms (S : ℕ → ℕ → ℂ) (s : Finset ℕ)
    (h : ∀ j ∈ s, ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ C : ℝ, ∀ N : ℕ,
      ‖S j N‖ ≤ C * ((N : ℝ) + 1) ^ (1 - c)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ j ∈ s, ∀ N : ℕ,
      ‖S j N‖ ≤ C * ((N : ℝ) + 1) ^ (1 - c) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, 0, le_rfl, by simp⟩
  | insert j s hj ih =>
    obtain ⟨c₁, hc₁, hc₁1, C₁, hC₁0, h₁⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    obtain ⟨c₂, hc₂, hc₂1, C₂, h₂⟩ := h j (mem_insert_self j s)
    refine ⟨min c₁ c₂, lt_min hc₁ hc₂, (min_le_left _ _).trans hc₁1, max C₁ C₂,
      le_max_of_le_left hC₁0, ?_⟩
    intro i hi N
    have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) N; linarith
    have hmono : ∀ c, min c₁ c₂ ≤ c →
        ((N : ℝ) + 1) ^ (1 - c) ≤ ((N : ℝ) + 1) ^ (1 - min c₁ c₂) :=
      fun c hc => Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hM : 0 ≤ max C₁ C₂ := le_max_of_le_left hC₁0
    rcases mem_insert.1 hi with rfl | hi
    · calc ‖S i N‖ ≤ C₂ * ((N : ℝ) + 1) ^ (1 - c₂) := h₂ N
        _ ≤ max C₁ C₂ * ((N : ℝ) + 1) ^ (1 - c₂) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ ≤ max C₁ C₂ * ((N : ℝ) + 1) ^ (1 - min c₁ c₂) :=
          mul_le_mul_of_nonneg_left (hmono _ (min_le_right _ _)) hM
    · calc ‖S i N‖ ≤ C₁ * ((N : ℝ) + 1) ^ (1 - c₁) := h₁ i hi N
        _ ≤ max C₁ C₂ * ((N : ℝ) + 1) ^ (1 - min c₁ c₂) :=
          mul_le_mul (le_max_left _ _) (hmono _ (min_le_left _ _)) (by positivity) hM

/-- the quantitative weighted count: `|Σ_{n<N} w(n) 1[s_b(P(n)) ≡ r (m)] − (1/m) Σ_{n<N} w(n)|
≤ C (N+1)^{1−c}` (PROVED, from `GLBound`). -/
theorem gl_count_rate (w : H4.Spec.Weight) (hfn : ∀ n, ‖(w.f n : ℂ)‖ ≤ 1)
    (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 1 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (hw : H4.GLBound w b P) (m : ℕ) (hm : 1 ≤ m) (hcop : Nat.Coprime m (b - 1)) (r : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |(∑ n ∈ range N, w.f n *
          (if H4.Spec.sb b (P.eval (n : ℤ)) % m = r % m then (1 : ℝ) else 0))
        - (∑ n ∈ range N, w.f n) / m| ≤ C * ((N : ℝ) + 1) ^ (1 - c) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  set S : ℕ → ℕ → ℂ := fun j N => ∑ n ∈ range N, (w.f n : ℂ) * H4.Spec.e
      ((j : ℝ) * ((((H4.Spec.sb b (P.eval (n : ℤ)) : ℤ) - (r : ℤ) : ℤ) : ℝ))
        / ((m' + 1 : ℕ) : ℝ)) with hS
  obtain ⟨c, hc, hc1, C, hC0, hC⟩ := uniform_terms (fun j N => S (j + 1) N) (range m')
    (fun j hj => by
      have hjm' : j < m' := mem_range.1 hj
      exact H4.gl_term_small w hfn b hb P hd hlead hw (m' + 1) hm hcop r (j + 1)
        (by omega) (by omega))
  refine ⟨c, hc, hc1, C, hC0, fun N => ?_⟩
  have hS0 : S 0 N = ((∑ n ∈ range N, w.f n : ℝ) : ℂ) := by
    simp only [S, Nat.cast_zero, zero_mul, zero_div]
    have : H4.Spec.e 0 = 1 := by simp [H4.Spec.e]
    simp only [this, mul_one]; push_cast; rfl
  have hid := H4.count_identity (fun n => w.f n) b P (m' + 1) hm r N
  rw [sum_range_succ'] at hid
  have hterm : ∀ n : ℕ, (((w.f n * (if H4.Spec.sb b (P.eval (n : ℤ)) % (m' + 1) = r % (m' + 1)
      then (1 : ℝ) else 0)) : ℝ) : ℂ) = (w.f n : ℂ) *
      (if H4.Spec.sb b (P.eval (n : ℤ)) % (m' + 1) = r % (m' + 1) then (1 : ℂ) else 0) := by
    intro n; split_ifs <;> simp
  have hm0 : ((m' + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m')
  have key : (((∑ n ∈ range N, w.f n * (if H4.Spec.sb b (P.eval (n : ℤ)) % (m' + 1)
        = r % (m' + 1) then (1 : ℝ) else 0)) - (∑ n ∈ range N, w.f n) / ((m' + 1 : ℕ) : ℝ) : ℝ) : ℂ)
      = (1 / ((m' + 1 : ℕ) : ℂ)) * ∑ j ∈ range m', S (j + 1) N := by
    rw [Complex.ofReal_sub, Complex.ofReal_sum]
    simp_rw [hterm]
    rw [hid]
    change 1 / _ * (∑ k ∈ range m', S (k + 1) N + S 0 N) - _ = _
    rw [hS0]
    push_cast
    field_simp
    ring
  have hnorm : ‖∑ j ∈ range m', S (j + 1) N‖ ≤ m' * (C * ((N : ℝ) + 1) ^ (1 - c)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ range m', ‖S (j + 1) N‖ ≤ ∑ j ∈ range m', C * ((N : ℝ) + 1) ^ (1 - c) :=
          sum_le_sum (fun j hj => hC j hj N)
      _ = m' * (C * ((N : ℝ) + 1) ^ (1 - c)) := by simp
  have hpos : 0 ≤ C * ((N : ℝ) + 1) ^ (1 - c) := by positivity
  rw [← Real.norm_eq_abs, ← Complex.norm_real, key, norm_mul]
  have h1m : ‖(1 / ((m' + 1 : ℕ) : ℂ))‖ = 1 / ((m' + 1 : ℕ) : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h1m]
  have hm1 : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
  calc 1 / ((m' + 1 : ℕ) : ℝ) * ‖∑ j ∈ range m', S (j + 1) N‖
      ≤ 1 / ((m' + 1 : ℕ) : ℝ) * (m' * (C * ((N : ℝ) + 1) ^ (1 - c))) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ C * ((N : ℝ) + 1) ^ (1 - c) := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hm1]
        push_cast
        nlinarith

/-- `(⌊x⌋ + 2)^{1−c} ≤ 2 x^{1−c}` for `x ≥ 2`. -/
lemma floor_pow_le (x : ℝ) (hx : 2 ≤ x) (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    (((⌊x⌋₊ + 1 : ℕ) : ℝ) + 1) ^ (1 - c) ≤ 2 * x ^ (1 - c) := by
  have hX : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have h1 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) + 1 ≤ 2 * x := by push_cast; linarith
  have h0 : (0 : ℝ) ≤ ((⌊x⌋₊ + 1 : ℕ) : ℝ) + 1 := by positivity
  calc (((⌊x⌋₊ + 1 : ℕ) : ℝ) + 1) ^ (1 - c) ≤ (2 * x) ^ (1 - c) :=
        Real.rpow_le_rpow h0 h1 (by linarith)
    _ = 2 ^ (1 - c) * x ^ (1 - c) := Real.mul_rpow (by norm_num) (by linarith)
    _ ≤ 2 * x ^ (1 - c) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc (2 : ℝ) ^ (1 - c) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2

/-- `cor:res`, `g = 1`, integer count with a power-saving error, `P ∈ ℤ[x]`, every `d ≥ 1`
(PROVED). -/
theorem res_coprime_int_rate (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 2 ≤ m) (hcop : Nat.Coprime m (b - 1)) (a : ℤ) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |(cntInt b m (fun n => P.eval n) a x : ℝ) - x / m| ≤ C * x ^ (1 - c') := by
  obtain ⟨c, hc, hc1, C, hC0, hC⟩ := gl_count_rate .one (H4.weight_norm_le _ (Or.inl rfl))
    b hb P hd hlead (glbound_all b hb P hd hlead .one) m (by omega) hcop (a % m).toNat
  refine ⟨c, hc, 2 * C + 2, fun x hx => ?_⟩
  set X := ⌊x⌋₊ with hXdef
  have hp : ∀ n : ℕ, (sb b (P.eval (n : ℤ)) % m = (a % m).toNat % m) ↔
      ((sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD m]) := fun n =>
    (modEq_iff_nat m (by omega) a _).symm
  have hfl : cntInt b m (fun n => P.eval n) a x = cntInt b m (fun n => P.eval n) a (X : ℝ) := by
    unfold cntInt; rw [Nat.floor_natCast]
  rw [hfl, cntInt_nat b m _ a X _ hp]
  have hcard : (((range (X + 1)).filter
        (fun n : ℕ => sb b (P.eval (n : ℤ)) % m = (a % m).toNat % m)).card : ℝ)
      = ∑ n ∈ range (X + 1), (H4.Spec.Weight.one).f n *
          (if H4.Spec.sb b (P.eval (n : ℤ)) % m = (a % m).toNat % m then (1 : ℝ) else 0) := by
    rw [Finset.card_filter]; push_cast
    apply Finset.sum_congr rfl; intro n _
    split_ifs with h1 h2 h2
    · simp [H4.Spec.Weight.f]
    · exact (h2 h1).elim
    · exact (h1 h2).elim
    · simp
  have hsum : ∑ n ∈ range (X + 1), (H4.Spec.Weight.one).f n = ((X + 1 : ℕ) : ℝ) := by
    simp [H4.Spec.Weight.f]
  have hK := hC (X + 1)
  rw [← hcard, hsum] at hK
  have hXx : (X : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxX : x < (X : ℝ) + 1 := Nat.lt_floor_add_one x
  have hpow := floor_pow_le x hx c hc.le hc1
  have hx1 : 1 ≤ x ^ (1 - c) := Real.one_le_rpow (by linarith) (by linarith)
  have hA : C * ((((X + 1 : ℕ) : ℝ)) + 1) ^ (1 - c) ≤ C * (2 * x ^ (1 - c)) :=
    mul_le_mul_of_nonneg_left hpow hC0
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hd0 : 0 ≤ ((X : ℝ) + 1) / m - x / m := by
    rw [← sub_div]; exact div_nonneg (by linarith) hm0.le
  have hd1 : ((X : ℝ) + 1) / m - x / m ≤ 1 := by
    rw [← sub_div, div_le_one hm0]; linarith
  set t : ℝ := if (fun n : ℕ => sb b (P.eval (n : ℤ)) % m = (a % m).toNat % m) 0 then 1 else 0
  have ht : 0 ≤ t ∧ t ≤ 1 := by simp only [t]; split_ifs <;> norm_num
  push_cast at hK hA
  rw [abs_le] at hK ⊢
  constructor <;> nlinarith [hK.1, hK.2, ht.1, ht.2]

/-- `cor:res`, `g = 1`, prime count with a power-saving error, `P ∈ ℤ[x]`, every `d ≥ 1`
(PROVED). -/
theorem res_coprime_prime_rate (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (m : ℕ) (hm : 2 ≤ m) (hcop : Nat.Coprime m (b - 1)) (a : ℤ) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
      |(cntPrime b m (fun n => P.eval n) a x : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) / m|
        ≤ C * x ^ (1 - c') := by
  obtain ⟨c, hc, hc1, C, hC0, hC⟩ := gl_count_rate .primeInd (H4.weight_norm_le _ (Or.inr rfl))
    b hb P hd hlead (glbound_all b hb P hd hlead .primeInd) m (by omega) hcop (a % m).toNat
  refine ⟨c, hc, 2 * C, fun x hx => ?_⟩
  set X := ⌊x⌋₊ with hXdef
  have hp : ∀ n : ℕ, (sb b (P.eval (n : ℤ)) % m = (a % m).toNat % m) ↔
      ((sb b (P.eval (n : ℤ)) : ℤ) ≡ a [ZMOD m]) := fun n =>
    (modEq_iff_nat m (by omega) a _).symm
  have hfl : cntPrime b m (fun n => P.eval n) a x
      = cntPrime b m (fun n => P.eval n) a (X : ℝ) := by
    unfold cntPrime; rw [Nat.floor_natCast]
  rw [hfl, cntPrime_nat b m _ a X _ hp, primeCounting_eq_card]
  have hcard : (((range (X + 1)).filter
        (fun n : ℕ => n.Prime ∧ sb b (P.eval (n : ℤ)) % m = (a % m).toNat % m)).card : ℝ)
      = ∑ n ∈ range (X + 1), (H4.Spec.Weight.primeInd).f n *
          (if H4.Spec.sb b (P.eval (n : ℤ)) % m = (a % m).toNat % m then (1 : ℝ) else 0) := by
    rw [Finset.card_filter]; push_cast
    apply Finset.sum_congr rfl; intro n _
    by_cases hn : n.Prime
    · split_ifs with h1 h2 h2
      · simp [H4.Spec.Weight.f, hn]
      · exact (h2 h1.2).elim
      · exact (h1 ⟨hn, h2⟩).elim
      · simp
    · have : ¬ (n.Prime ∧ sb b (P.eval (n : ℤ)) % m = (a % m).toNat % m) := fun h => hn h.1
      simp [H4.Spec.Weight.f, hn]
  have hsum : ∑ n ∈ range (X + 1), (H4.Spec.Weight.primeInd).f n
      = (((range (X + 1)).filter Nat.Prime).card : ℝ) := by
    rw [Finset.card_filter]; push_cast
    apply Finset.sum_congr rfl; intro n _
    simp [H4.Spec.Weight.f]
  have hK := hC (X + 1)
  rw [← hcard, hsum] at hK
  have hpow := floor_pow_le x hx c hc.le hc1
  have hA : C * ((((X + 1 : ℕ) : ℝ)) + 1) ^ (1 - c) ≤ C * (2 * x ^ (1 - c)) :=
    mul_le_mul_of_nonneg_left hpow hC0
  calc _ ≤ C * ((((X + 1 : ℕ) : ℝ)) + 1) ^ (1 - c) := hK
    _ ≤ C * (2 * x ^ (1 - c)) := hA
    _ = 2 * C * x ^ (1 - c) := by ring

/-- the `P ∈ ℤ[x]` case of `H4P.Spec.res_coprime` (both halves, power-saving errors, every
`d ≥ 1`) (PROVED). -/
theorem res_coprime_Z (b : ℕ) (hb : 2 ≤ b) (m : ℕ) (hm : 2 ≤ m) (hcop : Nat.Coprime m (b - 1))
    (a : ℤ) :
    (∀ P : ℤ[X], 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      ∃ c' : ℝ, 0 < c' ∧ ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
        |(cntInt b m (fun n => P.eval n) a x : ℝ) - x / m| ≤ C * x ^ (1 - c')) ∧
    (∀ P : ℤ[X], 1 ≤ P.natDegree → 0 < P.leadingCoeff →
      ∃ c' : ℝ, 0 < c' ∧ ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
        |(cntPrime b m (fun n => P.eval n) a x : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) / m|
          ≤ C * x ^ (1 - c')) :=
  ⟨fun P hd hlead => res_coprime_int_rate b hb P hd hlead m hm hcop a,
   fun P hd hlead => res_coprime_prime_rate b hb P hd hlead m hm hcop a⟩

end H4P.Spec

#print axioms H4P.Spec.glbound_all
#print axioms H4P.Spec.gl_count_rate
#print axioms H4P.Spec.res_coprime_int_rate
#print axioms H4P.Spec.res_coprime_prime_rate
#print axioms H4P.Spec.res_coprime_Z
