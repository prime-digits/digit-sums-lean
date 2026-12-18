import DigitSums.H4P.HL.C_L1b
import DigitSums.H4P.HL.C_T7b

/-!
# Node U6 (Duet C): character expansion for `cor:prime-tuples`

Blueprint node **U6** (paper v3, line 651; `BLUEPRINT.md` §1f): "expanding the digit-sum
congruence indicators `1_{s_{b_i}(P_i(n)) ≡ a_i (mod m_i)}` into nonresonant characters
`γ = j/m_i` (`1 ≤ j < m_i`, since `(m_i, b_i − 1) = 1`) reduces the correlation discrepancy along
`x + Q_1(h), …, x + Q_ℓ(h)` to polynomial counting averages … where at least one slot `i₀`
carries a nonresonant digit phase `e(γ s_{b_{i₀}}(P_{i₀}(n)))`. Rescaling `f̃_i = f_i / log(2N)`
makes every factor `1`-bounded."

Formalized here, for exactly the discrepancy of `SpecHL.prime_tuples`:
* `indicator_char_sum`: `1_{s ≡ a (mod m)} = m^{-1} ∑_{t<m} e(t(s − a)/m)`;
* `nonresonant_slot`: for `(m, b − 1) = 1`, `1 ≤ t < m`: `(b − 1)·(t/m) ∉ ℤ` (the hypothesis
  `hγ` of `SpecHL.ur_uniform` with `γ = t/m`);
* `tuples_char_expansion`: the discrepancy
  `∑_{x≤N, h≤H} ∏_i Λ(x+Q_i(h)) 1[…] − (∏_i m_i^{-1}) ∑_{x≤N,h≤H} ∏_i Λ(x+Q_i(h))`
  equals `∑_{τ ≠ 0} c(τ) Corr(τ)`, `τ` over `∏_i {0,…,m_i−1}`, with
  `c(τ) = ∏_i m_i^{-1} e(−τ_i a_i/m_i)` (`|c(τ)| = ∏ m_i^{-1}`) and
  `Corr(τ) = ∑_{x,h} ∏_i Λ(x+Q_i(h)) e(τ_i s_{b_i}(P_i(x+Q_i(h)))/m_i)`;
* `tuple_nonresonant`: every `τ ≠ 0` has a slot `i₀` with `1 ≤ τ_{i₀} < m_{i₀}` and
  `(b_{i₀} − 1) τ_{i₀}/m_{i₀} ∉ ℤ`;
* `tuples_discrepancy_le`: `|discrepancy| ≤ ∑_{τ≠0} (∏_i m_i^{-1}) |Corr(τ)|`;
* `vMZ_div_log_le`: `|Λ(n)/log M| ≤ 1` for `n ≤ M`, `M ≥ 2` (the rescaling).
-/

open Finset

namespace DigitSums.H4P.HL.C

open H4P.SpecHL

lemma e_eq_one_iff (u : ℝ) : e u = 1 ↔ ∃ z : ℤ, u = z := by
  unfold e
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : (u : ℂ) = n := by
      apply mul_left_cancel₀ h2; rw [hn]; ring
    exact_mod_cast this
  · rintro ⟨z, rfl⟩; exact ⟨z, by push_cast; ring⟩

lemma e_nat_mul' (t : ℕ) (u : ℝ) : e (t * u) = e u ^ t := by
  unfold e; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- `1_{s ≡ a (mod m)} = m^{-1} ∑_{t<m} e(t(s − a)/m)`. -/
theorem indicator_char_sum (m : ℕ) (hm : 1 ≤ m) (s a : ℕ) :
    (if s % m = a % m then (1 : ℂ) else 0) =
      (1 / (m : ℂ)) * ∑ t ∈ range m, e ((t : ℝ) * ((s : ℝ) - a) / m) := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  set u : ℝ := ((s : ℝ) - a) / m with hu
  have hsum : ∑ t ∈ range m, e ((t : ℝ) * ((s : ℝ) - a) / m) = ∑ t ∈ range m, e u ^ t := by
    apply sum_congr rfl; intro t _; rw [← e_nat_mul']; congr 1; rw [hu]; ring
  rw [hsum]
  have hiff : e u = 1 ↔ s % m = a % m := by
    rw [e_eq_one_iff]
    constructor
    · rintro ⟨z, hz⟩
      have : ((s : ℤ) - a) = z * m := by
        have : (s : ℝ) - a = z * m := by rw [← hz, hu]; field_simp
        exact_mod_cast this
      have hd : (m : ℤ) ∣ (s : ℤ) - a := ⟨z, by rw [this]; ring⟩
      exact Nat.modEq_iff_dvd.mpr (by
        rw [show (a : ℤ) - s = -((s : ℤ) - a) by ring]; exact (dvd_neg).mpr hd)
    · intro h
      have hd : (m : ℤ) ∣ (a : ℤ) - s := Nat.modEq_iff_dvd.mp h
      obtain ⟨z, hz⟩ := hd
      refine ⟨-z, ?_⟩
      rw [hu]
      have : (a : ℝ) - s = m * z := by exact_mod_cast hz
      field_simp; push_cast; linarith
  split_ifs with h
  · have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    rw [hiff.mpr h]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    field_simp
  · have hne : e u ≠ 1 := fun h' => h (hiff.mp h')
    rw [geom_sum_eq hne]
    have : e u ^ m = 1 := by
      rw [← e_nat_mul', e_eq_one_iff]
      exact ⟨(s : ℤ) - a, by rw [hu]; field_simp; push_cast; ring⟩
    rw [this, sub_self, zero_div, mul_zero]

/-- Nonresonance: `(m, b − 1) = 1`, `1 ≤ t < m` ⟹ `(b − 1)(t/m) ∉ ℤ`. -/
theorem nonresonant_slot (b m t : ℕ) (hb : 2 ≤ b) (hcop : Nat.Coprime m (b - 1)) (ht1 : 1 ≤ t)
    (htm : t < m) : ∀ z : ℤ, ((b : ℝ) - 1) * ((t : ℝ) / m) ≠ z := by
  intro z hz
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have h1 : (((b - 1 : ℕ) : ℤ) * t : ℤ) = z * m := by
    have : ((b : ℝ) - 1) * t = z * m := by
      rw [← hz]; field_simp
    have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have : (((b - 1 : ℕ) : ℝ) * t) = z * m := by rw [hb1]; exact this
    exact_mod_cast this
  have hd : m ∣ (b - 1) * t := by
    have : (m : ℤ) ∣ (((b - 1) * t : ℕ) : ℤ) := ⟨z, by push_cast; rw [h1]; ring⟩
    exact Int.natCast_dvd_natCast.mp this
  have := hcop.dvd_of_dvd_mul_left hd
  have := Nat.le_of_dvd (by omega) this
  omega

/-- The coefficient `c(τ) = ∏_i m_i^{-1} e(−τ_i a_i / m_i)`. -/
noncomputable def coefT {ℓ : ℕ} (m a : Fin ℓ → ℕ) (τ : Fin ℓ → ℕ) : ℂ :=
  ∏ i, ((1 / (m i : ℂ)) * e (-((τ i : ℝ) * (a i : ℝ)) / m i))

/-- The twisted correlation `Corr(τ) = ∑_{x≤N, h≤H} ∏_i Λ(x+Q_i(h)) e(τ_i s_{b_i}(P_i(·))/m_i)`. -/
noncomputable def corrT {ℓ : ℕ} (Q P : Fin ℓ → Polynomial ℤ) (b m : Fin ℓ → ℕ) (N H : ℕ)
    (τ : Fin ℓ → ℕ) : ℂ :=
  ∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∏ i, ((vMZ ((x : ℤ) + (Q i).eval (h : ℤ)) : ℂ) *
    e ((τ i : ℝ) * (sb (b i) ((P i).eval ((x : ℤ) + (Q i).eval (h : ℤ))) : ℝ) / m i))

/-- The tuple set `∏_i {0, …, m_i − 1}`. -/
def tuplesT {ℓ : ℕ} (m : Fin ℓ → ℕ) : Finset (Fin ℓ → ℕ) := Fintype.piFinset (fun i => range (m i))

lemma zero_mem_tuplesT {ℓ : ℕ} (m : Fin ℓ → ℕ) (hm : ∀ i, 1 ≤ m i) :
    (fun _ => 0) ∈ tuplesT m := by
  rw [tuplesT, Fintype.mem_piFinset]; intro i; simp; exact hm i

/-- **U6, character expansion.** The discrepancy of `SpecHL.prime_tuples` is
`∑_{τ ∈ ∏{0..m_i−1}, τ ≠ 0} c(τ) Corr(τ)`. -/
theorem tuples_char_expansion {ℓ : ℕ} (Q P : Fin ℓ → Polynomial ℤ) (b m a : Fin ℓ → ℕ)
    (hm : ∀ i, 1 ≤ m i) (N H : ℕ) :
    (((∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∏ i, vMZ ((x : ℤ) + (Q i).eval (h : ℤ)) *
          (if sb (b i) ((P i).eval ((x : ℤ) + (Q i).eval (h : ℤ))) % m i = a i % m i
            then 1 else 0))
      - (∏ i, (1 / (m i : ℝ))) *
          ∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∏ i, vMZ ((x : ℤ) + (Q i).eval (h : ℤ)) : ℝ) : ℂ)
      = ∑ τ ∈ (tuplesT m).erase (fun _ => 0), coefT m a τ * corrT Q P b m N H τ := by
  -- pointwise expansion
  have hpt : ∀ x h : ℕ, ((∏ i, vMZ ((x : ℤ) + (Q i).eval (h : ℤ)) *
      (if sb (b i) ((P i).eval ((x : ℤ) + (Q i).eval (h : ℤ))) % m i = a i % m i
        then (1 : ℝ) else 0) : ℝ) : ℂ) =
      ∑ τ ∈ tuplesT m, coefT m a τ * ∏ i, ((vMZ ((x : ℤ) + (Q i).eval (h : ℤ)) : ℂ) *
        e ((τ i : ℝ) * (sb (b i) ((P i).eval ((x : ℤ) + (Q i).eval (h : ℤ))) : ℝ) / m i)) := by
    intro x h
    push_cast
    have hind : ∀ i, (if sb (b i) ((P i).eval ((x : ℤ) + (Q i).eval (h : ℤ))) % m i = a i % m i
        then (1 : ℂ) else 0) = (1 / (m i : ℂ)) * ∑ t ∈ range (m i),
          e ((t : ℝ) * ((sb (b i) ((P i).eval ((x : ℤ) + (Q i).eval (h : ℤ))) : ℝ) - a i) / m i) :=
      fun i => indicator_char_sum (m i) (hm i) _ _
    have hc : ∀ (c : Prop) [Decidable c], (((if c then (1 : ℝ) else 0 : ℝ)) : ℂ) =
        if c then (1 : ℂ) else 0 := fun c _ => by split_ifs <;> simp
    simp_rw [hc, hind, mul_sum]
    rw [prod_univ_sum]
    unfold tuplesT coefT
    apply sum_congr rfl; intro τ _
    rw [← prod_mul_distrib]
    apply prod_congr rfl; intro i _
    have : e ((τ i : ℝ) * ((sb (b i) ((P i).eval ((x : ℤ) + (Q i).eval (h : ℤ))) : ℝ) - a i) / m i)
        = e (-((τ i : ℝ) * (a i : ℝ)) / m i) *
          e ((τ i : ℝ) * (sb (b i) ((P i).eval ((x : ℤ) + (Q i).eval (h : ℤ))) : ℝ) / m i) := by
      rw [← e_add]; congr 1; ring
    rw [this]; ring
  have hzero : coefT m a (fun _ => 0) * corrT Q P b m N H (fun _ => 0) =
      (((∏ i, (1 / (m i : ℝ))) *
        ∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∏ i, vMZ ((x : ℤ) + (Q i).eval (h : ℤ)) : ℝ) : ℂ) := by
    unfold coefT corrT
    push_cast
    simp [e]
  rw [Complex.ofReal_sub, ← hzero]
  rw [sub_eq_iff_eq_add, add_comm,
    Finset.add_sum_erase (tuplesT m) (fun τ => coefT m a τ * corrT Q P b m N H τ)
      (zero_mem_tuplesT m hm)]
  simp_rw [Complex.ofReal_sum]
  rw [show (∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ((∏ i, vMZ ((x : ℤ) + (Q i).eval (h : ℤ)) *
      (if sb (b i) ((P i).eval ((x : ℤ) + (Q i).eval (h : ℤ))) % m i = a i % m i
        then (1 : ℝ) else 0) : ℝ) : ℂ)) = _ from sum_congr rfl (fun x _ =>
          sum_congr rfl (fun h _ => hpt x h))]
  unfold corrT
  simp_rw [mul_sum]
  rw [Finset.sum_comm (s := tuplesT m)]
  refine sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_comm (s := tuplesT m)]

/-- **U6, nonresonance.** Every `τ ≠ 0` in `∏{0..m_i−1}` has a slot `i₀` with
`1 ≤ τ_{i₀} < m_{i₀}` and `(b_{i₀} − 1) τ_{i₀}/m_{i₀} ∉ ℤ`. -/
theorem tuple_nonresonant {ℓ : ℕ} (b m : Fin ℓ → ℕ) (hb : ∀ i, 2 ≤ b i)
    (hcop : ∀ i, Nat.Coprime (m i) (b i - 1)) (τ : Fin ℓ → ℕ)
    (hτ : τ ∈ (tuplesT m).erase (fun _ => 0)) :
    ∃ i₀, 1 ≤ τ i₀ ∧ τ i₀ < m i₀ ∧
      ∀ z : ℤ, ((b i₀ : ℝ) - 1) * ((τ i₀ : ℝ) / m i₀) ≠ z := by
  rw [mem_erase, tuplesT, Fintype.mem_piFinset] at hτ
  obtain ⟨hne, hmem⟩ := hτ
  have : ∃ i, τ i ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨i, hi⟩ := this
  have hlt := mem_range.mp (hmem i)
  exact ⟨i, by omega, hlt, nonresonant_slot (b i) (m i) (τ i) (hb i) (hcop i) (by omega) hlt⟩

lemma norm_coefT {ℓ : ℕ} (m a : Fin ℓ → ℕ) (τ : Fin ℓ → ℕ) :
    ‖coefT m a τ‖ = ∏ i, (1 / (m i : ℝ)) := by
  unfold coefT
  rw [norm_prod]
  apply prod_congr rfl; intro i _
  rw [norm_mul, norm_e, mul_one, norm_div, norm_one]
  simp

/-- **U6, the resulting bound.** `|discrepancy| ≤ ∑_{τ≠0} (∏_i m_i^{-1}) |Corr(τ)|`. -/
theorem tuples_discrepancy_le {ℓ : ℕ} (Q P : Fin ℓ → Polynomial ℤ) (b m a : Fin ℓ → ℕ)
    (hm : ∀ i, 1 ≤ m i) (N H : ℕ) :
    |(∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∏ i, vMZ ((x : ℤ) + (Q i).eval (h : ℤ)) *
          (if sb (b i) ((P i).eval ((x : ℤ) + (Q i).eval (h : ℤ))) % m i = a i % m i
            then 1 else 0))
      - (∏ i, (1 / (m i : ℝ))) *
          ∑ x ∈ Icc 1 N, ∑ h ∈ Icc 1 H, ∏ i, vMZ ((x : ℤ) + (Q i).eval (h : ℤ))|
      ≤ ∑ τ ∈ (tuplesT m).erase (fun _ => 0),
          (∏ i, (1 / (m i : ℝ))) * ‖corrT Q P b m N H τ‖ := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, tuples_char_expansion Q P b m a hm N H]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  apply sum_congr rfl; intro τ _
  rw [norm_mul, norm_coefT]

/-- **U6, rescaling.** `0 ≤ Λ(n) ≤ log M` for `n ≤ M` (`M ≥ 2`), so `|Λ(n)/log M| ≤ 1`. -/
theorem vMZ_div_log_le (M : ℝ) (hM : 2 ≤ M) (n : ℤ) (hn : (n : ℝ) ≤ M) :
    |vMZ n / Real.log M| ≤ 1 := by
  have hlog : 0 < Real.log M := Real.log_pos (by linarith)
  have h0 : 0 ≤ vMZ n := ArithmeticFunction.vonMangoldt_nonneg
  rw [abs_div, abs_of_nonneg h0, abs_of_pos hlog, div_le_one hlog]
  unfold vMZ vM
  rcases Nat.eq_zero_or_pos n.toNat with h | h
  · rw [h]; simp; exact hlog.le
  · calc (ArithmeticFunction.vonMangoldt n.toNat : ℝ) ≤ Real.log n.toNat :=
          ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log M := by
          apply Real.log_le_log (by exact_mod_cast h)
          have : ((n.toNat : ℤ) : ℝ) = n := by
            rw [Int.toNat_of_nonneg (by omega)]
          calc (n.toNat : ℝ) = ((n.toNat : ℤ) : ℝ) := by norm_cast
            _ = n := this
            _ ≤ M := hn

end DigitSums.H4P.HL.C

#print axioms DigitSums.H4P.HL.C.indicator_char_sum
#print axioms DigitSums.H4P.HL.C.nonresonant_slot
#print axioms DigitSums.H4P.HL.C.tuples_char_expansion
#print axioms DigitSums.H4P.HL.C.tuple_nonresonant
#print axioms DigitSums.H4P.HL.C.tuples_discrepancy_le
#print axioms DigitSums.H4P.HL.C.vMZ_div_log_le
