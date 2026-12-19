import Mathlib
import DigitSums.H4.DivisorBound
/-!
# Elementary counting inputs for `prop:small-height` (Paper 1 §6.3–6.4)

* (K1) `K1`: `n ≤ φ(n) τ(n)`.
* (K2) `K2`: `∑_{q ≤ X, m ∣ q} 1/φ(q) ≪_ε X^ε / φ(m)`.
* (K3) `K3`: Rankin count `#{q ≤ X : p ∣ q → p ∣ s} ≪_ε (X s)^ε`.
* (K4) `K4`: `|τ(ψ)| ≤ √s` for every Dirichlet character `ψ` mod `s` (primitive or not),
  via Parseval on `ZMod s` and `τ(ψ, e_u) = ψ(u)⁻¹ τ(ψ)` for units `u`.
-/

open Finset ComplexConjugate

namespace DigitSums.H1.SH

theorem K1 (n : ℕ) : (n : ℝ) ≤ (Nat.totient n : ℝ) * (n.divisors.card : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have key : (n : ℕ) * ∏ p ∈ n.primeFactors, p ≤
      (Nat.totient n * n.divisors.card) * ∏ p ∈ n.primeFactors, p := by
    rw [mul_right_comm, Nat.totient_mul_prod_primeFactors, mul_assoc]
    apply Nat.mul_le_mul_left
    rw [Nat.card_divisors hn.ne', ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    intro p hp
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have : 1 ≤ n.factorization p :=
      Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hn.ne'
        (Nat.dvd_of_mem_primeFactors hp)
    calc p ≤ (p - 1) * 2 := by omega
      _ ≤ (p - 1) * (n.factorization p + 1) := Nat.mul_le_mul_left _ (by omega)
  have hpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have := Nat.le_of_mul_le_mul_right key hpos
  exact_mod_cast this

/-- `∑_{k ≤ X} 1/φ(k) ≪_ε X^ε`. -/
theorem sum_inv_totient_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ∑ k ∈ Icc 1 ⌊X⌋₊, (1 : ℝ) / Nat.totient k ≤ C * X ^ ε := by
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨C0, hC0, hτ⟩ := H4.tau_bound δ hδ0
  refine ⟨C0 * (1 + 1 / δ), by positivity, fun X hX => ?_⟩
  set N := ⌊X⌋₊
  have hX0 : 0 ≤ X := by linarith
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using hX)
  have h1 : ∀ k ∈ Icc 1 N, (1 : ℝ) / Nat.totient k ≤ C0 * X ^ δ * (1 / (k : ℝ)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hφ : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.mpr hk1
    have hK1 := K1 k
    have hkX : (k : ℝ) ≤ X := le_trans (by exact_mod_cast hkN) hNX
    have ht : ((k.divisors.card : ℕ) : ℝ) ≤ C0 * X ^ δ :=
      (hτ k hk1).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hkpos.le hkX hδ0.le) hC0.le)
    rw [div_le_iff₀ hφ]
    calc (1 : ℝ) = (1 / (k : ℝ)) * k := by field_simp
      _ ≤ (1 / (k : ℝ)) * (Nat.totient k * k.divisors.card) :=
          mul_le_mul_of_nonneg_left hK1 (by positivity)
      _ ≤ (1 / (k : ℝ)) * (Nat.totient k * (C0 * X ^ δ)) := by gcongr
      _ = C0 * X ^ δ * (1 / (k : ℝ)) * Nat.totient k := by ring
  have hH : ∑ k ∈ Icc 1 N, (1 / (k : ℝ)) ≤ 1 + Real.log X := by
    have := harmonic_le_one_add_log N
    simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
    have hl : Real.log N ≤ Real.log X :=
      Real.log_le_log (by exact_mod_cast hN1) hNX
    simp only [one_div]; linarith
  have hlog : Real.log X ≤ X ^ δ / δ := Real.log_le_rpow_div hX0 hδ0
  have hXδ : 1 ≤ X ^ δ := Real.one_le_rpow hX hδ0.le
  have hXε : X ^ ε = X ^ δ * X ^ δ := by
    rw [← Real.rpow_add (by linarith)]; congr 1; ring
  calc ∑ k ∈ Icc 1 N, (1 : ℝ) / Nat.totient k
      ≤ ∑ k ∈ Icc 1 N, C0 * X ^ δ * (1 / (k : ℝ)) := Finset.sum_le_sum h1
    _ = C0 * X ^ δ * ∑ k ∈ Icc 1 N, (1 / (k : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ C0 * X ^ δ * (1 + X ^ δ / δ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    _ ≤ C0 * X ^ δ * (X ^ δ * (1 + 1 / δ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : X ^ δ / δ = X ^ δ * (1 / δ) := by ring
        rw [this]; nlinarith [show 0 < 1 / δ by positivity]
    _ = C0 * (1 + 1 / δ) * X ^ ε := by rw [hXε]; ring

/-- (K2) `∑_{q ≤ X, m ∣ q} 1/φ(q) ≪_ε X^ε / φ(m)`. -/
theorem K2 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → ∀ m : ℕ, 1 ≤ m →
      ∑ q ∈ (Icc 1 ⌊X⌋₊).filter (m ∣ ·), (1 : ℝ) / Nat.totient q
        ≤ C * X ^ ε / Nat.totient m := by
  obtain ⟨C, hC, hS⟩ := sum_inv_totient_le ε hε
  refine ⟨C, fun X hX m hm => ?_⟩
  set N := ⌊X⌋₊
  have hφm : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr hm
  have hsub : (Icc 1 N).filter (m ∣ ·) ⊆ (Icc 1 N).image (m * ·) := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    obtain ⟨⟨hq1, hqN⟩, k, rfl⟩ := hq
    rw [Finset.mem_image]
    refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at hq1
      · exact hk
    · exact le_trans (Nat.le_mul_of_pos_left k hm) hqN
  have hinj : Set.InjOn (m * ·) (Icc 1 N : Set ℕ) := fun a _ b _ h =>
    Nat.eq_of_mul_eq_mul_left hm h
  calc ∑ q ∈ (Icc 1 N).filter (m ∣ ·), (1 : ℝ) / Nat.totient q
      ≤ ∑ q ∈ (Icc 1 N).image (m * ·), (1 : ℝ) / Nat.totient q :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ k ∈ Icc 1 N, (1 : ℝ) / Nat.totient (m * k) := Finset.sum_image hinj
    _ ≤ ∑ k ∈ Icc 1 N, (1 / (Nat.totient m : ℝ)) * (1 / Nat.totient k) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hφk : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.mpr hk1
        have hsup : ((Nat.totient m * Nat.totient k : ℕ) : ℝ) ≤ Nat.totient (m * k) := by
          exact_mod_cast Nat.totient_super_multiplicative m k
        push_cast at hsup
        rw [one_div_mul_one_div]
        exact one_div_le_one_div_of_le (by positivity) hsup
    _ = (1 / (Nat.totient m : ℝ)) * ∑ k ∈ Icc 1 N, (1 : ℝ) / Nat.totient k := by
        rw [Finset.mul_sum]
    _ ≤ (1 / (Nat.totient m : ℝ)) * (C * X ^ ε) :=
        mul_le_mul_of_nonneg_left (hS X hX) (by positivity)
    _ = C * X ^ ε / Nat.totient m := by ring

lemma geom_sum_le_inv {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    ∑ k ∈ range n, r ^ k ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq h1.ne n]
  have h2 : 0 < 1 - r := by linarith
  have : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  rw [this, div_le_iff₀ h2, inv_mul_cancel₀ h2.ne']
  have : 0 ≤ r ^ n := pow_nonneg h0 n
  linarith

/-- Euler-factor estimate used in the Rankin count. -/
lemma rankin_factor (δ : ℝ) (hδ : 0 < δ) (p : ℕ) (hp : 2 ≤ p) :
    (1 - ((p : ℝ) ^ δ)⁻¹)⁻¹ ≤
      (if (p : ℝ) < (2 : ℝ) ^ (1 / δ) then (1 - ((2 : ℝ) ^ δ)⁻¹)⁻¹ else 1) * (p : ℝ) ^ δ := by
  have hp0 : (0 : ℝ) < p := by positivity
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h2δ : (1 : ℝ) < 2 ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have hpδ : (2 : ℝ) ^ δ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by norm_num) hp2 hδ.le
  have hpδ1 : 1 ≤ (p : ℝ) ^ δ := by linarith
  split_ifs with h
  · have hr : ((p : ℝ) ^ δ)⁻¹ ≤ ((2 : ℝ) ^ δ)⁻¹ :=
      inv_anti₀ (by positivity) hpδ
    have hlt : ((2 : ℝ) ^ δ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2δ
    have hpos : 0 < 1 - ((2 : ℝ) ^ δ)⁻¹ := by linarith
    have hB : (1 - ((p : ℝ) ^ δ)⁻¹)⁻¹ ≤ (1 - ((2 : ℝ) ^ δ)⁻¹)⁻¹ :=
      inv_anti₀ hpos (by linarith)
    have hB1 : 0 ≤ (1 - ((2 : ℝ) ^ δ)⁻¹)⁻¹ := by positivity
    nlinarith
  · push Not at h
    have h1 : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
      have := Real.rpow_le_rpow (by positivity) h hδ.le
      rwa [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hδ.ne', Real.rpow_one] at this
    have hr : ((p : ℝ) ^ δ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) h1
    have hpos : (1 / 2 : ℝ) ≤ 1 - ((p : ℝ) ^ δ)⁻¹ := by linarith
    have : (1 - ((p : ℝ) ^ δ)⁻¹)⁻¹ ≤ 2 := by
      calc (1 - ((p : ℝ) ^ δ)⁻¹)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hpos
        _ = 2 := by norm_num
    linarith

open Classical in
/-- (K3) Rankin count of `s`-smooth-support integers up to `X`. -/
theorem K3 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → ∀ s : ℕ, 1 ≤ s →
      (((Icc 1 ⌊X⌋₊).filter (fun q => ∀ p, p.Prime → p ∣ q → p ∣ s)).card : ℝ)
        ≤ C * (X * s) ^ ε := by
  set δ := ε
  set B : ℝ := (1 - ((2 : ℝ) ^ δ)⁻¹)⁻¹ with hB
  have h2δ : (1 : ℝ) < 2 ^ δ := Real.one_lt_rpow (by norm_num) hε
  have hB1 : 1 ≤ B := by
    rw [hB]
    have h0 : 0 < ((2 : ℝ) ^ δ)⁻¹ := by positivity
    have hlt : ((2 : ℝ) ^ δ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2δ
    exact one_le_inv₀ (by linarith) |>.mpr (by linarith)
  set Pc : ℕ := ⌈(2 : ℝ) ^ (1 / δ)⌉₊
  refine ⟨B ^ Pc, fun X hX s hs => ?_⟩
  have hX0 : 0 ≤ X := by linarith
  set N := ⌊X⌋₊
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0
  set S := (Icc 1 N).filter (fun q => ∀ p, p.Prime → p ∣ q → p ∣ s) with hS
  set P := s.primeFactors with hP
  have hs0 : s ≠ 0 := by omega
  -- (A) Rankin's trick
  have hA : (S.card : ℝ) ≤ X ^ δ * ∑ q ∈ S, ((q : ℝ) ^ δ)⁻¹ := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    have hq' := (Finset.mem_filter.mp hq).1
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq').1
    have hqN : q ≤ N := (Finset.mem_Icc.mp hq').2
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
    have hqX : (q : ℝ) ≤ X := le_trans (by exact_mod_cast hqN) hNX
    have hqδ : (q : ℝ) ^ δ ≤ X ^ δ := Real.rpow_le_rpow hqpos.le hqX hε.le
    have hqδ0 : 0 < (q : ℝ) ^ δ := by positivity
    rw [Nat.cast_one, ← div_eq_mul_inv, le_div_iff₀ hqδ0, one_mul]
    exact hqδ
  -- (B) Euler product
  let v : ℕ → (P → ℕ) := fun q p => q.factorization p
  let F : (P → ℕ) → ℝ := fun f => ∏ p : P, (((p : ℕ) : ℝ) ^ δ)⁻¹ ^ (f p)
  have hsupp : ∀ q ∈ S, q.primeFactors ⊆ P := by
    intro q hq p hp
    have hq2 := (Finset.mem_filter.mp hq).2
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primeFactors.mpr ⟨hpp, hq2 p hpp (Nat.dvd_of_mem_primeFactors hp), hs0⟩
  have hq0 : ∀ q ∈ S, q ≠ 0 := by
    intro q hq
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    omega
  have hval : ∀ q ∈ S, ((q : ℝ) ^ δ)⁻¹ = F (v q) := by
    intro q hq
    have hqe : (q : ℝ) = ∏ p ∈ P, ((p : ℝ) ^ (q.factorization p)) := by
      have h1 : q = ∏ p ∈ P, p ^ (q.factorization p) := by
        conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (hq0 q hq)]
        rw [Finsupp.prod, Nat.support_factorization]
        apply Finset.prod_subset (hsupp q hq)
        intro p _ hp
        rw [Nat.factorization_eq_zero_of_not_dvd, pow_zero]
        intro hd
        exact hp (Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors (by assumption), hd, hq0 q hq⟩)
      have := congrArg (Nat.cast : ℕ → ℝ) h1
      push_cast at this
      exact this
    simp only [F, v]
    rw [Finset.prod_coe_sort P (fun p => (((p : ℕ) : ℝ) ^ δ)⁻¹ ^ (q.factorization p)), hqe,
      H4.prod_rpow_aux _ _ (fun p _ => by positivity), ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    rw [inv_pow, Real.rpow_pow_comm (by positivity)]
  have hinj : Set.InjOn v (S : Set ℕ) := by
    intro a ha b hb hab
    apply Nat.eq_of_factorization_eq (hq0 a ha) (hq0 b hb)
    intro p
    by_cases hp : p ∈ P
    · exact congrFun hab ⟨p, hp⟩
    · have ha' : p ∉ a.primeFactors := fun h => hp (hsupp a ha h)
      have hb' : p ∉ b.primeFactors := fun h => hp (hsupp b hb h)
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at ha' hb'
      rw [ha', hb']
  have himg : S.image v ⊆ Fintype.piFinset (fun _ : P => range (N + 1)) := by
    intro f hf
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hf
    rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_range]
    have := Nat.factorization_lt (p : ℕ) (hq0 q hq)
    have hqN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
    show q.factorization p < N + 1
    omega
  have hEuler : ∑ q ∈ S, ((q : ℝ) ^ δ)⁻¹ ≤
      ∏ p : P, ∑ k ∈ range (N + 1), (((p : ℕ) : ℝ) ^ δ)⁻¹ ^ k := by
    rw [Finset.prod_univ_sum]
    calc ∑ q ∈ S, ((q : ℝ) ^ δ)⁻¹ = ∑ q ∈ S, F (v q) := Finset.sum_congr rfl hval
      _ = ∑ f ∈ S.image v, F f := (Finset.sum_image hinj).symm
      _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : P => range (N + 1)), F f :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (fun f _ _ => by
            simp only [F]; exact Finset.prod_nonneg (fun p _ => by positivity))
  -- (C) bound each Euler factor
  set g : ℕ → ℝ := fun p => if (p : ℝ) < (2 : ℝ) ^ (1 / δ) then B else 1 with hg
  have hfac : ∏ p : P, ∑ k ∈ range (N + 1), (((p : ℕ) : ℝ) ^ δ)⁻¹ ^ k ≤
      ∏ p ∈ P, g p * (p : ℝ) ^ δ := by
    rw [← Finset.prod_coe_sort P (fun p => g p * (p : ℝ) ^ δ)]
    apply Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg (fun k _ => by positivity))
    intro p _
    have hp2 := (Nat.prime_of_mem_primeFactors p.2).two_le
    have hpδ : (1 : ℝ) < ((p : ℕ) : ℝ) ^ δ :=
      Real.one_lt_rpow (by exact_mod_cast (show 1 < (p : ℕ) by omega)) hε
    calc ∑ k ∈ range (N + 1), (((p : ℕ) : ℝ) ^ δ)⁻¹ ^ k
        ≤ (1 - (((p : ℕ) : ℝ) ^ δ)⁻¹)⁻¹ :=
          geom_sum_le_inv (by positivity) (inv_lt_one_of_one_lt₀ hpδ) _
      _ ≤ g p * ((p : ℕ) : ℝ) ^ δ := rankin_factor δ hε p hp2
  have hprod : ∏ p ∈ P, g p * (p : ℝ) ^ δ ≤ B ^ Pc * (s : ℝ) ^ δ := by
    rw [Finset.prod_mul_distrib]
    apply mul_le_mul _ _ (Finset.prod_nonneg (fun p _ => by positivity))
      (by positivity)
    · have h1 : ∏ p ∈ P, g p
          = B ^ (P.filter (fun p : ℕ => (p : ℝ) < (2 : ℝ) ^ (1 / δ))).card := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rw [h1]
      apply pow_le_pow_right₀ hB1
      calc (P.filter (fun p : ℕ => (p : ℝ) < (2 : ℝ) ^ (1 / δ))).card
          ≤ (Finset.range Pc).card := by
            apply Finset.card_le_card
            intro p hp
            rw [Finset.mem_filter] at hp
            rw [Finset.mem_range]
            have : (p : ℝ) < Pc := lt_of_lt_of_le hp.2 (Nat.le_ceil _)
            exact_mod_cast this
        _ = Pc := Finset.card_range Pc
    · rw [← H4.prod_rpow_aux _ _ (fun p _ => by positivity)]
      apply Real.rpow_le_rpow (Finset.prod_nonneg (fun p _ => by positivity)) _ hε.le
      have h := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd s)
      have h' : ((∏ p ∈ P, p : ℕ) : ℝ) ≤ s := by exact_mod_cast h
      push_cast at h'
      exact h'
  calc (S.card : ℝ) ≤ X ^ δ * ∑ q ∈ S, ((q : ℝ) ^ δ)⁻¹ := hA
    _ ≤ X ^ δ * (B ^ Pc * (s : ℝ) ^ δ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hEuler.trans (hfac.trans hprod)
    _ = B ^ Pc * (X * s) ^ ε := by
        rw [Real.mul_rpow hX0 (by positivity)]; ring

/-- Parseval for the additive Fourier transform on `ZMod s`. -/
lemma zmod_parseval (s : ℕ) [NeZero s] (f : ZMod s → ℂ) :
    ∑ t : ZMod s, ‖∑ a : ZMod s, f a * ZMod.stdAddChar (t * a)‖ ^ 2
      = (s : ℝ) * ∑ a : ZMod s, ‖f a‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, ← AddChar.map_neg_eq_conj,
    Finset.sum_mul_sum, Finset.mul_sum]
  have hprim := ZMod.isPrimitive_stdAddChar s
  have key : ∀ a b : ZMod s,
      ∑ t : ZMod s, f a * ZMod.stdAddChar (t * a) * (conj (f b) * ZMod.stdAddChar (-(t * b)))
        = f a * conj (f b) * (if a - b = 0 then (s : ℂ) else 0) := by
    intro a b
    have h := AddChar.sum_mulShift (ψ := ZMod.stdAddChar (N := s)) (a - b) hprim
    rw [ZMod.card, Nat.cast_ite, Nat.cast_zero] at h
    rw [← h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
  simp_rw [key, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- (K4) `|τ(ψ)| ≤ √s` for every Dirichlet character `ψ` mod `s` (primitive or not). -/
theorem K4 (s : ℕ) [NeZero s] (ψ : DirichletCharacter ℂ s) :
    ‖gaussSum ψ (ZMod.stdAddChar (N := s))‖ ≤ Real.sqrt s := by
  set τ := gaussSum ψ (ZMod.stdAddChar (N := s))
  set G : ZMod s → ℂ := fun t => ∑ a : ZMod s, ψ a * ZMod.stdAddChar (t * a) with hGdef
  have hG : ∀ u : (ZMod s)ˣ, ‖G u‖ = ‖τ‖ := by
    intro u
    have h := gaussSum_mulShift ψ (ZMod.stdAddChar (N := s)) u
    have hG' : gaussSum ψ (AddChar.mulShift (ZMod.stdAddChar (N := s)) u) = G u := by
      simp only [gaussSum, AddChar.mulShift_apply, G]
    rw [hG'] at h
    rw [show τ = ψ u * G u from h.symm, norm_mul, DirichletCharacter.unit_norm_eq_one, one_mul]
  let ι : (ZMod s)ˣ ↪ ZMod s := ⟨Units.val, Units.val_injective⟩
  have hU : ∑ u : (ZMod s)ˣ, ‖G u‖ ^ 2 ≤ ∑ t : ZMod s, ‖G t‖ ^ 2 := by
    have hm := Finset.sum_map Finset.univ ι (fun t => ‖G t‖ ^ 2)
    simp only [ι, Function.Embedding.coeFn_mk] at hm
    rw [← hm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => by positivity)
  have hψ : ∑ a : ZMod s, ‖ψ a‖ ^ 2 = Nat.totient s := by
    have hm := Finset.sum_map Finset.univ ι (fun t => ‖ψ t‖ ^ 2)
    simp only [ι, Function.Embedding.coeFn_mk] at hm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ι)), hm]
    · simp only [DirichletCharacter.unit_norm_eq_one, one_pow,
        Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]
    · intro a _ ha
      have hnu : ¬ IsUnit a := by
        rintro ⟨u, rfl⟩
        exact ha (Finset.mem_map_of_mem ι (Finset.mem_univ u))
      rw [MulChar.map_nonunit ψ hnu, norm_zero]
      norm_num
  have hP := zmod_parseval s (fun a => ψ a)
  have hφ : (0 : ℝ) < Nat.totient s := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))
  have hmain : (Nat.totient s : ℝ) * ‖τ‖ ^ 2 ≤ (Nat.totient s : ℝ) * s := by
    calc (Nat.totient s : ℝ) * ‖τ‖ ^ 2 = ∑ u : (ZMod s)ˣ, ‖G u‖ ^ 2 := by
          simp only [hG, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
            nsmul_eq_mul]
      _ ≤ ∑ t : ZMod s, ‖G t‖ ^ 2 := hU
      _ = (s : ℝ) * ∑ a : ZMod s, ‖ψ a‖ ^ 2 := hP
      _ = (Nat.totient s : ℝ) * s := by rw [hψ, mul_comm]
  have h2 : ‖τ‖ ^ 2 ≤ s := le_of_mul_le_mul_left hmain hφ
  calc ‖τ‖ = Real.sqrt (‖τ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt s := Real.sqrt_le_sqrt h2

/-- (K4), stated with `1 ≤ s`. -/
theorem K4' (s : ℕ) (hs : 1 ≤ s) (ψ : DirichletCharacter ℂ s) :
    haveI : NeZero s := ⟨by omega⟩
    ‖gaussSum ψ (ZMod.stdAddChar (N := s))‖ ≤ Real.sqrt s := by
  have : NeZero s := ⟨by omega⟩
  exact K4 s ψ

end DigitSums.H1.SH

#print axioms DigitSums.H1.SH.K1
#print axioms DigitSums.H1.SH.K2
#print axioms DigitSums.H1.SH.K3
#print axioms DigitSums.H1.SH.K4
#print axioms DigitSums.H1.SH.K4'
