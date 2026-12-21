import DigitSums.H4P.SpecD5.TIB_Nodes
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# H4P.SpecD5.TIB_Divisor — `DivisorNode` (second moment of the `k`-fold divisor function)

`∑_{M≤m<2M} τ_k(m)² ≤ 2 M (log 2M + 1)^{k²-1}`.

Route (elementary, classical):
1. `τ_k = ζ^k` (Dirichlet power), via the first-coordinate fibre decomposition of `finMulAntidiag`.
2. `τ_k(p^a) = C(a+k-1, a)` and `τ_k(p^a)² ≤ τ_{k²}(p^a)`, hence `τ_k² ≤ τ_{k²}` by multiplicativity.
3. `∑_{n≤N} τ_K(n) ≤ N (1 + log N)^{K-1}` by induction on `K` (hyperbola/harmonic bound).
-/

open Finset ArithmeticFunction

namespace H4P.SpecD5.TIB

/-- `ζ^k` as an `ℕ`-valued arithmetic function. -/
noncomputable abbrev zk (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k

lemma zk_succ_apply (k n : ℕ) (hn : n ≠ 0) : zk (k + 1) n = ∑ d ∈ n.divisors, zk k d := by
  unfold zk
  rw [pow_succ', ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal'
    (f := fun a b => ArithmeticFunction.zeta a * (ArithmeticFunction.zeta ^ k) b)]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have : n / d ≠ 0 := by
    have := Nat.pos_of_mem_divisors hd
    exact (Nat.div_pos (Nat.divisor_le hd) this).ne'
  simp [ArithmeticFunction.zeta_apply, this]

lemma zk_zero_apply (n : ℕ) : zk 0 n = if n = 1 then 1 else 0 := by
  simp [zk, ArithmeticFunction.one_apply]

lemma card_fiber (k m a : ℕ) (ha : a ∣ m) (hm : m ≠ 0) :
    ({g ∈ Nat.finMulAntidiag (k + 1) m | g 0 = a} : Finset (Fin (k + 1) → ℕ)).card
      = (Nat.finMulAntidiag k (m / a)).card := by
  have ha0 : a ≠ 0 := fun h => hm (by subst h; simpa using ha)
  have hdm : m / a ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) ha)
    (Nat.pos_of_ne_zero ha0)).ne'
  apply Finset.card_nbij' (fun g => Fin.tail g) (fun h => Fin.cons a h)
  · intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_finMulAntidiag] at hg ⊢
    refine ⟨?_, hdm⟩
    have h1 := hg.1.1
    rw [Fin.prod_univ_succ, hg.2] at h1
    exact Nat.eq_div_of_mul_eq_right ha0 h1
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_finMulAntidiag] at hh ⊢
    refine ⟨⟨?_, hm⟩, by simp⟩
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hh.1]
    exact Nat.mul_div_cancel' ha
  · intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter] at hg
    rw [← hg.2]
    exact Fin.cons_self_tail g
  · intro h _
    exact Fin.tail_cons _ _

lemma card_finMulAntidiag_eq_zk (k : ℕ) : ∀ m : ℕ, 1 ≤ m →
    (Nat.finMulAntidiag k m).card = zk k m := by
  induction k with
  | zero =>
    intro m hm
    rw [zk_zero_apply]
    by_cases h1 : m = 1
    · subst h1; simp [Nat.finMulAntidiag_one]
    · rw [if_neg h1, Nat.finMulAntidiag_zero_left h1]; simp
  | succ k ih =>
    intro m hm
    have hm0 : m ≠ 0 := by omega
    rw [zk_succ_apply k m hm0, ← Nat.sum_div_divisors m (fun d => zk k d)]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun g : Fin (k + 1) → ℕ => g 0)
      (t := m.divisors)]
    · refine Finset.sum_congr rfl (fun a ha => ?_)
      rw [card_fiber k m a (Nat.dvd_of_mem_divisors ha) hm0]
      apply ih
      exact (Nat.div_pos (Nat.divisor_le ha) (Nat.pos_of_mem_divisors ha))
    · intro g hg
      simp only [Finset.mem_coe, Nat.mem_divisors]
      exact ⟨Nat.dvd_of_mem_finMulAntidiag hg 0, hm0⟩

/-- Prime-power values: `τ_k(p^a) = C(a + k - 1, a)` for `k ≥ 1`, recorded as `C(a+k, k)` for `k+1`. -/
lemma zk_prime_pow (p : ℕ) (hp : p.Prime) (k : ℕ) :
    ∀ a : ℕ, zk (k + 1) (p ^ a) = Nat.choose (a + k) k := by
  induction k with
  | zero =>
    intro a
    have : zk 1 (p ^ a) = 1 := by
      simp [zk, ArithmeticFunction.zeta_apply, hp.ne_zero]
    simpa using this
  | succ k ih =>
    intro a
    rw [zk_succ_apply (k + 1) (p ^ a) (pow_ne_zero _ hp.ne_zero), Nat.divisors_prime_pow hp,
      Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    rw [Finset.sum_congr rfl (fun i _ => ih i)]
    -- hockey stick
    clear ih
    induction a with
    | zero => simp
    | succ a iha =>
      rw [Finset.sum_range_succ, iha]
      rw [show a + 1 + (k + 1) = (a + (k + 1)) + 1 by ring, Nat.choose_succ_succ']
      rw [show a + 1 + k = a + (k + 1) by ring]
      ring

/-- `C(a+j,j)² ≤ C(a+J,J)` for `J = j² + 2j` (`J + 1 = (j+1)²`). -/
lemma choose_sq_le (j : ℕ) : ∀ a : ℕ,
    (Nat.choose (a + j) j) ^ 2 ≤ Nat.choose (a + (j * j + 2 * j)) (j * j + 2 * j) := by
  intro a
  induction a with
  | zero => simp
  | succ a ih =>
    set J := j * j + 2 * j with hJ
    have e1 : Nat.choose (a + 1 + j) j * (a + 1) = Nat.choose (a + j) j * (a + j + 1) := by
      have := Nat.choose_mul_succ_eq (a + j) j
      rw [show a + j + 1 - j = a + 1 by omega] at this
      rw [show a + 1 + j = a + j + 1 by ring]
      linarith
    have e2 : Nat.choose (a + 1 + J) J * (a + 1) = Nat.choose (a + J) J * (a + J + 1) := by
      have := Nat.choose_mul_succ_eq (a + J) J
      rw [show a + J + 1 - J = a + 1 by omega] at this
      rw [show a + 1 + J = a + J + 1 by ring]
      linarith
    set u := Nat.choose (a + j) j
    set u' := Nat.choose (a + 1 + j) j
    set v := Nat.choose (a + J) J
    set v' := Nat.choose (a + 1 + J) J
    have key : (a + j + 1) ^ 2 ≤ (a + 1) * (a + J + 1) := by
      rw [hJ]; nlinarith [Nat.zero_le (j * j * a)]
    have h3 : ((a + 1) * u') ^ 2 ≤ (a + 1) ^ 2 * v' := by
      calc ((a + 1) * u') ^ 2 = (a + j + 1) ^ 2 * u ^ 2 := by
            rw [mul_comm, e1]; ring
        _ ≤ ((a + 1) * (a + J + 1)) * v := Nat.mul_le_mul key ih
        _ = (a + 1) * ((a + 1) * v') := by rw [mul_comm (a+1) v', e2]; ring
        _ = (a + 1) ^ 2 * v' := by ring
    have hpos : 0 < (a + 1) ^ 2 := by positivity
    have : (a + 1) ^ 2 * u' ^ 2 ≤ (a + 1) ^ 2 * v' := by
      calc (a + 1) ^ 2 * u' ^ 2 = ((a + 1) * u') ^ 2 := by ring
        _ ≤ _ := h3
    exact Nat.le_of_mul_le_mul_left this hpos

/-- Generic: prime-power comparison of multiplicative `ℕ`-functions gives pointwise comparison. -/
lemma le_of_prime_pow_le (f g : ℕ → ℕ)
    (hf : ∀ m n, Nat.Coprime m n → f (m * n) = f m * f n)
    (hg : ∀ m n, Nat.Coprime m n → g (m * n) = g m * g n)
    (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (h : ∀ p a : ℕ, p.Prime → 0 < a → f (p ^ a) ≤ g (p ^ a)) :
    ∀ n : ℕ, n ≠ 0 → f n ≤ g n := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => intro h0; exact absurd rfl h0
  | one => intro _; rw [hf1, hg1]
  | prime_pow p a hp ha => intro _; exact h p a hp ha
  | coprime a b ha hb hab iha ihb =>
    intro _
    rw [hf a b hab, hg a b hab]
    exact Nat.mul_le_mul (iha (by omega)) (ihb (by omega))

lemma zk_mult (k : ℕ) : (zk k).IsMultiplicative :=
  ArithmeticFunction.IsMultiplicative.pow ArithmeticFunction.isMultiplicative_zeta

lemma zk_mul_coprime (k : ℕ) {m n : ℕ} (h : Nat.Coprime m n) : zk k (m * n) = zk k m * zk k n :=
  (zk_mult k).map_mul_of_coprime h

lemma zk_sq_le (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hn : n ≠ 0) : (zk k n) ^ 2 ≤ zk (k ^ 2) n := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hK : (j + 1) ^ 2 = (j * j + 2 * j) + 1 := by ring
  refine le_of_prime_pow_le (fun n => (zk (j + 1) n) ^ 2) (fun n => zk ((j + 1) ^ 2) n)
    (fun m n h => by simp only [zk_mul_coprime _ h]; ring) (fun m n h => zk_mul_coprime _ h)
    (by simp [(zk_mult (j + 1)).map_one]) ((zk_mult _).map_one) ?_ n hn
  intro p a hp _
  rw [hK, zk_prime_pow p hp, zk_prime_pow p hp]
  have := choose_sq_le j a
  rw [show a + (j * j + 2 * j) = a + (j * j + 2 * j) from rfl]
  exact this

/-- `∑_{n≤N} τ_{K+1}(n) ≤ N (1 + log N)^K`. -/
lemma sum_zk_le (K : ℕ) : ∀ N : ℕ, 1 ≤ N →
    ((∑ n ∈ Ioc 0 N, zk (K + 1) n : ℕ) : ℝ) ≤ N * (1 + Real.log N) ^ K := by
  induction K with
  | zero =>
    intro N hN
    simp only [zero_add, pow_one, pow_zero, mul_one]
    rw [ArithmeticFunction.sum_Ioc_zeta]
  | succ K ih =>
    intro N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
    have step : ∑ n ∈ Ioc 0 N, zk (K + 1 + 1) n
        = ∑ n ∈ Ioc 0 N, ArithmeticFunction.zeta n * ∑ m ∈ Ioc 0 (N / n), zk (K + 1) m := by
      rw [← ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [show zk (K + 1 + 1) = ArithmeticFunction.zeta * zk (K + 1) from pow_succ' _ _]
    rw [step, Nat.cast_sum]
    have hterm : ∀ n ∈ Ioc 0 N,
        ((ArithmeticFunction.zeta n * ∑ m ∈ Ioc 0 (N / n), zk (K + 1) m : ℕ) : ℝ)
          ≤ (1 + Real.log N) ^ K * N * (n : ℝ)⁻¹ := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
      have hz : ArithmeticFunction.zeta n = 1 := by
        simp [ArithmeticFunction.zeta_apply, hn.1.ne']
      rw [hz, one_mul]
      have hq : 1 ≤ N / n := Nat.div_pos hn.2 hn.1
      have h1 := ih (N / n) hq
      have hq0 : (0 : ℝ) < ((N / n : ℕ) : ℝ) := by exact_mod_cast hq
      have hqle : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / n := Nat.cast_div_le
      have hlog : Real.log ((N / n : ℕ) : ℝ) ≤ Real.log N :=
        Real.log_le_log hq0 (by exact_mod_cast Nat.div_le_self N n)
      have hp : (1 + Real.log ((N / n : ℕ) : ℝ)) ^ K ≤ (1 + Real.log N) ^ K := by
        apply pow_le_pow_left₀
        · have : 0 ≤ Real.log ((N / n : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
          linarith
        · linarith
      calc ((∑ m ∈ Ioc 0 (N / n), zk (K + 1) m : ℕ) : ℝ)
          ≤ ((N / n : ℕ) : ℝ) * (1 + Real.log ((N / n : ℕ) : ℝ)) ^ K := h1
        _ ≤ ((N : ℝ) / n) * (1 + Real.log N) ^ K :=
            mul_le_mul hqle hp (by positivity) (by positivity)
        _ = (1 + Real.log N) ^ K * N * (n : ℝ)⁻¹ := by field_simp
    calc (∑ n ∈ Ioc 0 N, ((ArithmeticFunction.zeta n * ∑ m ∈ Ioc 0 (N / n), zk (K + 1) m : ℕ) : ℝ))
        ≤ ∑ n ∈ Ioc 0 N, (1 + Real.log N) ^ K * N * (n : ℝ)⁻¹ := Finset.sum_le_sum hterm
      _ = (1 + Real.log N) ^ K * N * ∑ n ∈ Ioc 0 N, (n : ℝ)⁻¹ := by rw [← Finset.mul_sum]
      _ ≤ (1 + Real.log N) ^ K * N * (1 + Real.log N) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hh := harmonic_le_one_add_log N
          have : ∑ n ∈ Ioc 0 N, (n : ℝ)⁻¹ = (harmonic N : ℝ) := by
            rw [harmonic_eq_sum_Icc]
            push_cast
            apply Finset.sum_congr _ (fun _ _ => rfl)
            ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
          rw [this]; exact hh
      _ = N * (1 + Real.log N) ^ (K + 1) := by ring

/-- **`DivisorNode`**: `∑_{M≤m<2M} τ_k(m)² ≤ 2 M (log 2M + 1)^{k²-1}`. -/
theorem divisorNode : DivisorNode := by
  intro k hk
  refine ⟨2, by norm_num, fun M hM => ?_⟩
  have hK : k ^ 2 = (k ^ 2 - 1) + 1 := by have : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk; omega
  set N := ⌊2 * M⌋₊ with hNdef
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hsub : dyadM M ⊆ Ioc 0 N := by
    intro m hm
    unfold dyadM at hm
    rw [Finset.mem_filter] at hm
    rw [Finset.mem_Ioc]
    refine ⟨?_, Nat.le_floor hm.2.2.le⟩
    have : (0 : ℝ) < m := lt_of_lt_of_le (by linarith) hm.2.1
    exact_mod_cast this
  have h1 : ∑ m ∈ dyadM M, ((tauK k m : ℝ)) ^ 2 ≤ ∑ m ∈ Ioc 0 N, ((zk (k ^ 2) m : ℕ) : ℝ) := by
    calc ∑ m ∈ dyadM M, ((tauK k m : ℝ)) ^ 2
        ≤ ∑ m ∈ dyadM M, ((zk (k ^ 2) m : ℕ) : ℝ) := by
          apply Finset.sum_le_sum
          intro m hm
          have hm0 : m ≠ 0 := (Finset.mem_Ioc.1 (hsub hm)).1.ne'
          have := zk_sq_le k hk m hm0
          have h2 : tauK k m = zk k m := card_finMulAntidiag_eq_zk k m (Nat.pos_of_ne_zero hm0)
          rw [h2]
          exact_mod_cast this
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have h2 := sum_zk_le (k ^ 2 - 1) N hN1
  rw [← hK, Nat.cast_sum] at h2
  have hNle : (N : ℝ) ≤ 2 * M := Nat.floor_le (by linarith)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlog : Real.log N ≤ Real.log (2 * M) := Real.log_le_log hN0 hNle
  have hl0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hp : (1 + Real.log N) ^ (k ^ 2 - 1) ≤ (Real.log (2 * M) + 1) ^ (k ^ 2 - 1) := by
    apply pow_le_pow_left₀ (by linarith); linarith
  calc ∑ m ∈ dyadM M, ((tauK k m : ℝ)) ^ 2 ≤ N * (1 + Real.log N) ^ (k ^ 2 - 1) :=
        h1.trans h2
    _ ≤ (2 * M) * (Real.log (2 * M) + 1) ^ (k ^ 2 - 1) :=
        mul_le_mul hNle hp (by positivity) (by positivity)
    _ = 2 * M * (Real.log (2 * M) + 1) ^ (k ^ 2 - 1) := by ring

end H4P.SpecD5.TIB

#print axioms H4P.SpecD5.TIB.divisorNode
