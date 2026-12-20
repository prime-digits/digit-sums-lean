import DigitSums.H1.D1220.B3SamplerAssembly
import DigitSums.H1.D1220.B3Divisor

/-!
# D1220 / (b3): `Node_Tail` is proved (no inputs)

Paper 1 v4.3, proof of `thm:typeI-level-one`, low tail (l.1776-1781; with the shell
reduction l.1500-1503 the tail is `m < b^{n - ⌊εn/4⌋}`).  For `m < X`, `(u,q) = 1`, `‖G‖ ≤ 1`:
* `#{m < X : u ∣ m, m ≡ c (q)} ≤ X/(uq) + 1` (one class mod `uq`);
* `#{m < X : u ∣ m, (m,q) = 1} ≤ φ(q)(X/(uq) + 1)` (fibres over `m mod q`);
* `Σ_{u ≤ U} τ_k(u)/u ≤ (1 + log U)^k`, `Σ_{u ≤ U} τ_k(u) ≤ U(1 + log U)^k` (`B3Divisor`);
so the tail is `≤ 2X(1+log Q_0)(1+log U_0)^{C_0} + 2U_0Q_0(1+log U_0)^{C_0}
≤ C N n^{C_0+1}(b^{-εn/4} + b^{-εn})`.
-/

namespace D1220.B3

open SpecB1B5 D1220.B3Div
open scoped BigOperators Classical
open Finset

theorem card_class_le {X u q c : ℕ} (hu : 0 < u) (hq : 0 < q) (hcop : Nat.Coprime u q)
    (S : Finset ℕ) (hS : ∀ m ∈ S, m < X ∧ u ∣ m ∧ m % q = c) :
    (S.card : ℝ) ≤ (X : ℝ) / ((u : ℝ) * q) + 1 := by
  have hcard : S.card ≤ (Finset.range (X / (u * q) + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun m => m / (u * q)) ?_ ?_
    · intro m hm
      simp only [Finset.coe_range, Set.mem_Iio]
      have := Nat.div_le_div_right (c := u * q) (hS m hm).1.le
      omega
    · intro m hm m' hm' heq
      simp only at heq
      have h1 : m ≡ m' [MOD u] := by
        have a1 := (hS m hm).2.1; have a2 := (hS m' hm').2.1
        exact (Nat.modEq_zero_iff_dvd.mpr a1).trans (Nat.modEq_zero_iff_dvd.mpr a2).symm
      have h2 : m ≡ m' [MOD q] := by
        unfold Nat.ModEq; rw [(hS m hm).2.2, (hS m' hm').2.2]
      have h3 := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
      unfold Nat.ModEq at h3
      rw [← Nat.div_add_mod m (u * q), ← Nat.div_add_mod m' (u * q), heq, h3]
  rw [Finset.card_range] at hcard
  have h2 : ((X / (u * q) : ℕ) : ℝ) ≤ (X : ℝ) / ((u : ℝ) * q) := by
    have := Nat.cast_div_le (α := ℝ) (m := X) (n := u * q)
    simpa using this
  calc (S.card : ℝ) ≤ ((X / (u * q) + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := by push_cast; linarith

theorem coprime_mod_iff {q m : ℕ} : Nat.Coprime q (m % q) ↔ Nat.Coprime m q := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm q (m % q), ← Nat.gcd_rec]
  exact ⟨fun h => by rwa [Nat.gcd_comm], fun h => by rwa [Nat.gcd_comm]⟩

theorem card_unit_le {X u q : ℕ} (hu : 0 < u) (hq : 0 < q) (hcop : Nat.Coprime u q)
    (S : Finset ℕ) (hS : ∀ m ∈ S, m < X ∧ u ∣ m ∧ Nat.Coprime m q) :
    (S.card : ℝ) ≤ (Nat.totient q : ℝ) * ((X : ℝ) / ((u : ℝ) * q) + 1) := by
  set T := (Finset.range q).filter (fun c => q.Coprime c)
  have hmaps : ∀ m ∈ S, m % q ∈ T := by
    intro m hm
    simp only [T, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt _ hq, coprime_mod_iff.mpr (hS m hm).2.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  have hT : (T.card : ℝ) = Nat.totient q := by
    rw [Nat.totient_eq_card_coprime]
  rw [← hT, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun c _ => ?_
  refine card_class_le (c := c) hu hq hcop _ fun m hm => ?_
  rw [Finset.mem_filter] at hm
  exact ⟨(hS m hm.1).1, (hS m hm.1).2.1, hm.2⟩

/-- Trivial bound for one modulus. -/
theorem norm_typeIDisc_le_tail {X : ℕ} (G : ℕ → ℂ) (I : Finset ℕ) (hI : ∀ m ∈ I, m < X)
    (hG : ∀ m, ‖G m‖ ≤ 1) (U0 : ℕ) (α : ℕ → ℂ) (C0 : ℕ) (hα : ∀ u, ‖α u‖ ≤ (tauK C0 u : ℝ))
    {q : ℕ} (hq : 1 ≤ q) (a : ℕ) :
    ‖typeIDisc G I U0 α q a‖ ≤
      ∑ u ∈ Finset.Icc 1 U0, (tauK C0 u : ℝ) * (2 * ((X : ℝ) / ((u : ℝ) * q) + 1)) := by
  unfold typeIDisc
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (fun u hu => ?_))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun u _ _ => by positivity))
  rw [Finset.mem_filter, Finset.mem_Icc] at hu
  have hu0 : 0 < u := hu.1.1
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq
  have hsum : ∀ S : Finset ℕ, ‖∑ m ∈ S, G m‖ ≤ S.card := fun S => by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ S, ‖G m‖ ≤ ∑ _m ∈ S, (1 : ℝ) := Finset.sum_le_sum fun m _ => hG m
      _ = S.card := by simp
  have hA := card_class_le (X := X) (c := a % q) hu0 hq hu.2
    (I.filter (fun m => u ∣ m ∧ m % q = a % q)) fun m hm => by
      rw [Finset.mem_filter] at hm; exact ⟨hI m hm.1, hm.2.1, hm.2.2⟩
  have hB := card_unit_le (X := X) hu0 hq hu.2
    (I.filter (fun m => u ∣ m ∧ Nat.Coprime m q)) fun m hm => by
      rw [Finset.mem_filter] at hm; exact ⟨hI m hm.1, hm.2.1, hm.2.2⟩
  rw [norm_mul]
  refine mul_le_mul (hα u) ?_ (norm_nonneg _) (Nat.cast_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have h1 := (hsum _).trans hA
  have h2 : (Nat.totient q : ℝ)⁻¹ * ‖∑ m ∈ I.filter (fun m => u ∣ m ∧ Nat.Coprime m q), G m‖ ≤
      (X : ℝ) / ((u : ℝ) * q) + 1 := by
    rw [inv_mul_le_iff₀ hφ]; exact (hsum _).trans hB
  linarith

/-- The tail bound with explicit logarithms. -/
theorem typeISum_tail_le {X : ℕ} (W : ℕ) (G : ℕ → ℂ) (I : Finset ℕ) (hI : ∀ m ∈ I, m < X)
    (hG : ∀ m, ‖G m‖ ≤ 1) (U0 Q0 : ℕ) (α : ℕ → ℂ) (C0 : ℕ)
    (hα : ∀ u, ‖α u‖ ≤ (tauK C0 u : ℝ)) :
    typeISum W G I U0 Q0 α ≤
      2 * X * Lg Q0 * Lg U0 ^ C0 + 2 * Q0 * (U0 * Lg U0 ^ C0) := by
  unfold typeISum
  have hq : ∀ q ∈ (Finset.Icc 1 Q0).filter (fun q => Nat.Coprime q W),
      maxUnitNorm q (fun a => typeIDisc G I U0 α q a) ≤
        ∑ u ∈ Finset.Icc 1 U0, (tauK C0 u : ℝ) * (2 * ((X : ℝ) / ((u : ℝ) * q) + 1)) := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    exact maxUnitNorm_le (Finset.sum_nonneg fun u _ => by positivity) fun a _ =>
      norm_typeIDisc_le_tail G I hI hG U0 α C0 hα hq.1.1 a
  refine (Finset.sum_le_sum hq).trans ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun q _ _ => Finset.sum_nonneg fun u _ => by positivity).trans ?_
  have hexp : ∀ q ∈ Finset.Icc 1 Q0, ∑ u ∈ Finset.Icc 1 U0,
      (tauK C0 u : ℝ) * (2 * ((X : ℝ) / ((u : ℝ) * q) + 1)) =
      2 * X * (1 / (q : ℝ)) * ∑ u ∈ Finset.Icc 1 U0, (tauK C0 u : ℝ) / u +
        2 * ∑ u ∈ Finset.Icc 1 U0, (tauK C0 u : ℝ) := by
    intro q hq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu0 : (0 : ℝ) < u := by exact_mod_cast (Finset.mem_Icc.mp hu).1
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    field_simp
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have h1 := sum_inv_le_log Q0
  have h2 := sum_tauK_div_le U0 C0
  have h3 := sum_tauK_le U0 C0
  have hL : 0 ≤ Lg U0 ^ C0 := pow_nonneg (Lg_nonneg _) _
  have hs1 : 0 ≤ ∑ u ∈ Finset.Icc 1 U0, (tauK C0 u : ℝ) / u :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hs2 : 0 ≤ ∑ q ∈ Finset.Icc 1 Q0, (1 : ℝ) / q := Finset.sum_nonneg fun _ _ => by positivity
  simp only [Nat.add_sub_cancel]
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have e1 : 2 * (X : ℝ) * (∑ q ∈ Finset.Icc 1 Q0, (1 : ℝ) / q) *
      ∑ u ∈ Finset.Icc 1 U0, (tauK C0 u : ℝ) / u ≤ 2 * X * Lg Q0 * Lg U0 ^ C0 := by
    unfold Lg at *
    gcongr
  have e2 : (Q0 : ℝ) * (2 * ∑ u ∈ Finset.Icc 1 U0, (tauK C0 u : ℝ)) ≤
      2 * Q0 * (U0 * Lg U0 ^ C0) := by
    have : (0 : ℝ) ≤ Q0 := Nat.cast_nonneg _
    nlinarith
  linarith

/-- **`Node_Tail` is proved.** -/
theorem node_tail (b r C0 : ℕ) : Node_Tail b r C0 := by
  intro hb hr hC0 ε A hε hε1 hA
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  have hlog : 0 < Real.log b := Real.log_pos hb1
  set β : ℝ := 1 + Real.log b with hβ
  have hβ1 : 1 ≤ β := by linarith
  obtain ⟨K, hK, hKb⟩ := poly_mul_bpow_le' b hb ((C0 + 1 : ℕ) : ℝ) (ε / 4) A (by linarith)
  set C1 : ℝ := (2 * b * β ^ (C0 + 1) + 2 * β ^ C0) * K with hC1
  refine ⟨C1, by positivity, ?_⟩
  intro n hn G hG L R hL hLR hR U0 Q0 α hUQ hα
  set s := ⌊ε * n / 4⌋₊ with hs
  set X := b ^ (n - s) with hX
  set N : ℝ := ((b ^ n : ℕ) : ℝ) with hN
  set x : ℝ := (n : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by show (1 : ℝ) ≤ (n : ℝ); exact_mod_cast hn
  have hx0 : (0 : ℝ) < x := by linarith
  by_cases h0 : U0 = 0 ∨ Q0 = 0
  · rw [typeISum_eq_zero_of _ _ _ U0 Q0 α h0]; positivity
  push Not at h0
  have hI : ∀ m ∈ (Finset.Ico L R).filter (fun m => m < X), m < X :=
    fun m hm => (Finset.mem_filter.mp hm).2
  have hmain := typeISum_tail_le (radNat (b * r)) G _ hI hG U0 Q0 α C0 hα
  refine hmain.trans ?_
  -- sizes
  have hN1 : (1 : ℝ) ≤ N := by
    simp only [hN]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hNle : N ^ (1 - ε) ≤ N := by
    calc N ^ (1 - ε) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N := Real.rpow_one _
  have hU1 : (1 : ℝ) ≤ U0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0.1
  have hQ1 : (1 : ℝ) ≤ Q0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0.2
  have hUN : U0 ≤ b ^ n := by
    have : (U0 : ℝ) ≤ N := by nlinarith
    exact_mod_cast (show (U0 : ℝ) ≤ ((b ^ n : ℕ) : ℝ) from this)
  have hQN : Q0 ≤ b ^ n := by
    have : (Q0 : ℝ) ≤ N := by nlinarith
    exact_mod_cast (show (Q0 : ℝ) ≤ ((b ^ n : ℕ) : ℝ) from this)
  have hLgN : Lg (b ^ n) ≤ β * x := by
    unfold Lg; rw [Nat.cast_pow, Real.log_pow]
    simp only [hβ, hx]; nlinarith
  have hLU : Lg U0 ≤ β * x := (Lg_mono hUN).trans hLgN
  have hLQ : Lg Q0 ≤ β * x := (Lg_mono hQN).trans hLgN
  have hLU0 := Lg_nonneg U0
  have hLQ0 := Lg_nonneg Q0
  -- `X ≤ b N b^{-(ε/4) n}` and `N^{1-ε} ≤ N b^{-(ε/4) n}`
  have hsR : ε * n / 4 - 1 < (s : ℝ) := by
    have := Nat.lt_floor_add_one (ε * n / 4); simp only [hs]; linarith
  have hsn : s ≤ n := by
    have h1 : (s : ℝ) ≤ ε * n / 4 := Nat.floor_le (by positivity)
    have : (s : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hXle : (X : ℝ) ≤ b * N * (b : ℝ) ^ (-(ε / 4 * n)) := by
    have e : (b : ℝ) * N * (b : ℝ) ^ (-(ε / 4 * n)) = (b : ℝ) ^ ((1 : ℝ) + n + (-(ε / 4 * n))) := by
      rw [Real.rpow_add hb0, Real.rpow_add hb0, Real.rpow_one, Real.rpow_natCast, hN, Nat.cast_pow]
    rw [e, hX, Nat.cast_pow, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hb1.le
    rw [Nat.cast_sub hsn]
    nlinarith
  have hUQle : (U0 : ℝ) * Q0 ≤ N * (b : ℝ) ^ (-(ε / 4 * n)) := by
    refine hUQ.trans ?_
    simp only [hN, Nat.cast_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le, ← Real.rpow_add hb0]
    apply Real.rpow_le_rpow_of_exponent_le hb1.le
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  set E : ℝ := (b : ℝ) ^ (-(ε / 4 * n)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hXn : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hpow : x ^ C0 ≤ x ^ (C0 + 1) := pow_le_pow_right₀ hx1 (Nat.le_succ _)
  have hKx : x ^ (C0 + 1) * E ≤ K * x ^ (-A) := by
    have := hKb n hn
    rw [Real.rpow_natCast] at this
    exact this
  have hLUp : Lg U0 ^ C0 ≤ (β * x) ^ C0 := pow_le_pow_left₀ hLU0 hLU C0
  have t1 : 2 * (X : ℝ) * Lg Q0 * Lg U0 ^ C0 ≤
      2 * b * β ^ (C0 + 1) * N * (x ^ (C0 + 1) * E) := by
    calc 2 * (X : ℝ) * Lg Q0 * Lg U0 ^ C0 ≤ 2 * (b * N * E) * (β * x) * (β * x) ^ C0 := by
          gcongr
      _ = 2 * b * β ^ (C0 + 1) * N * (x ^ (C0 + 1) * E) := by ring
  have t2 : 2 * (Q0 : ℝ) * (U0 * Lg U0 ^ C0) ≤ 2 * β ^ C0 * N * (x ^ (C0 + 1) * E) := by
    calc 2 * (Q0 : ℝ) * (U0 * Lg U0 ^ C0) = 2 * ((U0 : ℝ) * Q0) * Lg U0 ^ C0 := by ring
      _ ≤ 2 * (N * E) * (β * x) ^ C0 := by gcongr
      _ = 2 * β ^ C0 * N * (x ^ C0 * E) := by ring
      _ ≤ 2 * β ^ C0 * N * (x ^ (C0 + 1) * E) := by gcongr
  have hNn : 0 ≤ N := by positivity
  calc 2 * (X : ℝ) * Lg Q0 * Lg U0 ^ C0 + 2 * Q0 * (U0 * Lg U0 ^ C0)
      ≤ (2 * b * β ^ (C0 + 1) + 2 * β ^ C0) * N * (x ^ (C0 + 1) * E) := by nlinarith
    _ ≤ (2 * b * β ^ (C0 + 1) + 2 * β ^ C0) * N * (K * x ^ (-A)) := by gcongr
    _ = C1 * N * x ^ (-A) := by rw [hC1]; ring

end D1220.B3
