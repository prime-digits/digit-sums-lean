import DigitSums.UstarTools

/-!
# Theorem U* (MU26), packages W24–W28: the type I estimate (Part P3)

Source: `notes/round4-2026-11-25/lean-ledger/ustar/W0a-P3-full.tex` (the proof of
[MR15, Proposition 1] with the changes C1–C9 of Part P3 inserted; steps S0–S10). `q = 2`.

* Auxiliary: `geom_sum_conn` ((G) for consecutive integers in `[0, L)`), `fourier_inv`
  (finite Fourier inversion), `E3_general`, `E3_two_pow` ((E3) for `Λ = 2^s`, `s ≥ 2`,
  in the form `≤ 2sΛ`), `sum_sqrt_le`, `csls` (weighted Cauchy–Schwarz + (41*) + the large sieve
  with the Lean constant `U - 1 + 2Q²`), `gcd_split` (grouping by `d = gcd(k, m)`).
* S0 `S0`; S1 `S1_trivial`; S2 `S2_expand`; S5 `decomp` (a, b, e), `G1_bound` (c),
  `cc_parseval` (d), `norm_cp_le`; S6 `S6_card`, `cp_sq_sum`; S7–S9 `SpI_bound_params`;
  S3/S4 and S10 inside `prop1_main` (`κ = min(2μ, ν)` for every `d`, as allowed by Finding
  F:kappa of W0a; `ρ₁ = ⌊γ*⌋`); `E_le` is (P3.7) in the form used; `KIlean_le`:
  `2A₁^{1/2}(√3+4) ≤ 14.92`.
* Results: `prop1_main` (main branch, constant `KIlean`), `prop1` (Proposition 1, `K_I = 15`,
  both branches), `cor_first` and `typeI_bound` (the corollary, constant `4K_I = 60`).

No published input is taken as a hypothesis: the large sieve is the project's
`ClassicalIneq.large_sieve_farey` (through `UstarTools.large_sieve_LS`).

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

namespace DigitSums.UstarTypeI

open Finset Real DigitSums DigitSums.UstarDefs DigitSums.UstarTools ComplexConjugate
open scoped Classical

/-! ## Auxiliary results -/

/-- `A₁ = 1 + log 2`. -/
noncomputable def A1 : ℝ := 1 + Real.log 2

theorem minSin_mono {U V : ℝ} (h : U ≤ V) (ξ : ℝ) : minSin U ξ ≤ minSin V ξ := by
  unfold minSin; split_ifs
  · exact h
  · exact min_le_min h le_rfl

/-- The geometric bound for `Σ_{w<K} e(ξ)^w`. -/
theorem geom_range_le (K : ℕ) (ξ : ℝ) : ‖∑ w ∈ range K, ee ξ ^ w‖ ≤ minSin K ξ := by
  have htriv : ‖∑ w ∈ range K, ee ξ ^ w‖ ≤ K := by
    calc ‖∑ w ∈ range K, ee ξ ^ w‖ ≤ ∑ w ∈ range K, ‖ee ξ ^ w‖ := norm_sum_le _ _
      _ = K := by simp [norm_pow, norm_ee]
  unfold minSin
  split_ifs with hs
  · exact htriv
  · refine le_min htriv ?_
    have hne : ee ξ ≠ 1 := by
      intro h
      have := norm_ee_sub_one ξ
      rw [h, sub_self, norm_zero] at this
      exact hs (abs_eq_zero.1 (by linarith))
    have := norm_geom_le (norm_ee ξ) hne K
    rw [norm_ee_sub_one] at this
    calc ‖∑ w ∈ range K, ee ξ ^ w‖ ≤ 2 / (2 * |Real.sin (π * ξ)|) := this
      _ = |Real.sin (π * ξ)|⁻¹ := by field_simp

/-- (G) for a set of consecutive integers inside `[0, L)`: `|Σ_{ℓ ∈ S} e(ℓξ)| ≤ min(L, |sin πξ|⁻¹)`. -/
theorem geom_sum_conn (L : ℕ) (S : Finset ℕ) (hS : S ⊆ range L)
    (hconn : ∀ a ∈ S, ∀ b ∈ S, ∀ c, a ≤ c → c ≤ b → c ∈ S) (ξ : ℝ) :
    ‖∑ ℓ ∈ S, ee ((ℓ : ℝ) * ξ)‖ ≤ minSin L ξ := by
  rcases S.eq_empty_or_nonempty with h | hne
  · rw [h, sum_empty, norm_zero]; exact minSin_nonneg (Nat.cast_nonneg _) ξ
  set a := S.min' hne
  set b := S.max' hne
  have hbL : b < L := mem_range.1 (hS (S.max'_mem hne))
  have hab : a ≤ b := S.min'_le b (S.max'_mem hne)
  have hSe : S = Ico a (a + (b + 1 - a)) := by
    ext c; constructor
    · intro hc
      have h1 := S.min'_le c hc
      have h2 := S.le_max' c hc
      rw [mem_Ico]; omega
    · intro hc
      rw [mem_Ico] at hc
      exact hconn a (S.min'_mem hne) b (S.max'_mem hne) c hc.1 (by omega)
  rw [hSe, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have e : ∑ i ∈ range (b + 1 - a), ee (((a + i : ℕ) : ℝ) * ξ) =
      ee (a * ξ) * ∑ i ∈ range (b + 1 - a), ee ξ ^ i := by
    rw [mul_sum]; refine sum_congr rfl (fun i _ => ?_)
    rw [← ee_natMul', ← ee_add]; congr 1; push_cast; ring
  rw [e, norm_mul, norm_ee, one_mul]
  calc _ ≤ minSin ((b + 1 - a : ℕ) : ℝ) ξ := geom_range_le _ ξ
    _ ≤ minSin L ξ := minSin_mono (by exact_mod_cast (by omega : b + 1 - a ≤ L)) ξ

/-- Finite Fourier inversion on `[0, L)`: for `J ⊆ [0, L)`,
`Σ_{ℓ∈J} a(ℓ) = Σ_{h<L} (L⁻¹ Σ_{ℓ'<L} a(ℓ') e(-hℓ'/L)) Σ_{ℓ∈J} e(hℓ/L)`. -/
theorem fourier_inv (L : ℕ) (hL : 0 < L) (a : ℕ → ℂ) (J : Finset ℕ) (hJ : J ⊆ range L) :
    ∑ ℓ ∈ J, a ℓ = ∑ h ∈ range L, ((L : ℂ)⁻¹ * ∑ ℓ' ∈ range L, a ℓ' * ee (-((h : ℝ) * ℓ' / L))) *
      ∑ ℓ ∈ J, ee ((h : ℝ) * ℓ / L) := by
  have key : ∀ ℓ' ∈ range L, ∀ ℓ ∈ J, ∑ h ∈ range L, ee (-((h : ℝ) * ℓ' / L)) * ee ((h : ℝ) * ℓ / L)
      = if ℓ' = ℓ then (L : ℂ) else 0 := by
    intro ℓ' hℓ' ℓ hℓ
    rw [← orth_range hL (mem_range.1 hℓ') (mem_range.1 (hJ hℓ))]
    refine sum_congr rfl (fun h _ => ?_); rw [← ee_add]; congr 1; push_cast; ring
  have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  symm
  calc ∑ h ∈ range L, ((L : ℂ)⁻¹ * ∑ ℓ' ∈ range L, a ℓ' * ee (-((h : ℝ) * ℓ' / L))) *
        ∑ ℓ ∈ J, ee ((h : ℝ) * ℓ / L)
      = ∑ h ∈ range L, ∑ ℓ' ∈ range L, ∑ ℓ ∈ J,
          (L : ℂ)⁻¹ * a ℓ' * (ee (-((h : ℝ) * ℓ' / L)) * ee ((h : ℝ) * ℓ / L)) := by
        refine sum_congr rfl (fun h _ => ?_)
        rw [show ((L : ℂ)⁻¹ * ∑ ℓ' ∈ range L, a ℓ' * ee (-((h : ℝ) * ℓ' / L))) = ∑ ℓ' ∈ range L,
          (L : ℂ)⁻¹ * (a ℓ' * ee (-((h : ℝ) * ℓ' / L))) from mul_sum _ _ _, sum_mul_sum]
        exact sum_congr rfl (fun ℓ' _ => sum_congr rfl (fun ℓ _ => by ring))
    _ = ∑ ℓ' ∈ range L, ∑ h ∈ range L, ∑ ℓ ∈ J,
          (L : ℂ)⁻¹ * a ℓ' * (ee (-((h : ℝ) * ℓ' / L)) * ee ((h : ℝ) * ℓ / L)) := sum_comm
    _ = ∑ ℓ' ∈ range L, ∑ ℓ ∈ J, ∑ h ∈ range L,
          (L : ℂ)⁻¹ * a ℓ' * (ee (-((h : ℝ) * ℓ' / L)) * ee ((h : ℝ) * ℓ / L)) :=
        sum_congr rfl (fun ℓ' _ => sum_comm)
    _ = ∑ ℓ' ∈ range L, (L : ℂ)⁻¹ * a ℓ' * ∑ ℓ ∈ J,
          ∑ h ∈ range L, ee (-((h : ℝ) * ℓ' / L)) * ee ((h : ℝ) * ℓ / L) := by
        refine sum_congr rfl (fun ℓ' _ => ?_); rw [mul_sum]
        refine sum_congr rfl (fun ℓ _ => ?_); rw [mul_sum]
    _ = ∑ ℓ' ∈ range L, (L : ℂ)⁻¹ * a ℓ' * (if ℓ' ∈ J then (L : ℂ) else 0) := by
        refine sum_congr rfl (fun ℓ' hℓ' => ?_)
        rw [sum_congr rfl (fun ℓ hℓ => key ℓ' hℓ' ℓ hℓ), sum_ite_eq]
    _ = ∑ ℓ' ∈ range L, if ℓ' ∈ J then a ℓ' else 0 := by
        refine sum_congr rfl (fun ℓ' _ => ?_)
        split_ifs
        · field_simp
        · simp
    _ = ∑ ℓ ∈ J, a ℓ := by
        rw [← sum_filter]; congr 1; ext x; simp only [mem_filter, mem_range]
        exact ⟨fun h => h.2, fun h => ⟨mem_range.1 (hJ h), h⟩⟩

/-- `1/sin(πh/Λ) ≤ Λ/(2h) + Λ/(2(Λ-h))` for `1 ≤ h < Λ` (Jordan). -/
theorem inv_sin_le {Λ h : ℕ} (h1 : 1 ≤ h) (h2 : h < Λ) :
    0 < Real.sin (π * ((h : ℝ) / Λ)) ∧
      (Real.sin (π * ((h : ℝ) / Λ)))⁻¹ ≤ Λ / (2 * h) + Λ / (2 * ((Λ : ℝ) - h)) := by
  have hΛ : (0 : ℝ) < Λ := by exact_mod_cast (by omega : 0 < Λ)
  have hh : (1 : ℝ) ≤ h := by exact_mod_cast h1
  have hhΛ : (h : ℝ) < Λ := by exact_mod_cast h2
  have hq : (h : ℝ) / Λ < 1 := (div_lt_one hΛ).2 hhΛ
  have hq0 : 0 < (h : ℝ) / Λ := by positivity
  have hpos : 0 < Real.sin (π * ((h : ℝ) / Λ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · nlinarith [Real.pi_pos]
  refine ⟨hpos, ?_⟩
  have hA : 0 < (Λ : ℝ) / (2 * h) := by positivity
  have hB : 0 < (Λ : ℝ) / (2 * ((Λ : ℝ) - h)) := by apply div_pos hΛ; linarith
  rcases le_or_gt (h : ℝ) (Λ / 2) with hle | hlt
  · have hj := E5_jordan (y := π * ((h : ℝ) / Λ)) (by positivity) (by
      have : (h : ℝ) / Λ ≤ 1 / 2 := by rw [div_le_iff₀ hΛ]; linarith
      nlinarith [Real.pi_pos])
    have e : 2 * (π * ((h : ℝ) / Λ)) / π = 2 * h / Λ := by field_simp
    rw [e] at hj
    have : (Real.sin (π * ((h : ℝ) / Λ)))⁻¹ ≤ (2 * (h : ℝ) / Λ)⁻¹ := inv_anti₀ (by positivity) hj
    rw [inv_div] at this
    linarith
  · have hs : Real.sin (π * ((h : ℝ) / Λ)) = Real.sin (π * (((Λ : ℝ) - h) / Λ)) := by
      rw [← Real.sin_pi_sub]; congr 1; field_simp
    have hj := E5_jordan (y := π * (((Λ : ℝ) - h) / Λ)) (by
      apply mul_nonneg Real.pi_pos.le; apply div_nonneg <;> linarith) (by
      have : ((Λ : ℝ) - h) / Λ ≤ 1 / 2 := by rw [div_le_iff₀ hΛ]; linarith
      nlinarith [Real.pi_pos])
    have e : 2 * (π * (((Λ : ℝ) - h) / Λ)) / π = 2 * ((Λ : ℝ) - h) / Λ := by field_simp
    rw [e, ← hs] at hj
    have : (Real.sin (π * ((h : ℝ) / Λ)))⁻¹ ≤ (2 * ((Λ : ℝ) - h) / Λ)⁻¹ :=
      inv_anti₀ (by apply div_pos _ hΛ; linarith) hj
    rw [inv_div] at this
    linarith

theorem sum_range_inv_succ_le (n : ℕ) : ∑ i ∈ range n, 1 / ((i : ℝ) + 1) ≤ 1 + Real.log (n + 1) := by
  have h := E2_harmonic (X := (n : ℝ) + 1) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hf : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by exact_mod_cast Nat.floor_natCast (n + 1)
  rw [hf] at h
  have e : Icc 1 (n + 1) = Ico 1 (1 + (n + 1)) := by ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [e, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h
  calc ∑ i ∈ range n, 1 / ((i : ℝ) + 1) = ∑ i ∈ range n, 1 / ((1 + i : ℕ) : ℝ) := by
        refine sum_congr rfl (fun i _ => ?_); push_cast; ring_nf
    _ ≤ ∑ i ∈ range (n + 1), 1 / ((1 + i : ℕ) : ℝ) := by
        rw [sum_range_succ]; have : (0 : ℝ) ≤ 1 / ((1 + n : ℕ) : ℝ) := by positivity
        linarith
    _ ≤ _ := h

/-- **(E3)** (note Lemma P3.0, crude form): for `Λ ≥ 2`,
`Σ_{0≤h<Λ} min(Λ, |sin(πh/Λ)|⁻¹) ≤ Λ (2 + log Λ)`. -/
theorem E3_general {Λ : ℕ} (hΛ : 2 ≤ Λ) :
    ∑ h ∈ range Λ, minSin Λ ((h : ℝ) / Λ) ≤ Λ * (2 + Real.log Λ) := by
  obtain ⟨n, rfl⟩ : ∃ n, Λ = n + 1 := ⟨Λ - 1, by omega⟩
  have hΛR : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [sum_range_succ']
  have h0 : minSin ((n + 1 : ℕ) : ℝ) (((0 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) :=
    minSin_le _ _
  have hterm : ∀ i ∈ range n, minSin ((n + 1 : ℕ) : ℝ) (((i + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
      ((n + 1 : ℕ) : ℝ) / 2 * (1 / ((i : ℝ) + 1) + 1 / (((n - 1 - i : ℕ) : ℝ) + 1)) := by
    intro i hi
    have hi' := mem_range.1 hi
    obtain ⟨hp, hb⟩ := inv_sin_le (Λ := n + 1) (h := i + 1) (by omega) (by omega)
    have hm : minSin ((n + 1 : ℕ) : ℝ) (((i + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
        (Real.sin (π * (((i + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))))⁻¹ := by
      unfold minSin; simp only [hp.ne', ↓reduceIte, abs_of_pos hp]; exact min_le_right _ _
    have e1 : (((n - 1 - i : ℕ) : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [e1]
    have e2 : ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e2]
    have ring3 : ∀ a b c : ℝ, a / (2 * b) + a / (2 * c) = a / 2 * (1 / b + 1 / c) := by
      intros; ring
    calc _ ≤ _ := hm
      _ ≤ _ := hb
      _ = _ := ring3 _ _ _
  have hsum := sum_le_sum hterm
  rw [← mul_sum, sum_add_distrib] at hsum
  have hrefl : ∑ i ∈ range n, 1 / (((n - 1 - i : ℕ) : ℝ) + 1) = ∑ i ∈ range n, 1 / ((i : ℝ) + 1) :=
    sum_range_reflect (fun i => 1 / ((i : ℝ) + 1)) n
  rw [hrefl] at hsum
  have hH := sum_range_inv_succ_le n
  have hlog : Real.log ((n : ℝ) + 1) = Real.log ((n + 1 : ℕ) : ℝ) := by push_cast; ring_nf
  rw [hlog] at hH
  have : ((n + 1 : ℕ) : ℝ) / 2 * (∑ i ∈ range n, 1 / ((i : ℝ) + 1) + ∑ i ∈ range n, 1 / ((i : ℝ) + 1))
      ≤ ((n + 1 : ℕ) : ℝ) * (1 + Real.log ((n + 1 : ℕ) : ℝ)) := by nlinarith
  nlinarith

/-- **(E3)** for `Λ = 2^s`, `s ≥ 2`: `Σ_{h<2^s} min(2^s, |sin(πh/2^s)|⁻¹) ≤ 2 s 2^s`. -/
theorem E3_two_pow {s : ℕ} (hs : 2 ≤ s) :
    ∑ h ∈ range (2 ^ s), minSin ((2 : ℝ) ^ s) ((h : ℝ) / 2 ^ s) ≤ 2 * s * 2 ^ s := by
  have h2 : 2 ≤ 2 ^ s := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h := E3_general h2
  have hc : ((2 ^ s : ℕ) : ℝ) = (2 : ℝ) ^ s := by push_cast; ring
  rw [hc, Real.log_pow] at h
  have hl := Real.log_two_lt_d9
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hp : (0 : ℝ) < 2 ^ s := by positivity
  have hk : 2 + s * Real.log 2 ≤ 2 * s := by nlinarith
  calc _ ≤ (2 : ℝ) ^ s * (2 + s * Real.log 2) := h
    _ ≤ (2 : ℝ) ^ s * (2 * s) := mul_le_mul_of_nonneg_left hk hp.le
    _ = 2 * s * 2 ^ s := by ring

/-! ## The setting -/

/-- `T_m(ϑ) = Σ_{n ∈ ℕ, mn ∈ I} f(mn) e(ϑmn)` ((P3.1)). The `n`-range is written as
`n ≤ ⌊MN⌋`, which contains every `n` with `mn ∈ I` when `I ⊆ [0, MN]` and `m ≥ 1`
(`Tm_eq_filter_all` below), so nothing is lost. -/
noncomputable def Tm (f : ℕ → ℂ) (MN : ℝ) (I : Set ℝ) (m : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ (range (⌊MN⌋₊ + 1)).filter (fun n => ((m * n : ℕ) : ℝ) ∈ I),
    f (m * n) * ee (θ * (m * n : ℕ))

/-- `S_I(ϑ) = Σ_{M/2 < m ≤ M} |T_m(ϑ)|` ((P3.1)), with intervals `I_m`. -/
noncomputable def SI (f : ℕ → ℂ) (M N : ℝ) (I : ℕ → Set ℝ) (θ : ℝ) : ℝ :=
  ∑ m ∈ dyad M, ‖Tm f (M * N) (I m) m θ‖

/-- `S'_I(ϑ') = Σ_{M/2<m≤M} (1/m) Σ_{0≤k<m} |f̂_{μ+ν}(ϑ' - kL/m)|` ((31′)), with `s = μ + ν`. -/
noncomputable def SpI (f : ℕ → ℂ) (s : ℕ) (M : ℝ) (θ' : ℝ) : ℝ :=
  ∑ m ∈ dyad M, (1 / (m : ℝ)) * ∑ k ∈ range m, ‖ghat s f (θ' - (k : ℝ) / m * 2 ^ s)‖

theorem SpI_nonneg (f : ℕ → ℂ) (s : ℕ) (M θ' : ℝ) : 0 ≤ SpI f s M θ' :=
  sum_nonneg (fun _ _ => mul_nonneg (by positivity) (sum_nonneg (fun _ _ => norm_nonneg _)))

/-- No `n` is lost in `Tm`: if `m ≥ 1`, `I ⊆ [0, MN]` and `mn ∈ I`, then `n ≤ ⌊MN⌋`. -/
theorem Tm_eq_filter_all {MN : ℝ} {I : Set ℝ} (hI : I ⊆ Set.Icc 0 MN) {m n : ℕ} (hm : 1 ≤ m)
    (h : ((m * n : ℕ) : ℝ) ∈ I) : n ≤ ⌊MN⌋₊ := by
  have h1 := (hI h).2
  apply Nat.le_floor
  have : (n : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
    push_cast; have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  linarith

theorem one_le_of_mem_dyad {M : ℝ} (hM : 0 ≤ M) {m : ℕ} (hm : m ∈ dyad M) : 1 ≤ m := by
  have := ((mem_dyad hM m).1 hm).1
  have : (0 : ℝ) < m := by linarith
  exact_mod_cast this

/-- **Step S0** (note Remark P3(4)): `1 ≤ μ ≤ ν`, `μ + ν ≥ 2`, `MN < L`, `M² < 2^ν`. -/
theorem S0 {M N : ℝ} (hM : 1 ≤ M) (hMN : M ≤ N) (hM2 : M ^ 2 ≤ N) :
    1 ≤ Mexp M ∧ Mexp M ≤ Mexp N ∧ 2 ≤ Mexp M + Mexp N ∧
      M * N < 2 ^ (Mexp M + Mexp N) ∧ M ^ 2 < 2 ^ Mexp N := by
  obtain ⟨a1, a2⟩ := Mexp_spec hM
  obtain ⟨b1, b2⟩ := Mexp_spec (hM.trans hMN)
  have hμ := one_le_Mexp M
  have hν := one_le_Mexp N
  have hle : Mexp M ≤ Mexp N := by
    by_contra h
    have : (2 : ℝ) ^ Mexp N ≤ 2 ^ (Mexp M - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  refine ⟨hμ, hle, by omega, ?_, by linarith⟩
  rw [pow_add]
  exact mul_lt_mul'' a2 b2 (by linarith) (by linarith)

/-- **Step S1** (change C1, first half): the trivial bound `S_I(ϑ) ≤ (9/2) M N`. -/
theorem S1_trivial {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (I : ℕ → Set ℝ) (hI : ∀ m ∈ dyad M, I m ⊆ Set.Icc 0 (M * N)) (θ : ℝ) :
    SI f M N I θ ≤ 9 / 2 * (M * N) := by
  have hT : ∀ m ∈ dyad M, ‖Tm f (M * N) (I m) m θ‖ ≤ 3 * N := by
    intro m hm
    have hmM := (mem_dyad (by linarith) m).1 hm
    unfold Tm
    calc _ ≤ ∑ n ∈ (range (⌊M * N⌋₊ + 1)).filter (fun n => ((m * n : ℕ) : ℝ) ∈ I m),
            ‖f (m * n) * ee (θ * (m * n : ℕ))‖ := norm_sum_le _ _
      _ = (((range (⌊M * N⌋₊ + 1)).filter (fun n => ((m * n : ℕ) : ℝ) ∈ I m)).card : ℝ) := by
          simp [hf, norm_ee]
      _ ≤ ((range (⌊2 * N⌋₊ + 1)).card : ℝ) := by
          refine Nat.cast_le.2 (card_le_card (fun n hn => ?_))
          rw [mem_filter] at hn
          have h1 := (hI m hm hn.2).2
          rw [mem_range, Nat.lt_succ_iff]
          apply Nat.le_floor
          push_cast at h1
          have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have h2 : (n : ℝ) * M ≤ 2 * N * M := by nlinarith
          exact le_of_mul_le_mul_right h2 (by linarith)
      _ ≤ 3 * N := by
          rw [card_range]; push_cast
          have := Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * N); linarith
  have hc := (Cnt1_card_dyad hM).1
  unfold SI
  calc _ ≤ (dyad M).card • (3 * N) := sum_le_card_nsmul _ _ _ hT
    _ = ((dyad M).card : ℝ) * (3 * N) := nsmul_eq_mul _ _
    _ ≤ (M / 2 + 1) * (3 * N) := mul_le_mul_of_nonneg_right hc.le (by linarith)
    _ ≤ 9 / 2 * (M * N) := by nlinarith

/-- **Step S2** (change C2): the Fourier expansion of `T_m`,
`S_I(ϑ) ≤ Σ_{0≤h<L} Φ(h) S'_I(h - ϑL)` with `Φ(h) = min(L, |sin(πh/L)|⁻¹)`.
Each `I_m` is any order-connected subset of `[0, MN]` (an interval of any type). -/
theorem S2_expand (f : ℕ → ℂ) {M N : ℝ} (hM : 1 ≤ M) {s : ℕ} (hMN : M * N < 2 ^ s)
    (I : ℕ → Set ℝ) (hIc : ∀ m ∈ dyad M, (I m).OrdConnected)
    (hI : ∀ m ∈ dyad M, I m ⊆ Set.Icc 0 (M * N)) (θ : ℝ) :
    SI f M N I θ ≤ ∑ h ∈ range (2 ^ s),
      minSin ((2 : ℝ) ^ s) ((h : ℝ) / 2 ^ s) * SpI f s M ((h : ℝ) - θ * 2 ^ s) := by
  have hL : 0 < 2 ^ s := by positivity
  have hLR : ((2 ^ s : ℕ) : ℝ) = (2 : ℝ) ^ s := by push_cast; ring
  have hLC : ((2 ^ s : ℕ) : ℂ) = (2 : ℂ) ^ s := by push_cast; ring
  have key : ∀ m ∈ dyad M, ‖Tm f (M * N) (I m) m θ‖ ≤ ∑ h ∈ range (2 ^ s),
      minSin ((2 : ℝ) ^ s) ((h : ℝ) / 2 ^ s) * ((1 / (m : ℝ)) *
        ∑ k ∈ range m, ‖ghat s f ((h : ℝ) - θ * 2 ^ s - (k : ℝ) / m * 2 ^ s)‖) := by
    intro m hm
    have hm1 : 1 ≤ m := one_le_of_mem_dyad (by linarith) hm
    have hm0 : 0 < m := hm1
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    set J := (range (2 ^ s)).filter (fun ℓ : ℕ => (ℓ : ℝ) ∈ I m) with hJ
    have hJsub : J ⊆ range (2 ^ s) := filter_subset _ _
    have hconn : ∀ a ∈ J, ∀ b ∈ J, ∀ c, a ≤ c → c ≤ b → c ∈ J := by
      intro a ha b hb c hac hcb
      rw [hJ, mem_filter] at ha hb ⊢
      refine ⟨mem_range.2 (lt_of_le_of_lt hcb (mem_range.1 hb.1)), ?_⟩
      exact (hIc m hm).out ha.2 hb.2 ⟨by exact_mod_cast hac, by exact_mod_cast hcb⟩
    -- (a) `T_m` as a sum over `ℓ ∈ J` with the divisibility detector
    have hdet : ∀ ℓ : ℕ, (m : ℂ)⁻¹ * ∑ k ∈ range m, ee ((k : ℝ) * (ℓ : ℝ) / m) =
        if m ∣ ℓ then 1 else 0 := by
      intro ℓ
      have := sum_ee_div hm0 (ℓ : ℤ)
      simp only [Int.cast_natCast] at this
      rw [this]
      by_cases hd : m ∣ ℓ
      · simp only [show ((m : ℤ) ∣ (ℓ : ℤ)) from by exact_mod_cast hd, hd, ↓reduceIte]; field_simp
      · simp only [show ¬((m : ℤ) ∣ (ℓ : ℤ)) from by exact_mod_cast hd, hd, ↓reduceIte, mul_zero]
    have ha : Tm f (M * N) (I m) m θ = ∑ ℓ ∈ J, f ℓ * ee (θ * ℓ) *
        ((m : ℂ)⁻¹ * ∑ k ∈ range m, ee ((k : ℝ) * (ℓ : ℝ) / m)) := by
      simp only [hdet, mul_ite, mul_one, mul_zero]
      rw [← sum_filter]
      unfold Tm
      refine sum_nbij (fun n => m * n) ?_ ?_ ?_ ?_
      · intro n hn
        rw [mem_filter] at hn
        rw [mem_filter, hJ, mem_filter]
        refine ⟨⟨mem_range.2 ?_, hn.2⟩, dvd_mul_right m n⟩
        have h1 := (hI m hm hn.2).2
        have : ((m * n : ℕ) : ℝ) < 2 ^ s := lt_of_le_of_lt h1 hMN
        exact_mod_cast (show ((m * n : ℕ) : ℝ) < ((2 ^ s : ℕ) : ℝ) by rw [hLR]; exact this)
      · intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_left hm0 hab
      · intro ℓ hℓ
        rw [mem_coe, mem_filter, hJ, mem_filter] at hℓ
        obtain ⟨⟨_, hℓI⟩, n, rfl⟩ := hℓ
        refine ⟨n, ?_, rfl⟩
        rw [mem_coe, mem_filter, mem_range, Nat.lt_succ_iff]
        exact ⟨Tm_eq_filter_all (hI m hm) hm1 hℓI, hℓI⟩
      · intro n _; rfl
    -- (b) Fourier inversion for each `k`
    have hb : ∀ k ∈ range m, ∑ ℓ ∈ J, f ℓ * ee (θ * ℓ) * ee ((k : ℝ) * ℓ / m) =
        ∑ h ∈ range (2 ^ s), ghat s f ((h : ℝ) - θ * 2 ^ s - (k : ℝ) / m * 2 ^ s) *
          ∑ ℓ ∈ J, ee ((h : ℝ) * ℓ / ((2 ^ s : ℕ) : ℝ)) := by
      intro k _
      rw [fourier_inv (2 ^ s) hL _ J hJsub]
      refine sum_congr rfl (fun h _ => ?_)
      have e : ((2 ^ s : ℕ) : ℂ)⁻¹ * ∑ ℓ' ∈ range (2 ^ s), f ℓ' * ee (θ * ℓ') * ee ((k : ℝ) * ℓ' / m) *
          ee (-((h : ℝ) * ℓ' / ((2 ^ s : ℕ) : ℝ))) =
          ghat s f ((h : ℝ) - θ * 2 ^ s - (k : ℝ) / m * 2 ^ s) := by
        unfold ghat
        rw [hLC]
        refine congrArg (HMul.hMul _) (sum_congr rfl (fun ℓ' _ => ?_))
        rw [mul_assoc, mul_assoc, ← ee_add, ← ee_add]
        refine congrArg (fun z => f ℓ' * ee z) ?_
        rw [hLR]
        have h2 : (2 : ℝ) ^ s ≠ 0 := by positivity
        have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
        field_simp
        ring
      rw [e]
    have hg : ∀ h ∈ range (2 ^ s), ‖∑ ℓ ∈ J, ee ((h : ℝ) * ℓ / ((2 ^ s : ℕ) : ℝ))‖ ≤
        minSin ((2 : ℝ) ^ s) ((h : ℝ) / 2 ^ s) := by
      intro h _
      have := geom_sum_conn (2 ^ s) J hJsub hconn ((h : ℝ) / 2 ^ s)
      rw [hLR] at this ⊢
      calc _ = ‖∑ ℓ ∈ J, ee ((ℓ : ℝ) * ((h : ℝ) / 2 ^ s))‖ := by
            congr 1; refine sum_congr rfl (fun ℓ _ => ?_); congr 1; ring
        _ ≤ _ := this
    rw [ha]
    have hre : ∑ ℓ ∈ J, f ℓ * ee (θ * ℓ) * ((m : ℂ)⁻¹ * ∑ k ∈ range m, ee ((k : ℝ) * (ℓ : ℝ) / m))
        = (m : ℂ)⁻¹ * ∑ k ∈ range m, ∑ ℓ ∈ J, f ℓ * ee (θ * ℓ) * ee ((k : ℝ) * ℓ / m) := by
      calc _ = ∑ ℓ ∈ J, ∑ k ∈ range m, (m : ℂ)⁻¹ * (f ℓ * ee (θ * ℓ) * ee ((k : ℝ) * ℓ / m)) :=
            sum_congr rfl (fun ℓ _ => by
              rw [mul_sum, mul_sum]; exact sum_congr rfl (fun k _ => by ring))
        _ = ∑ k ∈ range m, ∑ ℓ ∈ J, (m : ℂ)⁻¹ * (f ℓ * ee (θ * ℓ) * ee ((k : ℝ) * ℓ / m)) := sum_comm
        _ = _ := by rw [mul_sum]; exact sum_congr rfl (fun k _ => by rw [mul_sum])
    rw [hre, sum_congr rfl hb, norm_mul, norm_inv, Complex.norm_natCast]
    calc (m : ℝ)⁻¹ * ‖∑ k ∈ range m, ∑ h ∈ range (2 ^ s),
          ghat s f ((h : ℝ) - θ * 2 ^ s - (k : ℝ) / m * 2 ^ s) *
            ∑ ℓ ∈ J, ee ((h : ℝ) * ℓ / ((2 ^ s : ℕ) : ℝ))‖
        ≤ (m : ℝ)⁻¹ * ∑ k ∈ range m, ∑ h ∈ range (2 ^ s),
          ‖ghat s f ((h : ℝ) - θ * 2 ^ s - (k : ℝ) / m * 2 ^ s)‖ *
            minSin ((2 : ℝ) ^ s) ((h : ℝ) / 2 ^ s) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (norm_sum_le _ _).trans (sum_le_sum (fun k _ => ?_))
          refine (norm_sum_le _ _).trans (sum_le_sum (fun h hh => ?_))
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hg h hh) (norm_nonneg _)
      _ = _ := by
          rw [sum_comm, mul_sum]
          refine sum_congr rfl (fun h _ => ?_)
          rw [← sum_mul]; ring
  unfold SI
  calc _ ≤ ∑ m ∈ dyad M, ∑ h ∈ range (2 ^ s), minSin ((2 : ℝ) ^ s) ((h : ℝ) / 2 ^ s) *
        ((1 / (m : ℝ)) * ∑ k ∈ range m,
          ‖ghat s f ((h : ℝ) - θ * 2 ^ s - (k : ℝ) / m * 2 ^ s)‖) := sum_le_sum key
    _ = _ := by
        rw [sum_comm]; refine sum_congr rfl (fun h _ => ?_)
        unfold SpI; rw [mul_sum]

/-! ## Step S5: the decomposition (36) -/

/-- `c_{κ,ρ}(u, h) = 2^{-ρ} Σ_{w<2^ρ} f(u + w2^κ) conj f(w2^κ) e(-hw/2^ρ)` ((37)). -/
noncomputable def cc (f : ℕ → ℂ) (κ ρ u h : ℕ) : ℂ :=
  ghat ρ (fun w => f (u + w * 2 ^ κ) * conj (f (w * 2 ^ κ))) h

/-- `c'_{κ,ρ}(ℓ) = f(v2^κ) (D(u,v) - D^♭(u,v))` with `v = ⌊ℓ/2^κ⌋`, `u = ℓ mod 2^κ`
(Step S5(e)); `D^♭` is written with `f_{κ+ρ}(n) = f(n mod 2^{κ+ρ})` as in `CarryConst`. -/
noncomputable def cp (f : ℕ → ℂ) (κ ρ ℓ : ℕ) : ℂ :=
  f (ℓ / 2 ^ κ * 2 ^ κ) * (f (ℓ / 2 ^ κ * 2 ^ κ + ℓ % 2 ^ κ) * conj (f (ℓ / 2 ^ κ * 2 ^ κ)) -
    f ((ℓ / 2 ^ κ * 2 ^ κ + ℓ % 2 ^ κ) % 2 ^ (κ + ρ)) * conj (f ((ℓ / 2 ^ κ * 2 ^ κ) % 2 ^ (κ + ρ))))

/-- The `u`-factor of `G_{κ,1}` in Step S5(b): `2^{-κ} Σ_{u<2^κ} c(u,h) e(-ut/L)`. -/
noncomputable def Au (f : ℕ → ℂ) (κ ρ s h : ℕ) (t : ℝ) : ℂ :=
  ((2 : ℂ) ^ κ)⁻¹ * ∑ u ∈ range (2 ^ κ), cc f κ ρ u h * ee (-((u : ℝ) * t / 2 ^ s))

/-- The `v`-factor of `G_{κ,1}`: `2^{-λ} Σ_{v<2^λ} f(v2^κ) e(-v(t/2^λ - h/2^ρ))`. -/
noncomputable def Bv (f : ℕ → ℂ) (κ lam ρ h : ℕ) (t : ℝ) : ℂ :=
  ((2 : ℂ) ^ lam)⁻¹ * ∑ v ∈ range (2 ^ lam), f (v * 2 ^ κ) * ee (-((v : ℝ) * (t / 2 ^ lam - h / 2 ^ ρ)))

/-- `G_{κ,2}(t) = L⁻¹ Σ_{w<L} c'(w) e(-wt/L)` (Step S5(e)). -/
noncomputable def G2 (f : ℕ → ℂ) (κ ρ s : ℕ) (t : ℝ) : ℂ :=
  ((2 : ℂ) ^ s)⁻¹ * ∑ ℓ ∈ range (2 ^ s), cp f κ ρ ℓ * ee (-((ℓ : ℝ) * t / 2 ^ s))

theorem divmod_aux {K : ℕ} (hK : 0 < K) {u : ℕ} (hu : u < K) (v : ℕ) :
    (v * K + u) / K = v ∧ (v * K + u) % K = u :=
  (Nat.div_mod_unique hK).2 ⟨by ring, hu⟩

theorem mod_pow_aux (κ ρ v u : ℕ) (hu : u < 2 ^ κ) :
    (v * 2 ^ κ + u) % 2 ^ (κ + ρ) = (v % 2 ^ ρ) * 2 ^ κ + u := by
  have hp : 0 < 2 ^ (κ + ρ) := by positivity
  refine ((Nat.div_mod_unique hp (d := v / 2 ^ ρ)).2 ⟨?_, ?_⟩).2
  · conv_rhs => rw [← Nat.mod_add_div v (2 ^ ρ)]
    rw [pow_add]; ring
  · have hr : v % 2 ^ ρ + 1 ≤ 2 ^ ρ := Nat.mod_lt _ (by positivity)
    calc (v % 2 ^ ρ) * 2 ^ κ + u < (v % 2 ^ ρ) * 2 ^ κ + 2 ^ κ := by omega
      _ = (v % 2 ^ ρ + 1) * 2 ^ κ := by ring
      _ ≤ 2 ^ ρ * 2 ^ κ := Nat.mul_le_mul_right _ hr
      _ = 2 ^ (κ + ρ) := by rw [pow_add]; ring

/-- Inverse transform in Step S5(b):
`f(u + w2^κ) conj f(w2^κ) = Σ_{h<2^ρ} c(u,h) e(hv/2^ρ)` with `w = v mod 2^ρ`. -/
theorem dflat_eq (f : ℕ → ℂ) (κ ρ u v : ℕ) :
    f (u + (v % 2 ^ ρ) * 2 ^ κ) * conj (f ((v % 2 ^ ρ) * 2 ^ κ)) =
      ∑ h ∈ range (2 ^ ρ), cc f κ ρ u h * ee ((h : ℝ) * v / 2 ^ ρ) := by
  set g : ℕ → ℂ := fun w => f (u + w * 2 ^ κ) * conj (f (w * 2 ^ κ)) with hg
  have hN : 0 < 2 ^ ρ := by positivity
  have hNR : ((2 ^ ρ : ℕ) : ℝ) = (2 : ℝ) ^ ρ := by push_cast; ring
  have hNC : ((2 ^ ρ : ℕ) : ℂ) = (2 : ℂ) ^ ρ := by push_cast; ring
  have hvm : v % 2 ^ ρ < 2 ^ ρ := Nat.mod_lt _ hN
  have hdiv : ∀ w ∈ range (2 ^ ρ), (((2 ^ ρ : ℕ) : ℤ) ∣ ((v : ℤ) - w)) ↔ v % 2 ^ ρ = w := by
    intro w hw
    rw [← Nat.modEq_iff_dvd]
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt (mem_range.1 hw)]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  unfold cc ghat
  calc g (v % 2 ^ ρ) = ∑ w ∈ range (2 ^ ρ), if v % 2 ^ ρ = w then g w else 0 := by
        rw [sum_ite_eq, ite_eq_left_of_eq_true _ _ (eq_true (mem_range.2 hvm))]
    _ = ∑ w ∈ range (2 ^ ρ), ((2 : ℂ) ^ ρ)⁻¹ * g w *
          ∑ h ∈ range (2 ^ ρ), ee ((h : ℝ) * (((v : ℤ) - w : ℤ) : ℝ) / ((2 ^ ρ : ℕ) : ℝ)) := by
        refine sum_congr rfl (fun w hw => ?_)
        rw [sum_ee_div hN]
        by_cases h : v % 2 ^ ρ = w
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true ((hdiv w hw).2 h)), hNC]
          field_simp
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
            ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h ((hdiv w hw).1 h'))), mul_zero]
    _ = ∑ h ∈ range (2 ^ ρ), ∑ w ∈ range (2 ^ ρ), ((2 : ℂ) ^ ρ)⁻¹ *
          (g w * ee (-((w : ℝ) * (h : ℕ) / 2 ^ ρ))) * ee ((h : ℝ) * v / 2 ^ ρ) := by
        rw [sum_comm]; refine sum_congr rfl (fun w _ => ?_)
        rw [mul_sum]; refine sum_congr rfl (fun h _ => ?_)
        have : ee ((h : ℝ) * (((v : ℤ) - w : ℤ) : ℝ) / ((2 ^ ρ : ℕ) : ℝ)) =
            ee (-((w : ℝ) * (h : ℕ) / 2 ^ ρ)) * ee ((h : ℝ) * v / 2 ^ ρ) := by
          rw [← ee_add]; congr 1; rw [hNR]; push_cast; ring
        rw [this]; ring
    _ = _ := by
        refine sum_congr rfl (fun h _ => ?_)
        rw [mul_sum, sum_mul]

theorem sum_range_mul' (a b : ℕ) (F : ℕ → ℂ) :
    ∑ ℓ ∈ range (a * b), F ℓ = ∑ v ∈ range b, ∑ u ∈ range a, F (v * a + u) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a * (b + 1) = a * b + a by ring, sum_range_add, ih, sum_range_succ]
    congr 1; refine sum_congr rfl (fun u _ => ?_); congr 1; ring

/-- **Step S5 (a), (b), (e)**: the decomposition (36) with the factorised `G_{κ,1}`:
`f̂_{κ+λ}(t) = Σ_{h<2^ρ} A_h(t) B_h(t) + G_{κ,2}(t)` (any `κ, λ, ρ`; only (F0) is used). -/
theorem decomp {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (κ ρ lam : ℕ) (t : ℝ) :
    ghat (κ + lam) f t = ∑ h ∈ range (2 ^ ρ), Au f κ ρ (κ + lam) h t * Bv f κ lam ρ h t +
      G2 f κ ρ (κ + lam) t := by
  have hK : 0 < 2 ^ κ := by positivity
  have hsplit : ∀ ℓ, f ℓ = f (ℓ / 2 ^ κ * 2 ^ κ) * ∑ h ∈ range (2 ^ ρ),
      cc f κ ρ (ℓ % 2 ^ κ) h * ee ((h : ℝ) * (ℓ / 2 ^ κ : ℕ) / 2 ^ ρ) + cp f κ ρ ℓ := by
    intro ℓ
    have hu : ℓ % 2 ^ κ < 2 ^ κ := Nat.mod_lt _ hK
    rw [← dflat_eq, cp, mod_pow_aux κ ρ _ _ hu,
      show (ℓ / 2 ^ κ * 2 ^ κ) % 2 ^ (κ + ρ) = (ℓ / 2 ^ κ % 2 ^ ρ) * 2 ^ κ by
        simpa using mod_pow_aux κ ρ (ℓ / 2 ^ κ) 0 hK,
      Nat.div_add_mod']
    have h1 : f (ℓ / 2 ^ κ * 2 ^ κ) * conj (f (ℓ / 2 ^ κ * 2 ^ κ)) = 1 := by
      rw [Complex.mul_conj', hf]; simp
    rw [add_comm (ℓ % 2 ^ κ)]
    linear_combination (-(f ℓ)) * h1
  have hLC : ((2 : ℂ) ^ (κ + lam)) = (2 : ℂ) ^ κ * (2 : ℂ) ^ lam := pow_add _ _ _
  unfold ghat G2
  have e1 : ∑ ℓ ∈ range (2 ^ (κ + lam)), f ℓ * ee (-((ℓ : ℝ) * t / 2 ^ (κ + lam))) =
      ∑ ℓ ∈ range (2 ^ (κ + lam)), (f (ℓ / 2 ^ κ * 2 ^ κ) * ∑ h ∈ range (2 ^ ρ),
        cc f κ ρ (ℓ % 2 ^ κ) h * ee ((h : ℝ) * (ℓ / 2 ^ κ : ℕ) / 2 ^ ρ)) *
          ee (-((ℓ : ℝ) * t / 2 ^ (κ + lam))) +
      ∑ ℓ ∈ range (2 ^ (κ + lam)), cp f κ ρ ℓ * ee (-((ℓ : ℝ) * t / 2 ^ (κ + lam))) := by
    rw [← sum_add_distrib]; refine sum_congr rfl (fun ℓ _ => ?_)
    conv_lhs => rw [hsplit ℓ]
    ring
  rw [e1, mul_add]
  congr 1
  rw [show (2 : ℕ) ^ (κ + lam) = 2 ^ κ * 2 ^ lam from pow_add 2 κ lam, sum_range_mul']
  have hdm : ∀ v, ∀ u ∈ range (2 ^ κ), (v * 2 ^ κ + u) / 2 ^ κ = v ∧ (v * 2 ^ κ + u) % 2 ^ κ = u :=
    fun v u hu => divmod_aux hK (mem_range.1 hu) v
  have hR : ((2 : ℝ) ^ (κ + lam)) = (2 : ℝ) ^ κ * (2 : ℝ) ^ lam := pow_add _ _ _
  have h2k : (2 : ℝ) ^ κ ≠ 0 := by positivity
  have h2l : (2 : ℝ) ^ lam ≠ 0 := by positivity
  calc ((2 : ℂ) ^ (κ + lam))⁻¹ * ∑ v ∈ range (2 ^ lam), ∑ u ∈ range (2 ^ κ),
        (f ((v * 2 ^ κ + u) / 2 ^ κ * 2 ^ κ) * ∑ h ∈ range (2 ^ ρ),
          cc f κ ρ ((v * 2 ^ κ + u) % 2 ^ κ) h * ee ((h : ℝ) * ((v * 2 ^ κ + u) / 2 ^ κ : ℕ) / 2 ^ ρ)) *
            ee (-(((v * 2 ^ κ + u : ℕ) : ℝ) * t / 2 ^ (κ + lam)))
      = ∑ v ∈ range (2 ^ lam), ∑ u ∈ range (2 ^ κ), ∑ h ∈ range (2 ^ ρ),
          ((2 : ℂ) ^ κ)⁻¹ * ((2 : ℂ) ^ lam)⁻¹ * (cc f κ ρ u h * f (v * 2 ^ κ) *
            (ee (-((u : ℝ) * t / 2 ^ (κ + lam))) * ee (-((v : ℝ) * (t / 2 ^ lam - h / 2 ^ ρ))))) := by
        rw [mul_sum]; refine sum_congr rfl (fun v _ => ?_)
        rw [mul_sum]; refine sum_congr rfl (fun u hu => ?_)
        rw [(hdm v u hu).1, (hdm v u hu).2, mul_sum, sum_mul, mul_sum]
        refine sum_congr rfl (fun h _ => ?_)
        rw [hLC, mul_inv]
        have : ee ((h : ℝ) * (v : ℕ) / 2 ^ ρ) * ee (-(((v * 2 ^ κ + u : ℕ) : ℝ) * t / 2 ^ (κ + lam))) =
            ee (-((u : ℝ) * t / 2 ^ (κ + lam))) * ee (-((v : ℝ) * (t / 2 ^ lam - h / 2 ^ ρ))) := by
          rw [← ee_add, ← ee_add]; congr 1; rw [hR]; push_cast; field_simp; ring
        rw [← this]; ring
    _ = ∑ h ∈ range (2 ^ ρ), ∑ u ∈ range (2 ^ κ), ∑ v ∈ range (2 ^ lam),
          ((2 : ℂ) ^ κ)⁻¹ * ((2 : ℂ) ^ lam)⁻¹ * (cc f κ ρ u h * f (v * 2 ^ κ) *
            (ee (-((u : ℝ) * t / 2 ^ (κ + lam))) * ee (-((v : ℝ) * (t / 2 ^ lam - h / 2 ^ ρ))))) := by
        exact (sum_congr rfl (fun v _ => sum_comm)).trans
          (sum_comm.trans (sum_congr rfl (fun h _ => sum_comm)))
    _ = _ := by
        refine sum_congr rfl (fun h _ => ?_)
        unfold Au Bv
        rw [mul_mul_mul_comm, sum_mul_sum, mul_sum]
        refine sum_congr rfl (fun u _ => ?_)
        rw [mul_sum]; refine sum_congr rfl (fun v _ => ?_); ring

/-- **Step S5(c)** (P3.4): `|G_{κ,1}(t)| ≤ 2^{-γ(λ)} Σ_h |A_h(t)|`, by (F2) at `(κ, λ)`, `κ ≤ 10λ`. -/
theorem G1_bound {f : ℕ → ℂ} {γ : ℝ → ℝ} (hF : InF γ 10 f) {κ lam ρ s : ℕ} (hκ : κ ≤ 10 * lam)
    (t : ℝ) : ‖∑ h ∈ range (2 ^ ρ), Au f κ ρ s h t * Bv f κ lam ρ h t‖ ≤
      (2 : ℝ) ^ (-γ lam) * ∑ h ∈ range (2 ^ ρ), ‖Au f κ ρ s h t‖ := by
  have hF' := (inFnorm_iff γ 10 f).2 hF
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun h _ => ?_))
  rw [norm_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact hF' κ lam (by exact_mod_cast hκ) _

/-- **Step S5(d)**: `Σ_{h<2^ρ} |c(u,h)|² = 1` (Parseval). -/
theorem cc_parseval {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (κ ρ u : ℕ) :
    ∑ h ∈ range (2 ^ ρ), ‖cc f κ ρ u h‖ ^ 2 = 1 := by
  have := parseval_unimodular ρ (g := fun w => f (u + w * 2 ^ κ) * conj (f (w * 2 ^ κ)))
    (fun w _ => by simp [hf]) 0
  simpa [cc] using this

/-- **Step S5(e)**: `|c'(ℓ)| ≤ 2`. -/
theorem norm_cp_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) (κ ρ ℓ : ℕ) : ‖cp f κ ρ ℓ‖ ≤ 2 := by
  unfold cp
  rw [norm_mul, hf, one_mul]
  refine (norm_sub_le _ _).trans ?_
  simp [hf]; norm_num

/-- **Step S6** (change C5, (35*)): `card{ℓ < 2^{κ+λ} : c'(ℓ) ≠ 0} ≤ C 2^{κ+λ-ρ}` for `ρ < λ`,
by the carry property (F1) at `(λ, κ, ρ)` with `(k₁, k₂) = (0, u)`. -/
theorem S6_card {f : ℕ → ℂ} {C : ℝ} (hC : CarryConst C f) {κ lam ρ : ℕ} (hρ : ρ < lam) :
    (((range (2 ^ (κ + lam))).filter (fun ℓ => cp f κ ρ ℓ ≠ 0)).card : ℝ) ≤
      C * 2 ^ (κ + lam - ρ) := by
  set S := (range (2 ^ (κ + lam))).filter (fun ℓ => cp f κ ρ ℓ ≠ 0) with hS
  set Car := (range (2 ^ lam)).filter (fun ℓ => ∃ k₁ < 2 ^ κ, ∃ k₂ < 2 ^ κ,
      f (ℓ * 2 ^ κ + k₁ + k₂) * starRingEnd ℂ (f (ℓ * 2 ^ κ + k₁)) ≠
        f ((ℓ * 2 ^ κ + k₁ + k₂) % 2 ^ (κ + ρ)) *
          starRingEnd ℂ (f ((ℓ * 2 ^ κ + k₁) % 2 ^ (κ + ρ)))) with hCar
  have hCarB : (Car.card : ℝ) ≤ C * 2 ^ (lam - ρ) := hC lam κ ρ hρ
  have hK : 0 < 2 ^ κ := by positivity
  have himg : S.image (· / 2 ^ κ) ⊆ Car := by
    intro v hv
    rw [mem_image] at hv
    obtain ⟨ℓ, hℓ, rfl⟩ := hv
    rw [hS, mem_filter, mem_range] at hℓ
    rw [hCar, mem_filter, mem_range]
    refine ⟨?_, 0, hK, ℓ % 2 ^ κ, Nat.mod_lt _ hK, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hK]
      calc ℓ < 2 ^ (κ + lam) := hℓ.1
        _ = 2 ^ lam * 2 ^ κ := by rw [pow_add]; ring
    · intro heq; apply hℓ.2; unfold cp; simp only [add_zero] at heq; rw [heq, sub_self, mul_zero]
  have hfib : ∀ v ∈ S.image (· / 2 ^ κ), (S.filter (fun ℓ => ℓ / 2 ^ κ = v)).card ≤ 2 ^ κ := by
    intro v _
    calc _ ≤ (Ico (v * 2 ^ κ) (v * 2 ^ κ + 2 ^ κ)).card := card_le_card (fun ℓ hℓ => by
            rw [mem_filter] at hℓ; rw [mem_Ico]
            have h1 := Nat.div_add_mod' ℓ (2 ^ κ)
            have h2 := Nat.mod_lt ℓ hK
            rw [hℓ.2] at h1
            generalize v * 2 ^ κ = A at *
            constructor <;> omega)
      _ = 2 ^ κ := by simp
  have h1 := card_le_mul_card_image S (2 ^ κ) hfib
  have h2 := card_le_card himg
  calc (S.card : ℝ) ≤ ((2 ^ κ * Car.card : ℕ) : ℝ) := by
        exact_mod_cast h1.trans (Nat.mul_le_mul_left _ h2)
    _ = 2 ^ κ * (Car.card : ℝ) := by push_cast; ring
    _ ≤ 2 ^ κ * (C * 2 ^ (lam - ρ)) := mul_le_mul_of_nonneg_left hCarB (by positivity)
    _ = C * 2 ^ (κ + lam - ρ) := by
        rw [show κ + lam - ρ = κ + (lam - ρ) by omega, pow_add]; ring

/-- `Σ_{w<L} |c'(w)|² ≤ 4 C 2^{κ+λ-ρ}` (Steps S5(e) and S6). -/
theorem cp_sq_sum {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) {C : ℝ} (hC : CarryConst C f) {κ lam ρ : ℕ}
    (hρ : ρ < lam) :
    ∑ ℓ ∈ range (2 ^ (κ + lam)), ‖cp f κ ρ ℓ‖ ^ 2 ≤ 4 * (C * 2 ^ (κ + lam - ρ)) := by
  rw [← sum_filter_of_ne (p := fun ℓ => cp f κ ρ ℓ ≠ 0) (fun ℓ _ h h' => h (by rw [h']; simp))]
  calc _ ≤ ((range (2 ^ (κ + lam))).filter (fun ℓ => cp f κ ρ ℓ ≠ 0)).card • (4 : ℝ) := by
        refine sum_le_card_nsmul _ _ _ (fun ℓ _ => ?_)
        have := norm_cp_le hf κ ρ ℓ
        nlinarith [norm_nonneg (cp f κ ρ ℓ)]
    _ ≤ _ := by rw [nsmul_eq_mul, mul_comm]; gcongr; exact S6_card hC hρ

/-! ## Cauchy–Schwarz with the large sieve, and the gcd splitting -/

/-- Cauchy–Schwarz over `(m', k')` with weights `1/m'`, (41*) and the large sieve (LS) with the
Lean constant: for real `X ≥ 1`,
`Σ_{X/2<m'≤X} (1/m') Σ_{k'<m', (k',m')=1} |Σ_{u<U} z_u e(uk'/m')| ≤ (A₁ (U - 1 + 2X²) Σ|z_u|²)^{1/2}`. -/
theorem csls {X : ℝ} (hX : 1 ≤ X) (U : ℕ) (z : ℕ → ℂ) :
    ∑ m ∈ dyad X, (1 / (m : ℝ)) * ∑ k ∈ (range m).filter (fun k => Nat.Coprime k m),
        ‖∑ u ∈ range U, z u * ee ((k : ℝ) * u / m)‖ ≤
      Real.sqrt (A1 * (((U : ℝ) - 1 + 2 * X ^ 2) * ∑ u ∈ range U, ‖z u‖ ^ 2)) := by
  set P : ℕ → ℕ → ℝ := fun m k => ‖∑ u ∈ range U, z u * ee ((k : ℝ) * u / m)‖ with hP
  set T := (dyad X).sigma (fun m => (range m).filter (fun k => Nat.Coprime k m)) with hT
  have hLS := large_sieve_LS U z hX (dyad X) (fun m hm =>
    ⟨one_le_of_mem_dyad (by linarith) hm, ((mem_dyad (by linarith) m).1 hm).2⟩)
  have e1 : ∑ m ∈ dyad X, (1 / (m : ℝ)) * ∑ k ∈ (range m).filter (fun k => Nat.Coprime k m),
      P m k = ∑ x ∈ T, (1 / (x.1 : ℝ)) * P x.1 x.2 := by
    rw [hT, sum_sigma]; exact sum_congr rfl (fun m _ => by rw [mul_sum])
  have e2 : ∑ x ∈ T, P x.1 x.2 ^ 2 = ∑ m ∈ dyad X, ∑ k ∈ (range m).filter
      (fun k => Nat.Coprime k m), P m k ^ 2 := by rw [hT, sum_sigma]
  have e3 : ∑ x ∈ T, (1 / (x.1 : ℝ)) ^ 2 ≤ A1 := by
    rw [hT, sum_sigma]
    calc ∑ m ∈ dyad X, ∑ k ∈ (range m).filter (fun k => Nat.Coprime k m), (1 / (m : ℝ)) ^ 2
        ≤ ∑ m ∈ dyad X, 1 / (m : ℝ) := by
          refine sum_le_sum (fun m hm => ?_)
          have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast one_le_of_mem_dyad (by linarith) hm
          rw [sum_const, nsmul_eq_mul]
          have hc : (((range m).filter (fun k => Nat.Coprime k m)).card : ℝ) ≤ m := by
            exact_mod_cast (card_filter_le _ _).trans (card_range m).le
          calc _ ≤ (m : ℝ) * (1 / (m : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right hc (by positivity)
            _ = 1 / (m : ℝ) := by field_simp
      _ ≤ A1 := E1_harmonic_dyadic (by linarith)
  have hA1 : 0 ≤ A1 := by unfold A1; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); linarith
  have hS2 : 0 ≤ ∑ x ∈ T, P x.1 x.2 ^ 2 := sum_nonneg (fun _ _ => by positivity)
  rw [show (∑ m ∈ dyad X, (1 / (m : ℝ)) * ∑ k ∈ (range m).filter (fun k => Nat.Coprime k m),
        ‖∑ u ∈ range U, z u * ee ((k : ℝ) * u / m)‖) = _ from e1]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  calc (∑ x ∈ T, (1 / (x.1 : ℝ)) * P x.1 x.2) ^ 2
      ≤ (∑ x ∈ T, (1 / (x.1 : ℝ)) ^ 2) * ∑ x ∈ T, P x.1 x.2 ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ A1 * ∑ x ∈ T, P x.1 x.2 ^ 2 := mul_le_mul_of_nonneg_right e3 hS2
    _ ≤ _ := by rw [e2]; exact mul_le_mul_of_nonneg_left hLS hA1

/-- **Step S7 / Lemma (gcd splitting)**: grouping the pairs `(m, k)` by `d = gcd(k, m)`,
`Σ_{M/2<m≤M} (1/m) Σ_{k<m} Φ(k/m) ≤ Σ_{1≤d≤M} (1/d) Σ_{M/(2d)<m'≤M/d} (1/m')
Σ_{k'<m', (k',m')=1} Φ(k'/m')` for `Φ ≥ 0` (in fact equality). -/
theorem gcd_split {M : ℝ} (hM : 1 ≤ M) (Φ : ℝ → ℝ) (hΦ : ∀ x, 0 ≤ Φ x) :
    ∑ m ∈ dyad M, (1 / (m : ℝ)) * ∑ k ∈ range m, Φ ((k : ℝ) / m) ≤
      ∑ d ∈ Icc 1 ⌊M⌋₊, (1 / (d : ℝ)) * ∑ m' ∈ dyad (M / d), (1 / (m' : ℝ)) *
        ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'), Φ ((k' : ℝ) / m') := by
  have hM0 : (0 : ℝ) ≤ M := by linarith
  -- split each inner sum by `d = gcd(k, m)`
  have step1 : ∀ m ∈ dyad M, (1 / (m : ℝ)) * ∑ k ∈ range m, Φ ((k : ℝ) / m) =
      ∑ d ∈ Icc 1 ⌊M⌋₊, ∑ k ∈ (range m).filter (fun k => Nat.gcd k m = d),
        (1 / (m : ℝ)) * Φ ((k : ℝ) / m) := by
    intro m hm
    have hm1 := one_le_of_mem_dyad hM0 hm
    have hmM := ((mem_dyad hM0 m).1 hm).2
    rw [mul_sum]
    refine (sum_fiberwise_of_maps_to (g := fun k => Nat.gcd k m) (fun k _ => ?_) _).symm
    rw [mem_Icc]
    refine ⟨Nat.pos_of_ne_zero (fun h => by
      have := (Nat.gcd_eq_zero_iff.1 h).2; omega), Nat.le_floor ?_⟩
    calc ((Nat.gcd k m : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right k m)
      _ ≤ M := hmM
  rw [sum_congr rfl step1, sum_comm]
  refine sum_le_sum (fun d hd => ?_)
  have hd1 : 1 ≤ d := (mem_Icc.1 hd).1
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
  have hdM : (d : ℝ) ≤ M := (Nat.le_floor_iff hM0).1 (mem_Icc.1 hd).2
  have hMd0 : 0 ≤ M / d := div_nonneg hM0 hdR.le
  set SL := (dyad M).sigma (fun m => (range m).filter (fun k => Nat.gcd k m = d)) with hSL
  set SR := (dyad (M / d)).sigma (fun m' => (range m').filter (fun k => Nat.Coprime k m'))
    with hSR
  have eL : ∑ m ∈ dyad M, ∑ k ∈ (range m).filter (fun k => Nat.gcd k m = d),
      (1 / (m : ℝ)) * Φ ((k : ℝ) / m) = ∑ x ∈ SL, (1 / (x.1 : ℝ)) * Φ ((x.2 : ℝ) / x.1) := by
    rw [hSL, sum_sigma']
  have eR : (1 / (d : ℝ)) * ∑ m' ∈ dyad (M / d), (1 / (m' : ℝ)) *
      ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'), Φ ((k' : ℝ) / m') =
      ∑ y ∈ SR, (1 / (d : ℝ)) * ((1 / (y.1 : ℝ)) * Φ ((y.2 : ℝ) / y.1)) := by
    rw [hSR, sum_sigma, mul_sum]
    exact sum_congr rfl (fun m' _ => by rw [mul_sum, mul_sum])
  rw [eL, eR]
  set ψ : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x => ⟨x.1 / d, x.2 / d⟩ with hψ
  have hdvd : ∀ x ∈ SL, d ∣ x.1 ∧ d ∣ x.2 := by
    intro x hx
    rw [hSL, mem_sigma, mem_filter] at hx
    rw [← hx.2.2]; exact ⟨Nat.gcd_dvd_right _ _, Nat.gcd_dvd_left _ _⟩
  have hinj : Set.InjOn ψ SL := by
    intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := hdvd x hx
    obtain ⟨hy1, hy2⟩ := hdvd y hy
    simp only [hψ, Sigma.mk.injEq, heq_eq_eq] at hxy
    have e1 : x.1 = y.1 := by
      rw [← Nat.div_mul_cancel hx1, ← Nat.div_mul_cancel hy1, hxy.1]
    have e2 : x.2 = y.2 := by
      rw [← Nat.div_mul_cancel hx2, ← Nat.div_mul_cancel hy2, hxy.2]
    exact Sigma.ext e1 (heq_of_eq e2)
  have hval : ∀ x ∈ SL, (1 / (x.1 : ℝ)) * Φ ((x.2 : ℝ) / x.1) =
      (1 / (d : ℝ)) * ((1 / ((ψ x).1 : ℝ)) * Φ (((ψ x).2 : ℝ) / (ψ x).1)) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hdvd x hx
    simp only [hψ]
    rw [Nat.cast_div hx1 hdR.ne', Nat.cast_div hx2 hdR.ne']
    have hm1 : (0 : ℝ) < x.1 := by
      rw [hSL, mem_sigma] at hx; exact_mod_cast one_le_of_mem_dyad hM0 hx.1
    rw [div_div_div_cancel_right₀ hdR.ne']
    field_simp
  have himg : SL.image ψ ⊆ SR := by
    intro y hy
    rw [mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨hx1, hx2⟩ := hdvd x hx
    rw [hSL, mem_sigma, mem_filter, mem_range] at hx
    obtain ⟨hxm, hxk, hg⟩ := hx
    have hmM := (mem_dyad hM0 x.1).1 hxm
    rw [hSR, mem_sigma, mem_filter, mem_range, mem_dyad hMd0]
    simp only [hψ]
    rw [Nat.cast_div hx1 hdR.ne']
    refine ⟨⟨?_, ?_⟩, Nat.div_lt_div_of_lt_of_dvd hx1 hxk, ?_⟩
    · rw [div_div, show M / ((d : ℝ) * 2) = (M / 2) / d by ring]
      exact (div_lt_div_iff_of_pos_right hdR).2 hmM.1
    · exact div_le_div_of_nonneg_right hmM.2 hdR.le
    · have hpos : 0 < Nat.gcd x.2 x.1 := by rw [hg]; omega
      have := Nat.coprime_div_gcd_div_gcd hpos
      rwa [hg] at this
  calc ∑ x ∈ SL, (1 / (x.1 : ℝ)) * Φ ((x.2 : ℝ) / x.1)
      = ∑ x ∈ SL, (1 / (d : ℝ)) * ((1 / ((ψ x).1 : ℝ)) * Φ (((ψ x).2 : ℝ) / (ψ x).1)) :=
        sum_congr rfl hval
    _ = ∑ y ∈ SL.image ψ, (1 / (d : ℝ)) * ((1 / (y.1 : ℝ)) * Φ ((y.2 : ℝ) / y.1)) :=
        by rw [sum_image hinj]
    _ ≤ ∑ y ∈ SR, (1 / (d : ℝ)) * ((1 / (y.1 : ℝ)) * Φ ((y.2 : ℝ) / y.1)) :=
        sum_le_sum_of_subset_of_nonneg himg (fun y _ _ => by
          have := hΦ ((y.2 : ℝ) / y.1); positivity)

/-! ## Steps S7–S9: the bound for `S'_I` -/

theorem sum_sqrt_le (s : Finset ℕ) (b : ℕ → ℝ) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, Real.sqrt (b i) ≤ Real.sqrt (s.card * ∑ i ∈ s, b i) := by
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  have := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (b i)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, nsmul_eq_mul] at this
  rw [sum_congr rfl (fun i hi => Real.sq_sqrt (hb i hi))] at this
  linarith

theorem inv_mul_sqrt_le {a Z W : ℝ} (ha : 0 < a) (_hZ : 0 ≤ Z) (h : Z ≤ W * a ^ 2) :
    a⁻¹ * Real.sqrt Z ≤ Real.sqrt W := by
  have e : a⁻¹ * Real.sqrt Z = Real.sqrt (Z / a ^ 2) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq ha.le, inv_mul_eq_div]
  rw [e]
  exact Real.sqrt_le_sqrt (by rw [div_le_iff₀ (by positivity)]; exact h)

theorem Au_eq (f : ℕ → ℂ) (κ ρ s h : ℕ) (θ' x : ℝ) :
    Au f κ ρ s h (θ' - x * 2 ^ s) = ((2 : ℂ) ^ κ)⁻¹ *
      ∑ u ∈ range (2 ^ κ), cc f κ ρ u h * ee (-((u : ℝ) * θ' / 2 ^ s)) * ee (x * u) := by
  unfold Au
  refine congrArg (HMul.hMul _) (sum_congr rfl (fun u _ => ?_))
  rw [mul_assoc, ← ee_add]
  refine congrArg (fun w => cc f κ ρ u h * ee w) ?_
  have : (2 : ℝ) ^ s ≠ 0 := by positivity
  field_simp; ring

theorem G2_eq (f : ℕ → ℂ) (κ ρ s : ℕ) (θ' x : ℝ) :
    G2 f κ ρ s (θ' - x * 2 ^ s) = ((2 : ℂ) ^ s)⁻¹ *
      ∑ ℓ ∈ range (2 ^ s), cp f κ ρ ℓ * ee (-((ℓ : ℝ) * θ' / 2 ^ s)) * ee (x * ℓ) := by
  unfold G2
  refine congrArg (HMul.hMul _) (sum_congr rfl (fun u _ => ?_))
  rw [mul_assoc, ← ee_add]
  refine congrArg (fun w => cp f κ ρ u * ee w) ?_
  have : (2 : ℝ) ^ s ≠ 0 := by positivity
  field_simp; ring

theorem norm_two_inv_mul (k : ℕ) (z : ℂ) : ‖((2 : ℂ) ^ k)⁻¹ * z‖ = ((2 : ℝ) ^ k)⁻¹ * ‖z‖ :=
  norm_two_pow_inv_mul k z

/-- **Steps S7–S9** with general admissible parameters `(κ, λ, ρ)` (the same `κ` for every `d`,
as allowed by Finding `F:kappa` of W0a): if `κ ≤ 10λ`, `ρ < λ`, `M² ≤ 2^κ`, `2M² ≤ 2^{κ+λ}` and
`g₀ ≤ γ(λ)`, then for every `ϑ'`
`S'_I(ϑ') ≤ (1 + log M) (2^{-g₀} (3A₁2^ρ)^{1/2} + (8A₁C 2^{-ρ})^{1/2})`.
(`3 = δ₁` is the Lean large-sieve factor.) -/
theorem SpI_bound_params {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ = 1) {C : ℝ}
    (hC : CarryConst C f) {γ : ℝ → ℝ} (hF : InF γ 10 f) {M : ℝ} (hM : 1 ≤ M)
    {κ lam ρ : ℕ} (hκ10 : κ ≤ 10 * lam) (hρ : ρ < lam) (hMκ : M ^ 2 ≤ 2 ^ κ)
    (hMs : 2 * M ^ 2 ≤ 2 ^ (κ + lam)) {g0 : ℝ} (hg0 : g0 ≤ γ lam) (θ' : ℝ) :
    SpI f (κ + lam) M θ' ≤ (1 + Real.log M) * ((2 : ℝ) ^ (-g0) * Real.sqrt (3 * A1 * 2 ^ ρ) +
      Real.sqrt (8 * A1 * C * ((2 : ℝ) ^ ρ)⁻¹)) := by
  set s := κ + lam with hs
  set E := (2 : ℝ) ^ (-g0) * Real.sqrt (3 * A1 * 2 ^ ρ) + Real.sqrt (8 * A1 * C * ((2 : ℝ) ^ ρ)⁻¹)
    with hE
  have hA1 : 0 ≤ A1 := by unfold A1; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); linarith
  have hE0 : 0 ≤ E := by positivity
  set Φ : ℝ → ℝ := fun x => (2 : ℝ) ^ (-g0) * ∑ h ∈ range (2 ^ ρ), ‖Au f κ ρ s h (θ' - x * 2 ^ s)‖ +
    ‖G2 f κ ρ s (θ' - x * 2 ^ s)‖ with hΦ
  have hΦ0 : ∀ x, 0 ≤ Φ x := fun x => by
    simp only [hΦ]; have := sum_nonneg (fun h (_ : h ∈ range (2 ^ ρ)) =>
      norm_nonneg (Au f κ ρ s h (θ' - x * 2 ^ s))); positivity
  -- pointwise: Step S5 + S5(c)
  have hpt : ∀ x : ℝ, ‖ghat s f (θ' - x * 2 ^ s)‖ ≤ Φ x := by
    intro x
    rw [hs, decomp hf κ ρ lam]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (G1_bound hF hκ10 _).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg (fun _ _ =>
      norm_nonneg _)))
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  -- the bound for one `d`
  have perd : ∀ d ∈ Icc 1 ⌊M⌋₊, ∑ m' ∈ dyad (M / d), (1 / (m' : ℝ)) *
      ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'), Φ ((k' : ℝ) / m') ≤ E := by
    intro d hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Icc.1 hd).1
    have hdM : (d : ℝ) ≤ M := (Nat.le_floor_iff (by linarith)).1 (mem_Icc.1 hd).2
    set X := M / d with hX
    have hX1 : 1 ≤ X := by rw [hX, le_div_iff₀ (by linarith)]; linarith
    have hXM : X ^ 2 ≤ M ^ 2 := by
      have : X ≤ M := by rw [hX, div_le_iff₀ (by linarith)]; nlinarith
      nlinarith
    -- rearrangement
    have hre : ∑ m' ∈ dyad X, (1 / (m' : ℝ)) * ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'),
        Φ ((k' : ℝ) / m') = (2 : ℝ) ^ (-g0) * ∑ h ∈ range (2 ^ ρ), ∑ m' ∈ dyad X, (1 / (m' : ℝ)) *
          ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'),
            ‖Au f κ ρ s h (θ' - (k' : ℝ) / m' * 2 ^ s)‖ +
        ∑ m' ∈ dyad X, (1 / (m' : ℝ)) * ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'),
            ‖G2 f κ ρ s (θ' - (k' : ℝ) / m' * 2 ^ s)‖ := by
      have p1 : ∀ m' : ℕ, (1 / (m' : ℝ)) * ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'),
          Φ ((k' : ℝ) / m') = (2 : ℝ) ^ (-g0) * ∑ h ∈ range (2 ^ ρ), ((1 / (m' : ℝ)) *
            ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'),
              ‖Au f κ ρ s h (θ' - (k' : ℝ) / m' * 2 ^ s)‖) +
          (1 / (m' : ℝ)) * ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'),
            ‖G2 f κ ρ s (θ' - (k' : ℝ) / m' * 2 ^ s)‖ := by
        intro m'
        have hA : ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'), (2 : ℝ) ^ (-g0) *
            ∑ h ∈ range (2 ^ ρ), ‖Au f κ ρ s h (θ' - (k' : ℝ) / m' * 2 ^ s)‖ =
            (2 : ℝ) ^ (-g0) * ∑ h ∈ range (2 ^ ρ), ∑ k' ∈ (range m').filter
              (fun k => Nat.Coprime k m'), ‖Au f κ ρ s h (θ' - (k' : ℝ) / m' * 2 ^ s)‖ := by
          rw [← mul_sum]; exact congrArg _ sum_comm
        simp only [hΦ]
        rw [sum_add_distrib, hA, ← mul_sum]
        ring
      rw [sum_congr rfl (fun m' _ => p1 m'), sum_add_distrib, ← mul_sum]
      congr 1; congr 1
      exact sum_comm
    rw [hre]
    -- the `u`-part
    have hQ1 : ∀ h ∈ range (2 ^ ρ), ∑ m' ∈ dyad X, (1 / (m' : ℝ)) *
        ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'),
          ‖Au f κ ρ s h (θ' - (k' : ℝ) / m' * 2 ^ s)‖ ≤
        Real.sqrt (3 * A1 * (∑ u ∈ range (2 ^ κ), ‖cc f κ ρ u h‖ ^ 2) / 2 ^ κ) := by
      intro h _
      set z : ℕ → ℂ := fun u => cc f κ ρ u h * ee (-((u : ℝ) * θ' / 2 ^ s)) with hz
      have hzn : ∀ u, ‖z u‖ = ‖cc f κ ρ u h‖ := fun u => by simp [hz, norm_ee]
      have e : ∀ m' k' : ℕ, ‖Au f κ ρ s h (θ' - (k' : ℝ) / m' * 2 ^ s)‖ =
          ((2 : ℝ) ^ κ)⁻¹ * ‖∑ u ∈ range (2 ^ κ), z u * ee ((k' : ℝ) * u / m')‖ := by
        intro m' k'
        rw [Au_eq, norm_two_inv_mul]
        refine congrArg (fun w => ((2 : ℝ) ^ κ)⁻¹ * ‖w‖) (sum_congr rfl (fun u _ => ?_))
        simp only [hz]
        rw [show ((k' : ℝ) / m' * u) = (k' : ℝ) * u / m' by ring]
      simp only [e]
      have e2 : ∑ m' ∈ dyad X, (1 / (m' : ℝ)) * ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'),
          ((2 : ℝ) ^ κ)⁻¹ * ‖∑ u ∈ range (2 ^ κ), z u * ee ((k' : ℝ) * u / m')‖ =
          ((2 : ℝ) ^ κ)⁻¹ * ∑ m' ∈ dyad X, (1 / (m' : ℝ)) *
            ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'),
              ‖∑ u ∈ range (2 ^ κ), z u * ee ((k' : ℝ) * u / m')‖ := by
        rw [mul_sum]; refine sum_congr rfl (fun m' _ => ?_)
        rw [← mul_sum]; ring
      rw [e2]
      refine (mul_le_mul_of_nonneg_left (csls hX1 (2 ^ κ) z) (by positivity)).trans ?_
      simp only [hzn]
      have hS : 0 ≤ ∑ u ∈ range (2 ^ κ), ‖cc f κ ρ u h‖ ^ 2 := sum_nonneg (fun _ _ => by positivity)
      apply inv_mul_sqrt_le (by positivity) (by
        have : (0 : ℝ) ≤ ((2 ^ κ : ℕ) : ℝ) - 1 + 2 * X ^ 2 := by
          have : (1 : ℝ) ≤ ((2 ^ κ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
          nlinarith
        positivity)
      have hΔ : ((2 ^ κ : ℕ) : ℝ) - 1 + 2 * X ^ 2 ≤ 3 * 2 ^ κ := by push_cast; linarith
      have h2k : (0 : ℝ) < 2 ^ κ := by positivity
      rw [div_mul_eq_mul_div, mul_div_assoc, show ((2 : ℝ) ^ κ) ^ 2 / 2 ^ κ = 2 ^ κ by
        field_simp]
      calc A1 * ((((2 ^ κ : ℕ) : ℝ) - 1 + 2 * X ^ 2) * ∑ u ∈ range (2 ^ κ), ‖cc f κ ρ u h‖ ^ 2)
          ≤ A1 * ((3 * 2 ^ κ) * ∑ u ∈ range (2 ^ κ), ‖cc f κ ρ u h‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΔ hS) hA1
        _ = _ := by ring
    -- the `w`-part
    have hQ2 : ∑ m' ∈ dyad X, (1 / (m' : ℝ)) * ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'),
        ‖G2 f κ ρ s (θ' - (k' : ℝ) / m' * 2 ^ s)‖ ≤ Real.sqrt (8 * A1 * C * ((2 : ℝ) ^ ρ)⁻¹) := by
      set z : ℕ → ℂ := fun ℓ => cp f κ ρ ℓ * ee (-((ℓ : ℝ) * θ' / 2 ^ s)) with hz
      have hzn : ∀ u, ‖z u‖ = ‖cp f κ ρ u‖ := fun u => by simp [hz, norm_ee]
      have e : ∀ m' k' : ℕ, ‖G2 f κ ρ s (θ' - (k' : ℝ) / m' * 2 ^ s)‖ =
          ((2 : ℝ) ^ s)⁻¹ * ‖∑ u ∈ range (2 ^ s), z u * ee ((k' : ℝ) * u / m')‖ := by
        intro m' k'
        rw [G2_eq, norm_two_inv_mul]
        refine congrArg (fun w => ((2 : ℝ) ^ s)⁻¹ * ‖w‖) (sum_congr rfl (fun u _ => ?_))
        simp only [hz]
        rw [show ((k' : ℝ) / m' * u) = (k' : ℝ) * u / m' by ring]
      simp only [e]
      have e2 : ∑ m' ∈ dyad X, (1 / (m' : ℝ)) * ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'),
          ((2 : ℝ) ^ s)⁻¹ * ‖∑ u ∈ range (2 ^ s), z u * ee ((k' : ℝ) * u / m')‖ =
          ((2 : ℝ) ^ s)⁻¹ * ∑ m' ∈ dyad X, (1 / (m' : ℝ)) *
            ∑ k' ∈ (range m').filter (fun k => Nat.Coprime k m'),
              ‖∑ u ∈ range (2 ^ s), z u * ee ((k' : ℝ) * u / m')‖ := by
        rw [mul_sum]; refine sum_congr rfl (fun m' _ => ?_)
        rw [← mul_sum]; ring
      rw [e2]
      refine (mul_le_mul_of_nonneg_left (csls hX1 (2 ^ s) z) (by positivity)).trans ?_
      simp only [hzn]
      have hS : 0 ≤ ∑ u ∈ range (2 ^ s), ‖cp f κ ρ u‖ ^ 2 := sum_nonneg (fun _ _ => by positivity)
      have hS4 := cp_sq_sum hf hC hρ (κ := κ)
      have h1s : (1 : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      apply inv_mul_sqrt_le (by positivity) (by
        have : (0 : ℝ) ≤ ((2 ^ s : ℕ) : ℝ) - 1 + 2 * X ^ 2 := by nlinarith
        positivity)
      have hΔ : ((2 ^ s : ℕ) : ℝ) - 1 + 2 * X ^ 2 ≤ 2 * 2 ^ s := by push_cast; linarith
      have hsplit : (2 : ℝ) ^ s = 2 ^ (s - ρ) * 2 ^ ρ := by
        rw [← pow_add]; congr 1; omega
      have hρpos : (0 : ℝ) < 2 ^ ρ := by positivity
      have hsr : (0 : ℝ) ≤ 2 ^ (s - ρ) := by positivity
      calc A1 * ((((2 ^ s : ℕ) : ℝ) - 1 + 2 * X ^ 2) * ∑ u ∈ range (2 ^ s), ‖cp f κ ρ u‖ ^ 2)
          ≤ A1 * ((2 * 2 ^ s) * (4 * (C * 2 ^ (s - ρ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hΔ hS4 hS (by positivity)) hA1
        _ = 8 * A1 * C * ((2 : ℝ) ^ ρ)⁻¹ * ((2 : ℝ) ^ s) ^ 2 := by
            rw [sq, hsplit]; field_simp; ring
    -- combine
    have hsumh : ∑ h ∈ range (2 ^ ρ), ∑ u ∈ range (2 ^ κ), ‖cc f κ ρ u h‖ ^ 2 = 2 ^ κ := by
      rw [sum_comm, sum_congr rfl (fun u _ => cc_parseval hf κ ρ u)]; simp
    have hcol : ∑ h ∈ range (2 ^ ρ), Real.sqrt (3 * A1 * (∑ u ∈ range (2 ^ κ), ‖cc f κ ρ u h‖ ^ 2) /
        2 ^ κ) ≤ Real.sqrt (3 * A1 * 2 ^ ρ) := by
      refine (sum_sqrt_le _ _ (fun h _ => by positivity)).trans (Real.sqrt_le_sqrt ?_)
      have e3 : ∑ h ∈ range (2 ^ ρ), 3 * A1 * (∑ u ∈ range (2 ^ κ), ‖cc f κ ρ u h‖ ^ 2) / 2 ^ κ =
          3 * A1 := by
        rw [← sum_div, ← mul_sum, hsumh]; field_simp
      rw [e3, card_range]; push_cast; apply le_of_eq; ring
    have := (sum_le_sum hQ1).trans hcol
    calc _ ≤ (2 : ℝ) ^ (-g0) * Real.sqrt (3 * A1 * 2 ^ ρ) + Real.sqrt (8 * A1 * C * ((2 : ℝ) ^ ρ)⁻¹) :=
          add_le_add (mul_le_mul_of_nonneg_left this (by positivity)) hQ2
      _ = E := rfl
  -- assemble
  calc SpI f s M θ' ≤ ∑ m ∈ dyad M, (1 / (m : ℝ)) * ∑ k ∈ range m, Φ ((k : ℝ) / m) := by
        unfold SpI
        exact sum_le_sum (fun m _ => mul_le_mul_of_nonneg_left
          (sum_le_sum (fun k _ => hpt _)) (by positivity))
    _ ≤ _ := gcd_split hM Φ hΦ0
    _ ≤ ∑ d ∈ Icc 1 ⌊M⌋₊, (1 / (d : ℝ)) * E :=
        sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left (perd d hd) (by positivity))
    _ = (∑ d ∈ Icc 1 ⌊M⌋₊, 1 / (d : ℝ)) * E := by rw [sum_mul]
    _ ≤ (1 + Real.log M) * E := mul_le_mul_of_nonneg_right (E2_harmonic hM) hE0

/-! ## Step S10: constants and assembly -/

/-- The main-branch constant with the Lean large sieve, `K_I^{Lean} = 2 A₁^{1/2} (√3 + 4)`. -/
noncomputable def KIlean : ℝ := 2 * Real.sqrt A1 * (Real.sqrt 3 + 4)

/-- `K_I^{Lean} = 2A₁^{1/2}(√3 + 4) < 14.92 ≤ 15`. -/
theorem KIlean_le : KIlean ≤ 14.92 := by
  have hl := Real.log_two_lt_d9
  have hA : Real.sqrt A1 ≤ 1.3013 := by
    calc Real.sqrt A1 ≤ Real.sqrt (1.3013 ^ 2) := Real.sqrt_le_sqrt (by unfold A1; nlinarith)
      _ = 1.3013 := Real.sqrt_sq (by norm_num)
  have h3 : Real.sqrt 3 ≤ 1.7321 := by
    calc Real.sqrt 3 ≤ Real.sqrt (1.7321 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 1.7321 := Real.sqrt_sq (by norm_num)
  have hA0 := Real.sqrt_nonneg A1
  have h30 := Real.sqrt_nonneg 3
  unfold KIlean
  nlinarith [mul_le_mul hA (add_le_add_right h3 4) (by positivity) (by norm_num : (0 : ℝ) ≤ 1.3013)]

theorem A1_nonneg : 0 ≤ A1 := by
  unfold A1; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); linarith

/-- The cost of `ρ₁ = ⌊γ*⌋` ((P3.7)) in the form used in Step S10:
`2^{-γ*}(3A₁2^ρ)^{1/2} + (8A₁C2^{-ρ})^{1/2} ≤ A₁^{1/2}(√3 + 4√C) 2^{-γ*/2}`
for `ρ ≤ γ* < ρ + 1`. -/
theorem E_le {A C g : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) {ρ : ℕ} (hρ1 : (ρ : ℝ) ≤ g) (hρ2 : g < ρ + 1) :
    (2 : ℝ) ^ (-g) * Real.sqrt (3 * A * 2 ^ ρ) + Real.sqrt (8 * A * C * ((2 : ℝ) ^ ρ)⁻¹) ≤
      Real.sqrt A * (Real.sqrt 3 + 4 * Real.sqrt C) * (2 : ℝ) ^ (-g / 2) := by
  set Y := (2 : ℝ) ^ (-g / 2) with hYdef
  have hY : 0 < Y := Real.rpow_pos_of_pos (by norm_num) _
  have hY2 : Y ^ 2 = (2 : ℝ) ^ (-g) := by
    rw [hYdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
  have hP : (0 : ℝ) < 2 ^ ρ := by positivity
  have hρY : (2 : ℝ) ^ ρ * Y ^ 2 = (2 : ℝ) ^ ((ρ : ℝ) - g) := by
    rw [hY2, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]; ring_nf
  have h1 : (2 : ℝ) ^ ρ * Y ^ 2 ≤ 1 := by
    rw [hρY]; exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have h2 : 1 ≤ 2 * ((2 : ℝ) ^ ρ * Y ^ 2) := by
    rw [hρY]
    calc (1 : ℝ) ≤ (2 : ℝ) ^ ((ρ : ℝ) - g + 1) := Real.one_le_rpow (by norm_num) (by linarith)
      _ = 2 * (2 : ℝ) ^ ((ρ : ℝ) - g) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  -- first piece
  have hs1 : Real.sqrt ((2 : ℝ) ^ ρ) * Y ≤ 1 := by
    have : Real.sqrt ((2 : ℝ) ^ ρ * Y ^ 2) ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_mul hP.le, Real.sqrt_sq hY.le] at this
  have P1 : (2 : ℝ) ^ (-g) * Real.sqrt (3 * A * 2 ^ ρ) ≤ Real.sqrt A * Real.sqrt 3 * Y := by
    rw [← hY2, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
    have h0 : 0 ≤ Real.sqrt 3 * Real.sqrt A * Y := by positivity
    calc Y ^ 2 * (Real.sqrt 3 * Real.sqrt A * Real.sqrt ((2 : ℝ) ^ ρ))
        = (Real.sqrt 3 * Real.sqrt A * Y) * (Real.sqrt ((2 : ℝ) ^ ρ) * Y) := by ring
      _ ≤ (Real.sqrt 3 * Real.sqrt A * Y) * 1 := mul_le_mul_of_nonneg_left hs1 h0
      _ = _ := by ring
  -- second piece
  have hinv : ((2 : ℝ) ^ ρ)⁻¹ ≤ 2 * Y ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hP]; linarith
  have P2 : Real.sqrt (8 * A * C * ((2 : ℝ) ^ ρ)⁻¹) ≤ 4 * Real.sqrt A * Real.sqrt C * Y := by
    have e : 4 * Real.sqrt A * Real.sqrt C * Y = Real.sqrt (16 * A * C * Y ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq hY.le, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [e]
    apply Real.sqrt_le_sqrt
    have hAC : 0 ≤ A * C := mul_nonneg hA hC
    nlinarith
  calc _ ≤ Real.sqrt A * Real.sqrt 3 * Y + 4 * Real.sqrt A * Real.sqrt C * Y := add_le_add P1 P2
    _ = _ := by ring

/-- **Proposition 1** (main branch, `γ* ≥ 1`), with the explicit Lean constant:
`S_I(ϑ) ≤ 2A₁^{1/2}(√3 + 4) C^{1/2} (μ+ν)² 2^{μ+ν-γ*/2}`, `γ* = γ((μ+ν)/3)`. -/
theorem prop1_main {C : ℝ} (hC1 : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ = 1) (hC : CarryConst C f) (hF : InF γ 10 f) {M N : ℝ} (hM : 1 ≤ M)
    (hMN : M ≤ N) (hM2 : M ^ 2 ≤ N) (I : ℕ → Set ℝ) (hIc : ∀ m ∈ dyad M, (I m).OrdConnected)
    (hI : ∀ m ∈ dyad M, I m ⊆ Set.Icc 0 (M * N))
    (hg : 1 ≤ γ (((Mexp M + Mexp N : ℕ) : ℝ) / 3)) (θ : ℝ) :
    SI f M N I θ ≤ KIlean * Real.sqrt C * ((Mexp M + Mexp N : ℕ) : ℝ) ^ 2 *
      (2 : ℝ) ^ (((Mexp M + Mexp N : ℕ) : ℝ) - γ (((Mexp M + Mexp N : ℕ) : ℝ) / 3) / 2) := by
  obtain ⟨hμ, hμν, hs2, hMNs, hMν⟩ := S0 hM hMN hM2
  obtain ⟨-, hMμ⟩ := Mexp_spec hM
  set μ := Mexp M with hμdef
  set ν := Mexp N with hνdef
  set s := μ + ν with hsdef
  set gs := γ ((s : ℝ) / 3) with hgs
  set κ := min (2 * μ) ν with hκ
  set lam := s - κ with hlam
  set ρ := ⌊gs⌋₊ with hρdef
  have hκν : κ ≤ ν := min_le_right _ _
  have hsκ : κ + lam = s := by omega
  have h3κ : 3 * κ ≤ 2 * s := by
    rcases le_total (2 * μ) ν with h | h
    · rw [hκ, min_eq_left h]; omega
    · rw [hκ, min_eq_right h]; omega
  have hκ10 : κ ≤ 10 * lam := by omega
  have hMκ : M ^ 2 ≤ 2 ^ κ := by
    rcases le_total (2 * μ) ν with h | h
    · rw [hκ, min_eq_left h, pow_mul']
      have : M ^ 2 < (2 ^ μ) ^ 2 := by
        apply pow_lt_pow_left₀ hMμ (by linarith) (by norm_num)
      exact this.le
    · rw [hκ, min_eq_right h]; exact hMν.le
  have hMs : 2 * M ^ 2 ≤ 2 ^ (κ + lam) := by
    rw [hsκ]
    calc 2 * M ^ 2 ≤ 2 * 2 ^ ν := by linarith
      _ = 2 ^ (ν + 1) := by ring
      _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) (by omega)
  have hlam3 : (s : ℝ) / 3 ≤ lam := by
    have : s ≤ 3 * lam := by omega
    rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : s ≤ lam * 3)
  have hglam : gs ≤ γ lam := hmono hlam3
  have hρ1 : (ρ : ℝ) ≤ gs := Nat.floor_le (by linarith)
  have hρ2 : gs < ρ + 1 := Nat.lt_floor_add_one gs
  have hhalf := gamma_le_half (c := 10) (by norm_num) hf hF lam
  have hlam1 : 1 ≤ lam := by omega
  have hρlam : ρ < lam := by
    have : (ρ : ℝ) < lam := by
      have : (1 : ℝ) ≤ lam := by exact_mod_cast hlam1
      linarith
    exact_mod_cast this
  -- the bound on `S'_I`
  have hSp : ∀ θ', SpI f s M θ' ≤ (1 + Real.log M) * ((2 : ℝ) ^ (-gs) *
      Real.sqrt (3 * A1 * 2 ^ ρ) + Real.sqrt (8 * A1 * C * ((2 : ℝ) ^ ρ)⁻¹)) := by
    intro θ'
    have := SpI_bound_params hf hC hF hM hκ10 hρlam hMκ hMs hglam θ'
    rwa [hsκ] at this
  set Y := (2 : ℝ) ^ (-gs / 2) with hY
  have hY0 : 0 < Y := Real.rpow_pos_of_pos (by norm_num) _
  have hlogM : 1 + Real.log M ≤ s := by
    have h1 : Real.log M ≤ μ * Real.log 2 := by
      rw [← Real.log_pow]; exact Real.log_le_log (by linarith) hMμ.le
    have hl := Real.log_two_lt_d9
    have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hμR : (1 : ℝ) ≤ μ := by exact_mod_cast hμ
    have hνR : (1 : ℝ) ≤ ν := by exact_mod_cast (le_trans hμ hμν)
    have : (s : ℝ) = μ + ν := by rw [hsdef]; push_cast; ring
    rw [this]; nlinarith
  have hE := E_le A1_nonneg (by linarith : (0 : ℝ) ≤ C) hρ1 hρ2
  rw [← hY] at hE
  set B := (s : ℝ) * (Real.sqrt A1 * (Real.sqrt 3 + 4 * Real.sqrt C) * Y) with hB
  have hB0 : 0 ≤ B := by positivity
  have hSpB : ∀ θ', SpI f s M θ' ≤ B := by
    intro θ'
    refine (hSp θ').trans ?_
    have h0 : 0 ≤ (2 : ℝ) ^ (-gs) * Real.sqrt (3 * A1 * 2 ^ ρ) +
        Real.sqrt (8 * A1 * C * ((2 : ℝ) ^ ρ)⁻¹) := by positivity
    exact mul_le_mul hlogM hE h0 (by positivity)
  have hS2 := S2_expand f hM hMNs I hIc hI θ
  have hE3 := E3_two_pow hs2
  have hsum : ∑ h ∈ range (2 ^ s), minSin ((2 : ℝ) ^ s) ((h : ℝ) / 2 ^ s) *
      SpI f s M ((h : ℝ) - θ * 2 ^ s) ≤ B * (2 * s * 2 ^ s) := by
    calc _ ≤ ∑ h ∈ range (2 ^ s), minSin ((2 : ℝ) ^ s) ((h : ℝ) / 2 ^ s) * B :=
          sum_le_sum (fun h _ => mul_le_mul_of_nonneg_left (hSpB _)
            (minSin_nonneg (by positivity) _))
      _ = B * ∑ h ∈ range (2 ^ s), minSin ((2 : ℝ) ^ s) ((h : ℝ) / 2 ^ s) := by
          rw [mul_comm, sum_mul]
      _ ≤ B * (2 * s * 2 ^ s) := mul_le_mul_of_nonneg_left hE3 hB0
  have hpow : (2 : ℝ) ^ ((s : ℝ) - gs / 2) = 2 ^ s * Y := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_natCast, hY, neg_div]
  rw [hpow]
  have hsC : Real.sqrt 3 ≤ Real.sqrt 3 * Real.sqrt C := by
    have : 1 ≤ Real.sqrt C := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hC1
    nlinarith [Real.sqrt_nonneg 3]
  calc SI f M N I θ ≤ B * (2 * s * 2 ^ s) := hS2.trans hsum
    _ = 2 * Real.sqrt A1 * (Real.sqrt 3 + 4 * Real.sqrt C) * s ^ 2 * (2 ^ s * Y) := by
        rw [hB]; ring
    _ ≤ 2 * Real.sqrt A1 * ((Real.sqrt 3 + 4) * Real.sqrt C) * s ^ 2 * (2 ^ s * Y) := by
        gcongr; nlinarith
    _ = KIlean * Real.sqrt C * (s : ℝ) ^ 2 * (2 ^ s * Y) := by unfold KIlean; ring

/-- **Proposition 1** (uniform form of [MR15, Proposition 1]; note Prop. P3, (30*)), `K_I = 15`.
Paper: W0a-P3-full.tex, Proposition `P:prop1` (note Part P3, Proposition P3).
For `C ≥ 1`, non-decreasing `γ`, `f ∈ 𝓕(C, γ)` (unimodular, `CarryConst C f`, `InF γ 10 f`),
real `1 ≤ M ≤ N` with `M² ≤ N` (equivalently `M ≤ (MN)^{1/3}`), `μ = Mexp M`, `ν = Mexp N`, and
any intervals `I_m ⊆ [0, MN]` (order-connected sets, any type, possibly empty):
`S_I(ϑ) ≤ 15 C^{1/2} (μ+ν)² 2^{μ+ν - γ((μ+ν)/3)/2}`.
Covered fully: the trivial branch `γ* < 1` (Step S1) and the main branch with the Lean large
sieve (`prop1_main`, constant `2A₁^{1/2}(√3+4) < 14.92`). -/
theorem prop1 {C : ℝ} (hC1 : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ = 1) (hC : CarryConst C f) (hF : InF γ 10 f) {M N : ℝ} (hM : 1 ≤ M)
    (hMN : M ≤ N) (hM2 : M ^ 2 ≤ N) (I : ℕ → Set ℝ) (hIc : ∀ m ∈ dyad M, (I m).OrdConnected)
    (hI : ∀ m ∈ dyad M, I m ⊆ Set.Icc 0 (M * N)) (θ : ℝ) :
    SI f M N I θ ≤ 15 * Real.sqrt C * ((Mexp M + Mexp N : ℕ) : ℝ) ^ 2 *
      (2 : ℝ) ^ (((Mexp M + Mexp N : ℕ) : ℝ) - γ (((Mexp M + Mexp N : ℕ) : ℝ) / 3) / 2) := by
  set s := Mexp M + Mexp N with hsdef
  have hsC : 1 ≤ Real.sqrt C := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hC1
  have hP : 0 < (2 : ℝ) ^ ((s : ℝ) - γ ((s : ℝ) / 3) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  by_cases hg : 1 ≤ γ ((s : ℝ) / 3)
  · refine (prop1_main hC1 hmono hf hC hF hM hMN hM2 I hIc hI hg θ).trans ?_
    have := KIlean_le
    gcongr
    linarith
  · push Not at hg
    obtain ⟨-, -, hs2, hMNs, -⟩ := S0 hM hMN hM2
    have hS1 := S1_trivial hf hM (hM.trans hMN) I hI θ
    have hs2R : (2 : ℝ) ≤ s := by exact_mod_cast hs2
    have hexp : (2 : ℝ) ^ s / 2 ≤ (2 : ℝ) ^ ((s : ℝ) - γ ((s : ℝ) / 3) / 2) := by
      calc (2 : ℝ) ^ s / 2 = (2 : ℝ) ^ ((s : ℝ) - 1) := by
            rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2s : (0 : ℝ) < 2 ^ s := by positivity
    calc SI f M N I θ ≤ 9 / 2 * (M * N) := hS1
      _ ≤ 9 / 2 * 2 ^ s := by linarith
      _ ≤ 15 * 1 * 2 ^ 2 * ((2 : ℝ) ^ s / 2) := by linarith
      _ ≤ 15 * Real.sqrt C * (s : ℝ) ^ 2 * (2 : ℝ) ^ ((s : ℝ) - γ ((s : ℝ) / 3) / 2) := by
          gcongr

/-! ## The corollary (type I hypothesis of [MR10, Lemme 1]) -/

/-- The type I sum of the corollary with a choice of `t_m`:
`Σ_{M/2<m≤M} |Σ_{t_m<n≤x/m} f(mn) e(ϑmn)|`. Taking `t_m` to be a maximiser in
`[x/(2m), x/m]` gives the note's `Σ_I(M)`. -/
noncomputable def SigmaI (f : ℕ → ℂ) (x θ M : ℝ) (t : ℕ → ℝ) : ℝ :=
  ∑ m ∈ dyad M, ‖∑ n ∈ Ioc ⌊t m⌋₊ ⌊x / m⌋₊, f (m * n) * ee (θ * (m * n : ℕ))‖

/-- **Corollary** (note Cor. P3, (P3.2)), first form. For `x ≥ 2`, `1 ≤ M ≤ x^{1/3}`,
`μ, ν` attached to `(M, x/M)`, and any `t_m ∈ [x/(2m), x/m]`:
`Σ_I(M) ≤ 15 C^{1/2} (μ+ν)² 2^{μ+ν-γ((μ+ν)/3)/2}`, and `log₂x < μ+ν ≤ log₂x + 2`. -/
theorem cor_first {C : ℝ} (hC1 : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ = 1) (hC : CarryConst C f) (hF : InF γ 10 f) {x : ℝ} (hx : 2 ≤ x)
    (θ : ℝ) {M : ℝ} (hM : 1 ≤ M) (hMx : M ≤ x ^ ((1 : ℝ) / 3)) (t : ℕ → ℝ)
    (ht : ∀ m ∈ dyad M, x / (2 * m) ≤ t m ∧ t m ≤ x / m) :
    SigmaI f x θ M t ≤ 15 * Real.sqrt C * ((Mexp M + Mexp (x / M) : ℕ) : ℝ) ^ 2 *
      (2 : ℝ) ^ (((Mexp M + Mexp (x / M) : ℕ) : ℝ) -
        γ (((Mexp M + Mexp (x / M) : ℕ) : ℝ) / 3) / 2) ∧
      Real.logb 2 x < ((Mexp M + Mexp (x / M) : ℕ) : ℝ) ∧
      ((Mexp M + Mexp (x / M) : ℕ) : ℝ) ≤ Real.logb 2 x + 2 := by
  have hx0 : 0 < x := by linarith
  have hM0 : 0 < M := by linarith
  set N := x / M with hN
  have hMN : M * N = x := by rw [hN]; field_simp
  have hM3 : M ^ 3 ≤ x := by
    have h := pow_le_pow_left₀ hM0.le hMx 3
    rwa [← Real.rpow_natCast (x ^ ((1 : ℝ) / 3)), ← Real.rpow_mul hx0.le,
      show (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h
  have hM2 : M ^ 2 ≤ N := by rw [hN, le_div_iff₀ hM0]; nlinarith
  have hMN' : M ≤ N := by nlinarith
  refine ⟨?_, ?_⟩
  · set I : ℕ → Set ℝ := fun m => Set.Ioc (m * t m) x with hI
    have hIc : ∀ m ∈ dyad M, (I m).OrdConnected := fun m _ => Set.ordConnected_Ioc
    have hIsub : ∀ m ∈ dyad M, I m ⊆ Set.Icc 0 (M * N) := by
      intro m hm y hy
      have hm1 : (0 : ℝ) < m := by exact_mod_cast one_le_of_mem_dyad hM0.le hm
      have ht0 : 0 ≤ t m := le_trans (by positivity) (ht m hm).1
      rw [hMN]
      exact ⟨le_trans (by positivity) hy.1.le, hy.2⟩
    have heq : SigmaI f x θ M t = SI f M N I θ := by
      unfold SigmaI SI Tm
      refine sum_congr rfl (fun m hm => ?_)
      congr 1
      refine sum_congr ?_ (fun _ _ => rfl)
      have hm1 : (0 : ℝ) < m := by exact_mod_cast one_le_of_mem_dyad hM0.le hm
      have ht0 : 0 ≤ t m := le_trans (by positivity) (ht m hm).1
      ext n
      simp only [mem_Ioc, mem_filter, mem_range, hI, Set.mem_Ioc]
      rw [hMN, Nat.floor_lt ht0, Nat.le_floor_iff (by positivity), Nat.lt_succ_iff]
      push_cast
      constructor
      · rintro ⟨h1, h2⟩
        have h3 : (m : ℝ) * n ≤ x := by rwa [le_div_iff₀ hm1, mul_comm] at h2
        refine ⟨Nat.le_floor ?_, by nlinarith, h3⟩
        have : (1 : ℝ) ≤ m := by exact_mod_cast one_le_of_mem_dyad hM0.le hm
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      · rintro ⟨-, h1, h2⟩
        refine ⟨by nlinarith, ?_⟩
        rw [le_div_iff₀ hm1, mul_comm]; exact h2
    rw [heq]
    exact prop1 hC1 hmono hf hC hF hM hMN' hM2 I hIc hIsub θ
  · obtain ⟨a1, a2⟩ := Mexp_spec hM
    obtain ⟨b1, b2⟩ := Mexp_spec (hM.trans hMN')
    have hμ := one_le_Mexp M
    have hν := one_le_Mexp N
    have hlo : (2 : ℝ) ^ (Mexp M + Mexp N - 2) ≤ x := by
      rw [← hMN, show Mexp M + Mexp N - 2 = (Mexp M - 1) + (Mexp N - 1) by omega, pow_add]
      exact mul_le_mul a1 b1 (by positivity) (by linarith)
    have hhi : x < (2 : ℝ) ^ (Mexp M + Mexp N) := by
      rw [← hMN, pow_add]; exact mul_lt_mul'' a2 b2 (by linarith) (by linarith)
    constructor
    · rw [Real.logb_lt_iff_lt_rpow (by norm_num) hx0, Real.rpow_natCast]; exact hhi
    · have := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hx0).2
        (by rw [Real.rpow_natCast]; exact hlo)
      have e : (((Mexp M + Mexp N - 2 : ℕ) : ℝ)) = ((Mexp M + Mexp N : ℕ) : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [e] at this; linarith

/-- **Corollary** (note Cor. P3, (P3.2)), the form feeding [MR10, Lemme 1], constant `4K_I = 60`.
Paper: W0a-P3-full.tex, Corollary `C:cor`. For `C ≥ 1`, non-decreasing `γ`, `f ∈ 𝓕(C, γ)`,
`x ≥ 2`, real `M ≤ x^{1/3}` and any `t_m ∈ [x/(2m), x/m]` (`M/2 < m ≤ M`):
`Σ_I(M) ≤ 60 C^{1/2} (log₂x + 2)² x 2^{-γ(log₂x/3)/2}`. (For `M < 1` the sum is empty.) -/
theorem typeI_bound {C : ℝ} (hC1 : 1 ≤ C) {γ : ℝ → ℝ} (hmono : Monotone γ) {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ = 1) (hC : CarryConst C f) (hF : InF γ 10 f) {x : ℝ} (hx : 2 ≤ x)
    (θ : ℝ) {M : ℝ} (hMx : M ≤ x ^ ((1 : ℝ) / 3)) (t : ℕ → ℝ)
    (ht : ∀ m ∈ dyad M, x / (2 * m) ≤ t m ∧ t m ≤ x / m) :
    SigmaI f x θ M t ≤ 4 * 15 * Real.sqrt C * (Real.logb 2 x + 2) ^ 2 * x *
      (2 : ℝ) ^ (-(γ (Real.logb 2 x / 3) / 2)) := by
  have hx0 : 0 < x := by linarith
  have hR : 0 ≤ 4 * 15 * Real.sqrt C * (Real.logb 2 x + 2) ^ 2 * x *
      (2 : ℝ) ^ (-(γ (Real.logb 2 x / 3) / 2)) := by
    have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(γ (Real.logb 2 x / 3) / 2))
    positivity
  by_cases hM : 1 ≤ M
  swap
  · push Not at hM
    have : dyad M = ∅ := by
      unfold dyad
      apply Finset.Ioc_eq_empty
      have : ⌊M⌋₊ = 0 := Nat.floor_eq_zero.2 hM
      omega
    unfold SigmaI; rw [this, sum_empty]; exact hR
  obtain ⟨h1, h2, h3⟩ := cor_first hC1 hmono hf hC hF hx θ hM hMx t ht
  set s : ℝ := ((Mexp M + Mexp (x / M) : ℕ) : ℝ) with hs
  have hlog0 : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) (by linarith)
  have hs0 : 0 ≤ s := by positivity
  refine h1.trans ?_
  have hpow : (2 : ℝ) ^ (s - γ (s / 3) / 2) = (2 : ℝ) ^ s * (2 : ℝ) ^ (-(γ (s / 3) / 2)) := by
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]
  have h2s : (2 : ℝ) ^ s ≤ 4 * x := by
    calc (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (Real.logb 2 x + 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
      _ = 4 * x := by
          rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx0]
          norm_num; ring
  have hγ : (2 : ℝ) ^ (-(γ (s / 3) / 2)) ≤ (2 : ℝ) ^ (-(γ (Real.logb 2 x / 3) / 2)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have := hmono (show Real.logb 2 x / 3 ≤ s / 3 by linarith)
    linarith
  have hsq : s ^ 2 ≤ (Real.logb 2 x + 2) ^ 2 := pow_le_pow_left₀ hs0 h3 2
  rw [hpow]
  have hA := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(γ (s / 3) / 2))
  have hB := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) s
  calc 15 * Real.sqrt C * s ^ 2 * ((2 : ℝ) ^ s * (2 : ℝ) ^ (-(γ (s / 3) / 2)))
      ≤ 15 * Real.sqrt C * (Real.logb 2 x + 2) ^ 2 *
          ((4 * x) * (2 : ℝ) ^ (-(γ (Real.logb 2 x / 3) / 2))) := by
        gcongr
    _ = _ := by ring

end DigitSums.UstarTypeI

#print axioms DigitSums.UstarTypeI.E3_two_pow
#print axioms DigitSums.UstarTypeI.geom_sum_conn
#print axioms DigitSums.UstarTypeI.fourier_inv
#print axioms DigitSums.UstarTypeI.S0
#print axioms DigitSums.UstarTypeI.S1_trivial
#print axioms DigitSums.UstarTypeI.S2_expand
#print axioms DigitSums.UstarTypeI.decomp
#print axioms DigitSums.UstarTypeI.G1_bound
#print axioms DigitSums.UstarTypeI.cc_parseval
#print axioms DigitSums.UstarTypeI.S6_card
#print axioms DigitSums.UstarTypeI.cp_sq_sum
#print axioms DigitSums.UstarTypeI.csls
#print axioms DigitSums.UstarTypeI.gcd_split
#print axioms DigitSums.UstarTypeI.SpI_bound_params
#print axioms DigitSums.UstarTypeI.KIlean_le
#print axioms DigitSums.UstarTypeI.E_le
#print axioms DigitSums.UstarTypeI.prop1_main
#print axioms DigitSums.UstarTypeI.prop1
#print axioms DigitSums.UstarTypeI.cor_first
#print axioms DigitSums.UstarTypeI.typeI_bound
