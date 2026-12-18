import DigitSums.H4P.HL.E.R13_SWArc1

/-!
# R13.6b-ii (seat r13): the arc approximation at a fixed `X`

Paper: `H4-final-v7.3.tex`, l.288 ("On a major arc `α = a/q₀ + ξ`, by Siegel–Walfisz …
`f̂(α) = g(q₀, a)·1̂(ξ) + O(X' L^{-B})` with `|g| ≤ μ²(q₀)/φ(q₀)`").

At a fixed `X` (no asymptotics), with `ρ = φ(W)/W`, `c = b + P_k(r)`, `α = a/q₀ + β + j`:
* `decomp`: `∑_{N₁<n≤N₂} (ρΛ'(Wn+c) - 1) e(-nα) = G₀ ∑ e(-nβ) + ∑_{u<q₀} e(-ua/q₀) ∑ b_u(n) e(-nβ)`,
  `b_u(n) = 1_{n≡u}(ρΛ'(Wn+c) - 1) - (λ_u - 1)/q₀`, `λ_u = 1_{(Wu+c,q₀)=1} φ(W) q₀/φ(Wq₀)`;
* `G0_le`: `‖G₀‖ ≤ gB W q₀` (the singular factor, `singular_le`);
* `partial_bseq`: the partial sums of `b_u` are `≤ 2E + P + 1` (`E` the error in `ψ(T; Wq₀, v)`
  on `[z, T_max]`, `P` the prime powers);
* `arc_core`: partial summation (`abel_bound`).
-/

open Finset Filter

namespace H4P.HL.E.R13.SWArc

open H4P.SpecHL H4P.HL H4P.HL.E.R13

/-- `λ_u = 1_{(Wu+c, q₀)=1} φ(W) q₀ / φ(W q₀)`. -/
noncomputable def lam (W q₀ c u : ℕ) : ℝ :=
  if Nat.Coprime (W * u + c) q₀ then (Nat.totient W : ℝ) * q₀ / Nat.totient (W * q₀) else 0

/-- `b_u(n) = 1_{n ≡ u}(ρ Λ'(Wn+c) - 1) - (λ_u - 1)/q₀`. -/
noncomputable def bseq (W q₀ c u n : ℕ) : ℝ :=
  (if n % q₀ = u then (Nat.totient W : ℝ) / W * HL2a.vMp (W * n + c) - 1 else 0) -
    (lam W q₀ c u - 1) / q₀

/-- `G₀ = q₀⁻¹ ∑_{u<q₀} e(-ua/q₀)(λ_u - 1)`. -/
noncomputable def G0 (W q₀ c a : ℕ) : ℂ :=
  (1 / (q₀ : ℂ)) * ∑ u ∈ range q₀, e (-((u : ℝ) * a / q₀)) * ((lam W q₀ c u - 1 : ℝ) : ℂ)

theorem phase_split (q₀ a n : ℕ) (hq : 0 < q₀) (β : ℝ) (j : ℤ) :
    e (-((n : ℝ) * ((a : ℝ) / q₀ + β + j))) =
      e (-(((n % q₀ : ℕ) : ℝ) * a / q₀)) * e (-((n : ℝ) * β)) := by
  obtain ⟨D, M, hn, hM⟩ : ∃ D M : ℕ, n = q₀ * D + M ∧ n % q₀ = M :=
    ⟨n / q₀, n % q₀, (Nat.div_add_mod n q₀).symm, rfl⟩
  rw [hM]
  have hq' : (q₀ : ℝ) ≠ 0 := by positivity
  have hnR : (n : ℝ) = q₀ * D + M := by exact_mod_cast hn
  rw [← e_add']
  have h : -((n : ℝ) * ((a : ℝ) / q₀ + β + j)) =
      (-((M : ℝ) * a / q₀) + -((n : ℝ) * β)) + ((-((D : ℤ) * a + n * j) : ℤ) : ℝ) := by
    push_cast
    rw [hnR]
    field_simp
    ring
  rw [h, e_add', e_int_mul, mul_one]

theorem decomp (W q₀ c a N1 N2 : ℕ) (hq : 0 < q₀) (β : ℝ) (j : ℤ) :
    ∑ n ∈ Ioc N1 N2, ((((Nat.totient W : ℝ) / W * HL2a.vMp (W * n + c) - 1 : ℝ)) : ℂ) *
        e (-((n : ℝ) * ((a : ℝ) / q₀ + β + j))) =
      G0 W q₀ c a * ∑ n ∈ Ioc N1 N2, e (-((n : ℝ) * β)) +
        ∑ u ∈ range q₀, e (-((u : ℝ) * a / q₀)) *
          ∑ n ∈ Ioc N1 N2, ((bseq W q₀ c u n : ℝ) : ℂ) * e (-((n : ℝ) * β)) := by
  set ρv : ℕ → ℝ := fun n => (Nat.totient W : ℝ) / W * HL2a.vMp (W * n + c) - 1 with hρv
  have hpt : ∀ n u : ℕ, e (-((u : ℝ) * a / q₀)) * ((bseq W q₀ c u n : ℝ) : ℂ) =
      (if n % q₀ = u then e (-((u : ℝ) * a / q₀)) * ((ρv n : ℝ) : ℂ) else 0) -
        e (-((u : ℝ) * a / q₀)) * (((lam W q₀ c u - 1) / q₀ : ℝ) : ℂ) := by
    intro n u
    unfold bseq
    split_ifs <;> (try simp only [hρv]) <;> push_cast <;> ring
  have hinner : ∀ n : ℕ, ∑ u ∈ range q₀, e (-((u : ℝ) * a / q₀)) * ((bseq W q₀ c u n : ℝ) : ℂ) =
      e (-(((n % q₀ : ℕ) : ℝ) * a / q₀)) * ((ρv n : ℝ) : ℂ) - G0 W q₀ c a := by
    intro n
    rw [sum_congr rfl fun u _ => hpt n u, sum_sub_distrib, Finset.sum_ite_eq,
      if_pos (mem_range.2 (Nat.mod_lt n hq))]
    congr 1
    unfold G0
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    push_cast
    ring
  have h2 : ∑ u ∈ range q₀, e (-((u : ℝ) * a / q₀)) *
        ∑ n ∈ Ioc N1 N2, ((bseq W q₀ c u n : ℝ) : ℂ) * e (-((n : ℝ) * β)) =
      ∑ n ∈ Ioc N1 N2, (∑ u ∈ range q₀, e (-((u : ℝ) * a / q₀)) * ((bseq W q₀ c u n : ℝ) : ℂ)) *
        e (-((n : ℝ) * β)) := by
    simp_rw [mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun n _ => sum_congr rfl fun u _ => by ring
  rw [h2]
  simp_rw [hinner]
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [phase_split q₀ a n hq β j]
  simp only [hρv]
  ring

/-- `|#{N₁ < n ≤ N₁ + t, n ≡ u (q)} - t/q| ≤ 1`. -/
theorem count_class (q u A t : ℕ) (hq : 0 < q) (hu : u < q) :
    |((((Ioc A (A + t)).filter (fun n => n % q = u)).card : ℕ) : ℝ) - (t : ℝ) / q| ≤ 1 := by
  have hf : (Ioc A (A + t)).filter (fun n => n % q = u) =
      (Ioc A (A + t)).filter (fun n => n ≡ u [MOD q]) := by
    refine filter_congr fun n _ => ?_
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hu]
  rw [hf]
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
  have key : ∀ (N : ℕ) (x y : ℚ), (N : ℤ) = max (⌊x⌋ - ⌊y⌋) 0 → x - y = t / q →
      |(N : ℝ) - (t : ℝ) / q| ≤ 1 := by
    intro N x y hN hxy
    have hle : ⌊y⌋ ≤ ⌊x⌋ := Int.floor_mono (by
      have : (0 : ℚ) ≤ t / q := by positivity
      linarith)
    rw [max_eq_left (by omega)] at hN
    have hNQ : (N : ℚ) = ⌊x⌋ - ⌊y⌋ := by exact_mod_cast hN
    have h1 := Int.floor_le x
    have h2 := Int.lt_floor_add_one x
    have h3 := Int.floor_le y
    have h4 := Int.lt_floor_add_one y
    have hQ : |(N : ℚ) - t / q| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have : (N : ℝ) - (t : ℝ) / q = (((N : ℚ) - t / q : ℚ) : ℝ) := by push_cast; ring
    rw [this, ← Rat.cast_abs]
    exact_mod_cast hQ
  exact key _ _ _ (Nat.Ioc_filter_modEq_card A (A + t) hq u) (by push_cast; field_simp; ring)

theorem gB_nonneg (W q₀ : ℕ) : 0 ≤ R13Major.gB W q₀ := by
  unfold R13Major.gB
  split_ifs
  · positivity
  · exact le_rfl

/-- **The singular factor**: `‖G₀‖ ≤ gB W q₀`. -/
theorem G0_le (W q₀ c a : ℕ) (hW : 0 < W) (hq : 0 < q₀) (ha : a < q₀) (hcop : Nat.Coprime a q₀)
    (hcW : Nat.Coprime c W) : ‖G0 W q₀ c a‖ ≤ R13Major.gB W q₀ := by
  rcases Nat.lt_or_ge 1 q₀ with hq1 | hq1
  · -- `q₀ > 1`
    have hqC : (q₀ : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have ha0 : ¬ (q₀ : ℤ) ∣ -(a : ℤ) := by
      rw [Int.dvd_neg]
      intro h
      have h' : q₀ ∣ a := by exact_mod_cast h
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · subst h0
        rw [Nat.coprime_zero_left] at hcop
        omega
      · exact absurd (Nat.le_of_dvd h0 h') (by omega)
    have hgeo : ∑ u ∈ range q₀, e (-((u : ℝ) * a / q₀)) = 0 := by
      have := sum_e_div q₀ hq (-(a : ℤ))
      rw [if_neg ha0] at this
      rw [← this]
      refine sum_congr rfl fun u _ => ?_
      congr 1
      push_cast
      ring
    have hG : G0 W q₀ c a = (((Nat.totient W : ℝ) / (Nat.totient (W * q₀) : ℝ) : ℝ) : ℂ) *
        ∑ u ∈ range q₀, (if Nat.Coprime (W * u + c) q₀ then e (-((u : ℝ) * a / q₀)) else 0) := by
      unfold G0
      have h1 : ∀ u ∈ range q₀, e (-((u : ℝ) * a / q₀)) * ((lam W q₀ c u - 1 : ℝ) : ℂ) =
          (q₀ : ℂ) * ((((Nat.totient W : ℝ) / (Nat.totient (W * q₀) : ℝ) : ℝ) : ℂ) *
            (if Nat.Coprime (W * u + c) q₀ then e (-((u : ℝ) * a / q₀)) else 0)) -
            e (-((u : ℝ) * a / q₀)) := by
        intro u _
        unfold lam
        split_ifs
        · push_cast
          field_simp
        · push_cast
          ring
      rw [sum_congr rfl h1, sum_sub_distrib, hgeo, sub_zero, ← mul_sum, ← mul_assoc,
        one_div_mul_cancel hqC, one_mul]
      exact (mul_sum _ _ _).symm
    rw [hG]
    exact singular_le W q₀ c a hW hq1 hcop hcW
  · -- `q₀ = 1`
    have hq1' : q₀ = 1 := by omega
    subst hq1'
    have ha0 : a = 0 := by omega
    subst ha0
    have hl : lam W 1 c 0 = 1 := by
      unfold lam
      rw [if_pos (Nat.coprime_one_right _), mul_one, Nat.cast_one, mul_one]
      have : (0 : ℝ) < Nat.totient W := by exact_mod_cast Nat.totient_pos.2 hW
      field_simp
    have hG : G0 W 1 c 0 = 0 := by
      unfold G0
      rw [sum_range_one, hl]
      simp
    rw [hG, norm_zero]
    exact gB_nonneg W 1

/-- `Λ'(Wn + c) = 0` for `n > N₁` in a class `u` with `(Wu + c, q₀) > 1`, `q₀ ≤ W N₁ + c`. -/
theorem vMp_noncop (W q₀ c u n N1 : ℕ) (hW : 0 < W) (hq : 0 < q₀) (hn : N1 < n)
    (hnu : n % q₀ = u) (hcop : ¬ Nat.Coprime (W * u + c) q₀) (hqN : q₀ ≤ W * N1 + c) :
    HL2a.vMp (W * n + c) = 0 := by
  unfold HL2a.vMp
  rw [if_neg]
  intro hp
  have hg : Nat.gcd (W * n + c) q₀ = Nat.gcd (W * u + c) q₀ := by
    have hn' : n = u + q₀ * (n / q₀) := by rw [← hnu]; exact (Nat.mod_add_div n q₀).symm
    rw [hn', show W * (u + q₀ * (n / q₀)) + c = (W * u + c) + q₀ * (W * (n / q₀)) by ring]
    exact Nat.gcd_add_mul_left_left q₀ (W * u + c) (W * (n / q₀))
  have hnc : ¬ Nat.Coprime (W * n + c) q₀ := by
    intro h; apply hcop; unfold Nat.Coprime at h ⊢; rw [← hg]; exact h
  have hdvd : W * n + c ∣ q₀ := by
    rcases Nat.coprime_or_dvd_of_prime hp q₀ with h | h
    · exact absurd h hnc
    · exact h
  have h1 := Nat.le_of_dvd hq hdvd
  have h2 : W * N1 < W * n := Nat.mul_lt_mul_of_pos_left hn hW
  omega

theorem vMp_le_vM (m : ℕ) : HL2a.vMp m ≤ vM m := by
  unfold HL2a.vMp
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

/-- **Partial sums of `b_u`.** -/
theorem partial_bseq (W q₀ c u N1 N2 y : ℕ) (hW : 0 < W) (hq : 0 < q₀) (hu : u < q₀)
    (hy1 : N1 ≤ y) (hy2 : y ≤ N2) (hcW : Nat.Coprime c W) (hqN : q₀ ≤ W * N1 + c)
    (z Ebd : ℝ) (hEbd : 0 ≤ Ebd) (hzN : z ≤ ((W * N1 + c : ℕ) : ℝ))
    (hpsi : ∀ v < W * q₀, Nat.Coprime v (W * q₀) → ∀ T : ℕ, z ≤ T → T ≤ W * N2 + c →
      |psi0 (W * q₀) v T - T / (Nat.totient (W * q₀) : ℝ)| ≤ Ebd) :
    |∑ n ∈ Ioc N1 y, bseq W q₀ c u n| ≤
      2 * Ebd + ((Nat.sqrt (W * N2 + c) * Nat.log 2 (W * N2 + c) : ℕ) : ℝ) *
        Real.log (W * N2 + c : ℕ) + 1 := by
  classical
  set ρ : ℝ := (Nat.totient W : ℝ) / W with hρ
  set PPb := ((Nat.sqrt (W * N2 + c) * Nat.log 2 (W * N2 + c) : ℕ) : ℝ) *
    Real.log (W * N2 + c : ℕ) with hPPb
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := by rw [hρ, div_le_one hWR]; exact_mod_cast Nat.totient_le W
  have hPP0 : 0 ≤ PPb := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hqR : (0 : ℝ) < q₀ := by exact_mod_cast hq
  have hsplit : ∑ n ∈ Ioc N1 y, bseq W q₀ c u n =
      (ρ * ∑ n ∈ Ioc N1 y, (if n % q₀ = u then HL2a.vMp (W * n + c) else 0) -
          lam W q₀ c u * ((y : ℝ) - N1) / q₀) -
        ((((Ioc N1 y).filter (fun n => n % q₀ = u)).card : ℕ) - ((y : ℝ) - N1) / q₀) := by
    unfold bseq
    rw [sum_sub_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hy1,
      ← Finset.sum_boole, mul_sum]
    have h1 : ∑ n ∈ Ioc N1 y, (if n % q₀ = u then ρ * HL2a.vMp (W * n + c) - 1 else 0) =
        ∑ n ∈ Ioc N1 y, ρ * (if n % q₀ = u then HL2a.vMp (W * n + c) else 0) -
          ∑ n ∈ Ioc N1 y, (if n % q₀ = u then (1 : ℝ) else 0) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
    rw [h1]
    field_simp
    ring
  have hcount := count_class q₀ u N1 (y - N1) hq hu
  rw [Nat.add_sub_cancel' hy1, Nat.cast_sub hy1] at hcount
  have hmain : |ρ * ∑ n ∈ Ioc N1 y, (if n % q₀ = u then HL2a.vMp (W * n + c) else 0) -
      lam W q₀ c u * ((y : ℝ) - N1) / q₀| ≤ 2 * Ebd + PPb := by
    by_cases hc : Nat.Coprime (W * u + c) q₀
    · set v := (W * u + c) % (W * q₀) with hv
      have hWq : 0 < W * q₀ := Nat.mul_pos hW hq
      have hvlt : v < W * q₀ := Nat.mod_lt _ hWq
      have hcW' : Nat.Coprime (W * u + c) W := (Nat.coprime_mul_left_add_left c W u).2 hcW
      have hcopWq : Nat.Coprime (W * u + c) (W * q₀) := Nat.Coprime.mul_right hcW' hc
      have hvcop : Nat.Coprime v (W * q₀) := by
        unfold Nat.Coprime at hcopWq ⊢
        rw [hv, ← Nat.gcd_rec, Nat.gcd_comm]
        exact hcopWq
      have hφ : (0 : ℝ) < Nat.totient (W * q₀) := by exact_mod_cast Nat.totient_pos.2 hWq
      have hT : W * N1 + c ≤ W * y + c := by have := Nat.mul_le_mul_left W hy1; omega
      have hT1 : W * y + c ≤ W * N2 + c := by have := Nat.mul_le_mul_left W hy2; omega
      have hzT1 : z ≤ ((W * y + c : ℕ) : ℝ) := le_trans hzN (by exact_mod_cast hT)
      have e1 := hpsi v hvlt hvcop (W * y + c) hzT1 hT1
      have e0 := hpsi v hvlt hvcop (W * N1 + c) hzN (le_trans hT hT1)
      have hSV : ∑ n ∈ Ioc N1 y, (if n % q₀ = u then vM (W * n + c) else 0) =
          psi0 (W * q₀) v ((W * y + c : ℕ) : ℝ) - psi0 (W * q₀) v ((W * N1 + c : ℕ) : ℝ) := by
        have := class_sum (fun m => vM m) W q₀ c u N1 y hW hu
        rw [this, psi0_diff _ _ _ _ hT]
      have hSVP : ∑ n ∈ Ioc N1 y, (if n % q₀ = u then vM (W * n + c) else 0) -
          ∑ n ∈ Ioc N1 y, (if n % q₀ = u then HL2a.vMp (W * n + c) else 0) =
          ∑ m ∈ Ioc (W * N1 + c) (W * y + c),
            (if m % (W * q₀) = v then vM m - HL2a.vMp m else 0) := by
        have := class_sum (fun m => vM m - HL2a.vMp m) W q₀ c u N1 y hW hu
        rw [← this, ← sum_sub_distrib]
        refine sum_congr rfl fun n _ => ?_
        split_ifs <;> ring
      have hPP : ∑ m ∈ Ioc (W * N1 + c) (W * y + c),
          (if m % (W * q₀) = v then vM m - HL2a.vMp m else 0) ≤ PPb := by
        apply ppow_diff_le
        intro m hm
        rw [mem_Ioc] at hm
        omega
      have hPPn : 0 ≤ ∑ m ∈ Ioc (W * N1 + c) (W * y + c),
          (if m % (W * q₀) = v then vM m - HL2a.vMp m else 0) := by
        refine sum_nonneg fun m _ => ?_
        split_ifs
        · linarith [vMp_le_vM m]
        · exact le_rfl
      have hlam : lam W q₀ c u * ((y : ℝ) - N1) / q₀ =
          ρ * ((((W * y + c : ℕ) : ℝ) - ((W * N1 + c : ℕ) : ℝ)) / Nat.totient (W * q₀)) := by
        unfold lam
        rw [if_pos hc, hρ]
        push_cast
        field_simp
        ring
      rw [hlam, ← mul_sub, abs_mul, abs_of_nonneg hρ0]
      have hb : |∑ n ∈ Ioc N1 y, (if n % q₀ = u then HL2a.vMp (W * n + c) else 0) -
          (((W * y + c : ℕ) : ℝ) - ((W * N1 + c : ℕ) : ℝ)) / Nat.totient (W * q₀)| ≤
          2 * Ebd + PPb := by
        have hdiv : (((W * y + c : ℕ) : ℝ) - ((W * N1 + c : ℕ) : ℝ)) / Nat.totient (W * q₀) =
            ((W * y + c : ℕ) : ℝ) / Nat.totient (W * q₀) -
              ((W * N1 + c : ℕ) : ℝ) / Nat.totient (W * q₀) := sub_div _ _ _
        rw [hdiv]
        rw [abs_le] at e1 e0 ⊢
        constructor <;> linarith [e1.1, e1.2, e0.1, e0.2]
      calc ρ * |_| ≤ 1 * (2 * Ebd + PPb) := mul_le_mul hρ1 hb (abs_nonneg _) zero_le_one
        _ = 2 * Ebd + PPb := one_mul _
    · have hSP : ∑ n ∈ Ioc N1 y, (if n % q₀ = u then HL2a.vMp (W * n + c) else 0) = 0 := by
        refine sum_eq_zero fun n hn => ?_
        rw [mem_Ioc] at hn
        split_ifs with hnu
        · exact vMp_noncop W q₀ c u n N1 hW hq hn.1 hnu hc hqN
        · rfl
      have hl : lam W q₀ c u = 0 := by unfold lam; rw [if_neg hc]
      rw [hSP, hl]
      simp only [mul_zero, zero_mul, zero_div, sub_zero, abs_zero]
      positivity
  rw [hsplit]
  calc _ ≤ |ρ * ∑ n ∈ Ioc N1 y, (if n % q₀ = u then HL2a.vMp (W * n + c) else 0) -
          lam W q₀ c u * ((y : ℝ) - N1) / q₀| +
        |((((Ioc N1 y).filter (fun n => n % q₀ = u)).card : ℕ) : ℝ) - ((y : ℝ) - N1) / q₀| :=
        abs_sub _ _
    _ ≤ (2 * Ebd + PPb) + 1 := add_le_add hmain hcount
    _ = _ := by ring

/-- **The arc approximation at a fixed `X`** (partial summation). -/
theorem arc_core (W q₀ c a N1 N2 : ℕ) (hW : 0 < W) (hq : 0 < q₀) (ha : a < q₀)
    (hcop : Nat.Coprime a q₀) (hcW : Nat.Coprime c W) (hN : N1 ≤ N2) (hqN : q₀ ≤ W * N1 + c)
    (z Ebd : ℝ) (hEbd : 0 ≤ Ebd) (hzN : z ≤ ((W * N1 + c : ℕ) : ℝ))
    (hpsi : ∀ v < W * q₀, Nat.Coprime v (W * q₀) → ∀ T : ℕ, z ≤ T → T ≤ W * N2 + c →
      |psi0 (W * q₀) v T - T / (Nat.totient (W * q₀) : ℝ)| ≤ Ebd) (α : ℝ) :
    ‖∑ n ∈ Ioc N1 N2, ((((Nat.totient W : ℝ) / W * HL2a.vMp (W * n + c) - 1 : ℝ)) : ℂ) *
        e (-((n : ℝ) * α))‖ ≤
      R13Major.gB W q₀ * ‖∑ n ∈ Ioc N1 N2, e (-((n : ℝ) * (α - a / q₀)))‖ +
        q₀ * ((2 * Ebd + ((Nat.sqrt (W * N2 + c) * Nat.log 2 (W * N2 + c) : ℕ) : ℝ) *
            Real.log (W * N2 + c : ℕ) + 1) +
          ((N2 : ℝ) - N1) * ((2 * Ebd + ((Nat.sqrt (W * N2 + c) * Nat.log 2 (W * N2 + c) : ℕ) : ℝ) *
            Real.log (W * N2 + c : ℕ) + 1) * (2 * Real.pi * distZ (α - a / q₀)))) := by
  set ε := 2 * Ebd + ((Nat.sqrt (W * N2 + c) * Nat.log 2 (W * N2 + c) : ℕ) : ℝ) *
    Real.log (W * N2 + c : ℕ) + 1 with hε
  have hε0 : 0 ≤ ε := by
    have : 0 ≤ ((Nat.sqrt (W * N2 + c) * Nat.log 2 (W * N2 + c) : ℕ) : ℝ) *
        Real.log (W * N2 + c : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
    rw [hε]; linarith
  set θ := α - a / q₀ with hθ
  set j : ℤ := round θ with hj
  set β := θ - j with hβ
  have hα : α = (a : ℝ) / q₀ + β + j := by rw [hβ, hθ]; ring
  have hdist : distZ θ = |β| := rfl
  have hEβ : ∑ n ∈ Ioc N1 N2, e (-((n : ℝ) * θ)) = ∑ n ∈ Ioc N1 N2, e (-((n : ℝ) * β)) := by
    refine sum_congr rfl fun n _ => ?_
    have : -((n : ℝ) * θ) = -((n : ℝ) * β) + ((-((n : ℤ) * j) : ℤ) : ℝ) := by
      rw [hβ]; push_cast; ring
    rw [this, e_add', e_int_mul, mul_one]
  have hL : ∑ n ∈ Ioc N1 N2, ((((Nat.totient W : ℝ) / W * HL2a.vMp (W * n + c) - 1 : ℝ)) : ℂ) *
        e (-((n : ℝ) * α)) =
      ∑ n ∈ Ioc N1 N2, ((((Nat.totient W : ℝ) / W * HL2a.vMp (W * n + c) - 1 : ℝ)) : ℂ) *
        e (-((n : ℝ) * ((a : ℝ) / q₀ + β + j))) := by
    rw [← hα]
  rw [hL, decomp W q₀ c a N1 N2 hq β j, hEβ, hdist]
  have hI : ∀ u ∈ range q₀, ‖∑ n ∈ Ioc N1 N2, ((bseq W q₀ c u n : ℝ) : ℂ) * e (-((n : ℝ) * β))‖ ≤
      ε + ((N2 : ℝ) - N1) * (ε * (2 * Real.pi * |β|)) := by
    intro u hu
    refine abel_bound N1 (fun n => ((bseq W q₀ c u n : ℝ) : ℂ)) (fun n => e (-((n : ℝ) * β))) ε
      (2 * Real.pi * |β|) hε0 N2 hN ?_ (fun n => le_of_eq (norm_e _)) (fun n => phase_step β n)
    intro y hy1 hy2
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    exact partial_bseq W q₀ c u N1 N2 y hW hq (mem_range.1 hu) hy1 hy2 hcW hqN z Ebd hEbd hzN hpsi
  have hS : ‖∑ u ∈ range q₀, e (-((u : ℝ) * a / q₀)) *
      ∑ n ∈ Ioc N1 N2, ((bseq W q₀ c u n : ℝ) : ℂ) * e (-((n : ℝ) * β))‖ ≤
      q₀ * (ε + ((N2 : ℝ) - N1) * (ε * (2 * Real.pi * |β|))) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ u ∈ range q₀, ‖e (-((u : ℝ) * a / q₀)) *
          ∑ n ∈ Ioc N1 N2, ((bseq W q₀ c u n : ℝ) : ℂ) * e (-((n : ℝ) * β))‖
        ≤ ∑ u ∈ range q₀, (ε + ((N2 : ℝ) - N1) * (ε * (2 * Real.pi * |β|))) := by
          refine sum_le_sum fun u hu => ?_
          rw [norm_mul, norm_e, one_mul]
          exact hI u hu
      _ = q₀ * (ε + ((N2 : ℝ) - N1) * (ε * (2 * Real.pi * |β|))) := by
          rw [sum_const, card_range, nsmul_eq_mul]
  have hG := G0_le W q₀ c a hW hq ha hcop hcW
  calc _ ≤ ‖G0 W q₀ c a * ∑ n ∈ Ioc N1 N2, e (-((n : ℝ) * β))‖ +
        ‖∑ u ∈ range q₀, e (-((u : ℝ) * a / q₀)) *
          ∑ n ∈ Ioc N1 N2, ((bseq W q₀ c u n : ℝ) : ℂ) * e (-((n : ℝ) * β))‖ := norm_add_le _ _
    _ ≤ _ := by
        rw [norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right hG (norm_nonneg _)) hS

end H4P.HL.E.R13.SWArc
