import DigitSums.H1.D1220.B3PCFL9

/-!
# D1220 / (b3): Q13198, Stage F: the large-`P` regime in tail form (third bullet of PCF-6)

For `(P, D) = 1` and `J ≤ D`:
`Σ_{a,b<J} ‖Σ_{t<Lc} e((a-b)P t/D)‖ ≤ J Lc + 2 J Σ_{1≤h<J} tailG 1 D Lc (h P)`.
This puts the exponential sums in the exact shape `tailG_sq_sum` (the `ℓ²` bound) consumes.
-/

namespace D1220.B3

open scoped BigOperators Classical
open Finset

theorem tail_pair (Lc P D h : ℕ) (σ : ℝ) (hD : 0 < D) (hPD : Nat.Coprime P D) (hh0 : 0 < h)
    (hhD : h < D) (hσ : σ = h ∨ σ = -h) :
    ‖∑ t ∈ range Lc, ep (σ * (P : ℝ) / D * t)‖ ≤ tailG 1 D Lc (h * P) := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hnd : ¬ (D : ℤ) ∣ 1 * ((h * P : ℕ) : ℤ) := by
    intro hd
    rw [one_mul] at hd
    have hd' : D ∣ h * P := Int.natCast_dvd_natCast.1 hd
    have : D ∣ h := (Nat.Coprime.dvd_of_dvd_mul_right hPD.symm hd')
    have := Nat.le_of_dvd hh0 this
    omega
  unfold tailG
  rw [if_neg hnd]
  have hd1 : d1 (σ * (P : ℝ) / D) = d1 (((1 : ℤ) : ℝ) * ((h * P : ℕ) : ℝ) / D) := by
    rcases hσ with rfl | rfl
    · push_cast; ring_nf
    · have : (-(h : ℝ)) * (P : ℝ) / D = -(((1 : ℤ) : ℝ) * ((h * P : ℕ) : ℝ) / D) := by
        push_cast; ring
      rw [this, d1_neg]
  have hge := d1_ge_inv_of_not_dvd (1 * ((h * P : ℕ) : ℤ)) D (Nat.succ_le_of_lt hD) hnd
  have hge' : 1 / (D : ℝ) ≤ d1 (σ * (P : ℝ) / D) := by
    rw [hd1]; push_cast at hge ⊢; exact hge
  have hpos : 0 < d1 (σ * (P : ℝ) / D) := lt_of_lt_of_le (by positivity) hge'
  have g := geom_sum_ep (σ * (P : ℝ) / D) Lc
  refine le_min g.2 ?_
  rw [← hd1]
  rw [le_div_iff₀ (mul_pos two_pos hpos)]
  linarith [g.1]

theorem sum_below_le (f : ℕ → ℝ) (hf : ∀ h, 0 ≤ f h) (J a : ℕ) (ha : a < J) :
    ∑ b ∈ (range J).filter (· < a), f (a - b) ≤ ∑ h ∈ Ico 1 J, f h := by
  have hinj : Set.InjOn (fun b => a - b) (((range J).filter (· < a) : Finset ℕ) : Set ℕ) := by
    intro x hx y hy h
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx hy
    simp only at h
    omega
  rw [← sum_image hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun h _ _ => hf h)
  intro h hh
  rw [mem_image] at hh
  obtain ⟨b, hb, rfl⟩ := hh
  rw [mem_filter, mem_range] at hb
  rw [mem_Ico]; omega

theorem sum_above_le (f : ℕ → ℝ) (hf : ∀ h, 0 ≤ f h) (J a : ℕ) :
    ∑ b ∈ (range J).filter (a < ·), f (b - a) ≤ ∑ h ∈ Ico 1 J, f h := by
  have hinj : Set.InjOn (fun b => b - a) (((range J).filter (a < ·) : Finset ℕ) : Set ℕ) := by
    intro x hx y hy h
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx hy
    simp only at h
    omega
  rw [← sum_image hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun h _ _ => hf h)
  intro h hh
  rw [mem_image] at hh
  obtain ⟨b, hb, rfl⟩ := hh
  rw [mem_filter, mem_range] at hb
  rw [mem_Ico]; omega

/-- **Large-`P` double sum, tail form.** -/
theorem large_P_double_sum (J Lc P D : ℕ) (hD : 0 < D) (hPD : Nat.Coprime P D) (hJD : J ≤ D) :
    ∑ a ∈ range J, ∑ b ∈ range J, ‖∑ t ∈ range Lc, ep (((a : ℝ) - b) * (P : ℝ) / D * t)‖ ≤
      (J : ℝ) * Lc + 2 * (J : ℝ) * ∑ h ∈ Ico 1 J, tailG 1 D Lc (h * P) := by
  have hper : ∀ a ∈ range J, ∑ b ∈ range J, ‖∑ t ∈ range Lc, ep (((a : ℝ) - b) * (P : ℝ) / D * t)‖ ≤
      (Lc : ℝ) + 2 * ∑ h ∈ Ico 1 J, tailG 1 D Lc (h * P) := by
    intro a ha
    rw [mem_range] at ha
    have hterm : ∀ b ∈ range J, ‖∑ t ∈ range Lc, ep (((a : ℝ) - b) * (P : ℝ) / D * t)‖ ≤
        (if b = a then (Lc : ℝ) else 0) +
        ((if b < a then tailG 1 D Lc ((a - b) * P) else 0) +
         (if a < b then tailG 1 D Lc ((b - a) * P) else 0)) := by
      intro b hb
      rw [mem_range] at hb
      rcases lt_trichotomy b a with h | h | h
      · have hp := tail_pair Lc P D (a - b) ((a : ℝ) - b) hD hPD (by omega) (by omega)
          (Or.inl (by rw [Nat.cast_sub h.le]))
        rw [if_neg h.ne, if_pos h, if_neg (not_lt.2 h.le)]
        linarith
      · subst h
        have e : ∀ t : ℕ, ep (((b : ℝ) - b) * (P : ℝ) / D * t) = 1 := fun t => by simp [ep]
        rw [if_pos rfl, if_neg (lt_irrefl _)]
        have h0 : 0 ≤ tailG 1 D Lc ((b - b) * P) := tailG_nonneg _ _ _ _
        simp [norm_ep]
      · have hp := tail_pair Lc P D (b - a) ((a : ℝ) - b) hD hPD (by omega) (by omega)
          (Or.inr (by rw [Nat.cast_sub h.le]; ring))
        rw [if_neg h.ne', if_neg (not_lt.2 h.le), if_pos h]
        linarith
    refine (sum_le_sum hterm).trans ?_
    have s1 : ∑ b ∈ range J, (if b = a then (Lc : ℝ) else 0) = Lc := by
      rw [sum_ite_eq']; simp [ha]
    have s2 : ∑ b ∈ range J, (if b < a then tailG 1 D Lc ((a - b) * P) else 0) =
        ∑ b ∈ (range J).filter (· < a), tailG 1 D Lc ((a - b) * P) := (sum_filter _ _).symm
    have s3 : ∑ b ∈ range J, (if a < b then tailG 1 D Lc ((b - a) * P) else 0) =
        ∑ b ∈ (range J).filter (a < ·), tailG 1 D Lc ((b - a) * P) := (sum_filter _ _).symm
    rw [sum_add_distrib, sum_add_distrib, s1, s2, s3]
    have h1 := sum_below_le (fun h => tailG 1 D Lc (h * P)) (fun h => tailG_nonneg _ _ _ _) J a ha
    have h2 := sum_above_le (fun h => tailG 1 D Lc (h * P)) (fun h => tailG_nonneg _ _ _ _) J a
    linarith
  refine (sum_le_sum hper).trans ?_
  simp only [sum_const, card_range, nsmul_eq_mul]
  have : (J : ℝ) * ((Lc : ℝ) + 2 * ∑ h ∈ Ico 1 J, tailG 1 D Lc (h * P)) =
      (J : ℝ) * Lc + 2 * (J : ℝ) * ∑ h ∈ Ico 1 J, tailG 1 D Lc (h * P) := by ring
  linarith

/-- **Per-triple near count, large-`P` regime, in `m`-terms and tail form.**
For `J ≤ b^(j-1-l)`:
`#near ≤ (π²/(4J)) ((b^(n-2l)/(u'q) + 1) + 2 Σ_{1≤h<J} tailG 1 D' L (h u' q))`,
`D' = b^(j-1-l)`, `L = b^(n-2l)/(u'q) + 1`. -/
theorem near_m_large (b n l top rz r0 j u q a g u' J : ℕ) (δ : ℝ) (hb : 0 < b) (hl : 2 * l ≤ n)
    (hj : l + 1 ≤ j) (hq : 0 < q) (hu0 : 0 < u) (hu : u = g * u') (hg : g ∣ b ^ l) (hg0 : 0 < g)
    (hu'b : Nat.Coprime u' b) (huq : Nat.Coprime u q) (hqb : Nat.Coprime q b)
    (hJ : 1 ≤ J) (hη : (r0 : ℝ) * b * δ ≤ 1 / (2 * (J : ℝ))) (L R : ℕ)
    (hJD : J ≤ b ^ (j - 1 - l)) :
    ((((Finset.Ico L R).filter (fun m : ℕ =>
        (m / b ^ (n - l) = top ∧ m % b ^ l = rz) ∧ ¬ FarJ b r0 j δ m ∧ u ∣ m ∧ m % q = a % q)).card : ℕ) : ℝ) ≤
      Real.pi ^ 2 / (4 * (J : ℝ)) *
        (((b ^ (n - 2 * l) / (u' * q) + 1 : ℕ) : ℝ) +
          2 * ∑ h ∈ Ico 1 J, tailG 1 (b ^ (j - 1 - l)) (b ^ (n - 2 * l) / (u' * q) + 1) (h * (u' * q))) := by
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  refine (near_m_count b n l top rz r0 j u q a g u' J δ hb hl hj hq hu0 hu hg hg0 hu'b huq hqb hJ hη L R).trans ?_
  have hPD : Nat.Coprime (u' * q) (b ^ (j - 1 - l)) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_mul_iff_left).2 ⟨hu'b, hqb⟩)
  have h := large_P_double_sum J (b ^ (n - 2 * l) / (u' * q) + 1) (u' * q) (b ^ (j - 1 - l))
    (pow_pos hb _) hPD hJD
  push_cast at h ⊢
  have hpi : 0 ≤ Real.pi ^ 2 / (4 * (J : ℝ) ^ 2) := by positivity
  refine (mul_le_mul_of_nonneg_left h hpi).trans (le_of_eq ?_)
  field_simp

end D1220.B3
