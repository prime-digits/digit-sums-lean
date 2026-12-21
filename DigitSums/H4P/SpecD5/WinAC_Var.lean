import DigitSums.H4P.SpecD5.WinAC_Diff

/-!
# H4P.SpecD5.WinAC_Var — `prop:appJ-var` (Paper 4 v8, App. L, l.1532–1545)

With `ψ = g_L` (or any unimodular `ψ` on `ℤ/nℤ`), `F_D(w) = ψ(w+D)ψ̄(w)` (`Fd`),
`Γ(c,κ) = E_{t∈J} F_{D₀+ρt}(c+κt)` (`Gam`), `K = {B + g₁j : j < m}`, `n = g₁m`. Main result
`appJ_var`. No `sorry`.
-/

open Finset

namespace H4P.SpecD5.WinAC

open H4P.SpecD5.WinAC.Fourier

/-- Solutions of `N ∣ r t - c` in an interval of `J` consecutive integers: at most
`J gcd(r,N)/N + 1`. -/
lemma count_interval (N : ℕ) (hN : 0 < N) (r c a : ℤ) (J : ℕ) :
    (((Ico a (a + J)).filter (fun t => (N : ℤ) ∣ r * t - c)).card : ℝ) ≤
      (J : ℝ) * (Int.gcd r N : ℝ) / N + 1 := by
  set g : ℕ := Int.gcd r N with hg
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hgpos : 0 < g := Int.gcd_pos_of_ne_zero_right r hNz
  obtain ⟨m, hm⟩ : (g : ℤ) ∣ (N : ℤ) := Int.gcd_dvd_right _ _
  obtain ⟨r', hr'⟩ : (g : ℤ) ∣ r := Int.gcd_dvd_left _ _
  have hgz : (0 : ℤ) < g := by exact_mod_cast hgpos
  have hmpos : 0 < m := by
    have : (0 : ℤ) < N := by exact_mod_cast hN
    rw [hm] at this; exact pos_of_mul_pos_right this hgz.le
  have hcop : Int.gcd m r' = 1 := by
    have h1 := Int.gcd_div_gcd_div_gcd (i := r) (j := (N : ℤ)) hgpos
    have e1 : r / (Int.gcd r N : ℤ) = r' := by rw [← hg, hr', Int.mul_ediv_cancel_left _ hgz.ne']
    have e2 : (N : ℤ) / (Int.gcd r N : ℤ) = m := by rw [← hg, hm, Int.mul_ediv_cancel_left _ hgz.ne']
    rw [e1, e2] at h1
    rw [Int.gcd_comm]; exact h1
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · subst hJ; simp
  have hJz : (1 : ℤ) ≤ J := by exact_mod_cast hJ
  have hcard : ((Ico a (a + J)).filter (fun t => (N : ℤ) ∣ r * t - c)).card ≤
      (Ico (0 : ℤ) ((J - 1) / m + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun t : ℤ => (t - a) / m)
    · intro t ht
      have ht' := Finset.mem_filter.1 ht
      have hr := Finset.mem_Ico.1 ht'.1
      simp only [Finset.coe_Ico, Set.mem_Ico]
      refine ⟨Int.ediv_nonneg (by linarith) hmpos.le, ?_⟩
      have : (t - a) / m ≤ (J - 1) / m := Int.ediv_le_ediv hmpos (by linarith)
      linarith
    · intro t1 ht1 t2 ht2 heq
      have a1 := Finset.mem_filter.1 ht1
      have a2 := Finset.mem_filter.1 ht2
      have hdiff : (N : ℤ) ∣ r * (t1 - t2) := by
        have := dvd_sub a1.2 a2.2
        have e : r * t1 - c - (r * t2 - c) = r * (t1 - t2) := by ring
        rwa [e] at this
      have hmd : m ∣ t1 - t2 := by
        rw [hm, hr'] at hdiff
        have : (g : ℤ) * m ∣ (g : ℤ) * (r' * (t1 - t2)) := by
          have e : (g : ℤ) * r' * (t1 - t2) = (g : ℤ) * (r' * (t1 - t2)) := by ring
          rwa [e] at hdiff
        have h3 : m ∣ r' * (t1 - t2) := (mul_dvd_mul_iff_left hgz.ne').1 this
        exact Int.dvd_of_dvd_mul_right_of_gcd_one h3 hcop
      have hmd' : m ∣ (t1 - a) - (t2 - a) := by
        have e : (t1 - a) - (t2 - a) = t1 - t2 := by ring
        rw [e]; exact hmd
      have hmod : (t1 - a) % m = (t2 - a) % m :=
        Int.ModEq.eq (Int.ModEq.symm ((Int.modEq_iff_dvd).2 hmd'))
      have q1 := Int.mul_ediv_add_emod (t1 - a) m
      have q2 := Int.mul_ediv_add_emod (t2 - a) m
      simp only at heq
      rw [heq, hmod] at q1
      linarith
  have hc2 : ((Ico (0 : ℤ) ((J - 1) / m + 1)).card : ℝ) ≤ (J : ℝ) * g / N + 1 := by
    simp only [Int.card_Ico, sub_zero]
    have hq0 : 0 ≤ ((J : ℤ) - 1) / m := Int.ediv_nonneg (by linarith) hmpos.le
    have ht : ((((J : ℤ) - 1) / m + 1).toNat : ℤ) = ((J : ℤ) - 1) / m + 1 :=
      Int.toNat_of_nonneg (by linarith)
    have htr : ((((J : ℤ) - 1) / m + 1).toNat : ℝ) = ((((J : ℤ) - 1) / m : ℤ) : ℝ) + 1 := by
      have := congrArg (fun z : ℤ => (z : ℝ)) ht
      simp only [Int.cast_natCast] at this
      rw [this]; push_cast; ring
    rw [htr]
    have hmul : ((J : ℤ) - 1) / m * m ≤ (J : ℤ) - 1 := Int.ediv_mul_le _ hmpos.ne'
    have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
    have hNr : (N : ℝ) = g * m := by
      have : ((N : ℤ) : ℝ) = ((g * m : ℤ) : ℝ) := by rw [hm]
      push_cast at this; exact this
    have hgr : (0 : ℝ) < g := by exact_mod_cast hgpos
    have hq : ((((J : ℤ) - 1) / m : ℤ) : ℝ) ≤ ((J : ℝ) - 1) / m := by
      rw [le_div_iff₀ hmr]
      have : ((((J : ℤ) - 1) / m * m : ℤ) : ℝ) ≤ (((J : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast hmul
      push_cast at this; linarith
    have : ((J : ℝ) - 1) / m ≤ (J : ℝ) * g / N := by
      rw [hNr, div_le_div_iff₀ hmr (by positivity)]
      nlinarith
    linarith
  calc (((Ico a (a + J)).filter (fun t => (N : ℤ) ∣ r * t - c)).card : ℝ)
      ≤ ((Ico (0 : ℤ) ((J - 1) / m + 1)).card : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := hc2

variable {n : ℕ} [NeZero n]

lemma npos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)

lemma eZMod_eq_one (a : ZMod n) (h : eZMod a = 1) : a = 0 := by
  by_contra ha
  have hs := sum_eZMod_mul (npos (n := n)) a
  rw [if_neg ha] at hs
  have hall : ∀ x : ZMod n, eZMod (a * x) = 1 := by
    intro x
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [eZMod_nsmul npos, h, one_pow]
  simp only [hall, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hs
  exact (Nat.cast_ne_zero.2 (NeZero.ne n)) hs

lemma sum_zmod_val {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ s : ZMod n, f s.val = ∑ v ∈ range n, f v := by
  refine Finset.sum_nbij (fun x : ZMod n => x.val) ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_range.mpr x.val_lt
  · intro x1 _ x2 _ heq; exact (ZMod.val_injective n) heq
  · intro k hk
    refine ⟨(k : ZMod n), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩
  · intro x _; rfl

/-- Parseval for an inverse transform: `(1/n) ∑_c |∑_s β(s) e(sc/n)|² = ∑_s |β(s)|²`. -/
lemma parseval_inv (β : ZMod n → ℂ) :
    (1 / (n : ℝ)) * ∑ c : ZMod n, ‖∑ s : ZMod n, β s * eZMod (s * c)‖ ^ 2 =
      ∑ s : ZMod n, ‖β s‖ ^ 2 := by
  have hB := npos (n := n)
  have hBne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  set f : ZMod n → ℂ := fun c => ∑ s : ZMod n, β s * eZMod (s * c)
  have hhat : ∀ r, psiHat f r = β r := by
    intro r
    unfold psiHat f
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc (1 / (n : ℂ)) * ∑ s : ZMod n, ∑ x : ZMod n, β s * eZMod (s * x) * star (eZMod (r * x))
        = (1 / (n : ℂ)) * ∑ s : ZMod n, β s * ∑ x : ZMod n, eZMod ((s - r) * x) := by
          congr 1; apply Finset.sum_congr rfl; intro s _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
          have he : eZMod (s * x) * star (eZMod (r * x)) = eZMod ((s - r) * x) := by
            rw [← eZMod_sub hB]; congr 1; ring
          rw [mul_assoc, he]
      _ = β r := by
          simp_rw [sum_eZMod_mul hB, sub_eq_zero, mul_ite, mul_zero]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          field_simp [hBne]
  rw [← parseval_zmod hB f]
  simp_rw [hhat]

/-- `∑_{v < g m} gcd(v, m) ≤ g m τ(m)`. -/
lemma sum_gcd_range (g m : ℕ) (hm : 0 < m) :
    ∑ v ∈ range (g * m), Nat.gcd v m ≤ g * m * m.divisors.card := by
  classical
  have hpt : ∀ v : ℕ, Nat.gcd v m ≤ ∑ d ∈ m.divisors, if d ∣ v then d else 0 := by
    intro v
    have hmem : Nat.gcd v m ∈ m.divisors := Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right _ _, hm.ne'⟩
    have := Finset.single_le_sum (s := m.divisors) (f := fun d : ℕ => if d ∣ v then d else 0)
      (fun _ _ => Nat.zero_le _) hmem
    simpa [Nat.gcd_dvd_left] using this
  calc ∑ v ∈ range (g * m), Nat.gcd v m
      ≤ ∑ v ∈ range (g * m), ∑ d ∈ m.divisors, (if d ∣ v then d else 0) :=
        Finset.sum_le_sum (fun v _ => hpt v)
    _ = ∑ d ∈ m.divisors, ∑ v ∈ range (g * m), (if d ∣ v then d else 0) := Finset.sum_comm
    _ = ∑ d ∈ m.divisors, d * ((range (g * m)).filter (fun v => d ∣ v)).card := by
        apply Finset.sum_congr rfl; intro d _
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ d ∈ m.divisors, d * (g * m / d) := by
        apply Finset.sum_le_sum; intro d hd
        apply Nat.mul_le_mul_left
        have hdpos := Nat.pos_of_mem_divisors hd
        have h1 : ((range (g * m)).filter (fun v => d ∣ v)).card ≤ (range (g * m / d)).card := by
          apply Finset.card_le_card_of_injOn (fun v => v / d)
          · intro v hv
            have hv' := Finset.mem_filter.1 hv
            simp only [Finset.coe_range, Set.mem_Iio]
            exact Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mem_divisors hd) g)
              (Finset.mem_range.1 hv'.1)
          · intro v1 hv1 v2 hv2 heq
            have a1 := (Finset.mem_filter.1 hv1).2
            have a2 := (Finset.mem_filter.1 hv2).2
            simp only at heq
            rw [← Nat.div_mul_cancel a1, ← Nat.div_mul_cancel a2, heq]
        simpa using h1
    _ = ∑ _d ∈ m.divisors, g * m := by
        apply Finset.sum_congr rfl; intro d hd
        exact Nat.mul_div_cancel' (Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mem_divisors hd) g)
    _ = g * m * m.divisors.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma geom_norm_le (z : ℂ) (m : ℕ) (hz : z ^ m = 1) :
    ‖∑ j ∈ range m, z ^ j‖ ≤ if z = 1 then (m : ℝ) else 0 := by
  by_cases h1 : z = 1
  · subst h1; simp
  · rw [if_neg h1, geom_sum_eq h1, hz, sub_self, zero_div, norm_zero]

lemma sq_norm_eq_re (S : ℂ) : ‖S‖ ^ 2 = (S * star S).re := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Symmetrisation: `∑∑ 1[c(t,t')] (a_t + a_t')/2 = ∑_t a_t #{t' : c(t,t')}` for symmetric `c`. -/
lemma symm_sum (T : Finset ℤ) (c : ℤ → ℤ → Prop) [DecidableRel c] (hc : ∀ t t', c t t' ↔ c t' t)
    (a : ℤ → ℝ) :
    ∑ t ∈ T, ∑ t' ∈ T, (if c t t' then (a t + a t') / 2 else 0) =
      ∑ t ∈ T, a t * ((T.filter (fun t' => c t t')).card : ℝ) := by
  have h1 : ∑ t ∈ T, ∑ t' ∈ T, (if c t t' then a t' else 0) =
      ∑ t ∈ T, ∑ t' ∈ T, (if c t t' then a t else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro t _
    apply Finset.sum_congr rfl; intro t' _
    by_cases h : c t t'
    · rw [if_pos h, if_pos ((hc t t').1 h)]
    · rw [if_neg h, if_neg (fun h' => h ((hc t t').2 h'))]
  have h2 : ∀ t ∈ T, ∑ t' ∈ T, (if c t t' then (a t + a t') / 2 else 0) =
      (∑ t' ∈ T, (if c t t' then a t else 0)) / 2 + (∑ t' ∈ T, (if c t t' then a t' else 0)) / 2 := by
    intro t _
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro t' _
    split_ifs <;> ring
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, h1]
  rw [← add_div, ← two_mul, mul_div_cancel_left₀ _ (two_ne_zero)]
  apply Finset.sum_congr rfl; intro t _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Step (κ-average)** of `prop:appJ-var`: with `n = g₁m`, averaging `κ = B + g₁j` over
`j < m` (the `B` phase is absorbed into `x`):
`∑_{j<m} |∑_{t∈J} x_t e(s g₁ j t/n)|² ≤ m ∑_t |x_t|² (|J| gcd(s,m)/m + 1)`. -/
lemma kappa_avg (g₁ m : ℕ) (hn : n = g₁ * m) (hm : 0 < m) (s : ZMod n) (t0 : ℤ) (J : ℕ)
    (x : ℤ → ℂ) :
    ∑ j ∈ range m, ‖∑ t ∈ Ico t0 (t0 + J),
        x t * eZMod (s * (g₁ : ZMod n) * (j : ZMod n) * (t : ZMod n))‖ ^ 2 ≤
      m * ∑ t ∈ Ico t0 (t0 + J), ‖x t‖ ^ 2 *
        ((J : ℝ) * (Int.gcd (s.val : ℤ) m : ℝ) / m + 1) := by
  classical
  have hB := npos (n := n)
  set T := Ico t0 (t0 + J)
  set z : ℤ → ℤ → ℂ := fun t t' => eZMod (s * (g₁ : ZMod n) * ((t : ZMod n) - (t' : ZMod n)))
  set cond : ℤ → ℤ → Prop := fun t t' => (m : ℤ) ∣ (s.val : ℤ) * t' - (s.val : ℤ) * t
  have hω : ∀ t t' : ℤ, ∀ j : ℕ, eZMod (s * (g₁ : ZMod n) * (j : ZMod n) * (t : ZMod n)) *
      star (eZMod (s * (g₁ : ZMod n) * (j : ZMod n) * (t' : ZMod n))) = (z t t') ^ j := by
    intro t t' j
    rw [← eZMod_sub hB, ← eZMod_nsmul hB]
    congr 1; ring
  have hzm : ∀ t t', (z t t') ^ m = 1 := by
    intro t t'
    simp only [z]
    rw [← eZMod_nsmul hB]
    have : s * (g₁ : ZMod n) * ((t : ZMod n) - (t' : ZMod n)) * (m : ZMod n) = 0 := by
      have hc : ((g₁ : ZMod n) * (m : ZMod n)) = 0 := by
        rw [← Nat.cast_mul, ← hn, ZMod.natCast_self]
      linear_combination (s * ((t : ZMod n) - (t' : ZMod n))) * hc
    rw [this, eZMod_zero]
  have hcz : ∀ t t', z t t' = 1 → cond t t' := by
    intro t t' h
    have h0 := eZMod_eq_one _ h
    have h1 : (((s.val : ℤ) * g₁ * (t - t') : ℤ) : ZMod n) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]; exact h0
    have h1' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 h1
    have h1 : ((g₁ * m : ℕ) : ℤ) ∣ (s.val : ℤ) * g₁ * (t - t') := by rw [← hn]; exact h1'
    have hg0 : (0 : ℤ) < g₁ := by
      have : 0 < g₁ := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_mul] at hn; exact hB.ne' hn)
      exact_mod_cast this
    have h2 : (g₁ : ℤ) * m ∣ (g₁ : ℤ) * ((s.val : ℤ) * (t - t')) := by
      push_cast at h1
      have e : (s.val : ℤ) * g₁ * (t - t') = (g₁ : ℤ) * ((s.val : ℤ) * (t - t')) := by ring
      rwa [e] at h1
    have h3 := (mul_dvd_mul_iff_left hg0.ne').1 h2
    simp only [cond]
    have e : (s.val : ℤ) * t' - (s.val : ℤ) * t = -((s.val : ℤ) * (t - t')) := by ring
    rw [e]; exact (dvd_neg).2 h3
  have hsymm : ∀ t t', cond t t' ↔ cond t' t := by
    intro t t'
    simp only [cond]
    rw [← dvd_neg]; ring_nf
  -- expand
  have hexp : ∑ j ∈ range m, (∑ t ∈ T, x t * eZMod (s * (g₁ : ZMod n) * (j : ZMod n) * (t : ZMod n))) *
      star (∑ t ∈ T, x t * eZMod (s * (g₁ : ZMod n) * (j : ZMod n) * (t : ZMod n))) =
      ∑ t ∈ T, ∑ t' ∈ T, x t * star (x t') * ∑ j ∈ range m, (z t t') ^ j := by
    simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro t _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro t' _
    apply Finset.sum_congr rfl; intro j _
    rw [← hω t t' j, star_mul]; ring
  have hre : ∑ j ∈ range m, ‖∑ t ∈ T,
      x t * eZMod (s * (g₁ : ZMod n) * (j : ZMod n) * (t : ZMod n))‖ ^ 2 ≤
      ‖∑ t ∈ T, ∑ t' ∈ T, x t * star (x t') * ∑ j ∈ range m, (z t t') ^ j‖ := by
    rw [← hexp]
    simp_rw [sq_norm_eq_re]
    rw [← Complex.re_sum]
    exact Complex.re_le_norm _
  refine le_trans hre ?_
  have hnorm : ‖∑ t ∈ T, ∑ t' ∈ T, x t * star (x t') * ∑ j ∈ range m, (z t t') ^ j‖ ≤
      ∑ t ∈ T, ∑ t' ∈ T, (if cond t t' then (m : ℝ) * ((‖x t‖ ^ 2 + ‖x t'‖ ^ 2) / 2) else 0) := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun t _ => ?_))
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun t' _ => ?_))
    rw [norm_mul, norm_mul, norm_star]
    have hg := geom_norm_le (z t t') m (hzm t t')
    have ham : ‖x t‖ * ‖x t'‖ ≤ (‖x t‖ ^ 2 + ‖x t'‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖x t‖ - ‖x t'‖)]
    by_cases hz : z t t' = 1
    · rw [if_pos hz] at hg
      rw [if_pos (hcz t t' hz)]
      have : ‖x t‖ * ‖x t'‖ * ‖∑ j ∈ range m, z t t' ^ j‖ ≤ ‖x t‖ * ‖x t'‖ * m :=
        mul_le_mul_of_nonneg_left hg (by positivity)
      nlinarith [norm_nonneg (x t), norm_nonneg (x t'), (show (0 : ℝ) ≤ m by positivity)]
    · rw [if_neg hz] at hg
      have h0 : ‖∑ j ∈ range m, z t t' ^ j‖ = 0 := le_antisymm hg (norm_nonneg _)
      rw [h0, mul_zero]
      split_ifs <;> positivity
  refine le_trans hnorm ?_
  have hsplit : ∀ t ∈ T, ∑ t' ∈ T, (if cond t t' then (m : ℝ) * ((‖x t‖ ^ 2 + ‖x t'‖ ^ 2) / 2) else 0)
      = (m : ℝ) * ∑ t' ∈ T, (if cond t t' then (‖x t‖ ^ 2 + ‖x t'‖ ^ 2) / 2 else 0) := by
    intro t _; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t' _; split_ifs <;> ring
  rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum,
    symm_sum T cond hsymm (fun t => ‖x t‖ ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum; intro t _
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact count_interval m hm (s.val : ℤ) ((s.val : ℤ) * t) t0 J

/-- `F_D(w) = ψ(w + D) \overline{ψ(w)}`; its transform is `Phi ψ D` (definitionally). -/
noncomputable def Fd (ψ : ZMod n → ℂ) (D w : ZMod n) : ℂ := ψ (w + D) * star (ψ w)

/-- `Γ(c, κ) = E_{t∈J} F_{D₀+ρt}((c + κt) mod n)`, `J = [t₀, t₀ + |J|)`. -/
noncomputable def Gam (ψ : ZMod n → ℂ) (D0 : ZMod n) (ρ t0 : ℤ) (J : ℕ) (c κ : ZMod n) : ℂ :=
  (1 / (J : ℂ)) * ∑ t ∈ Ico t0 (t0 + J), Fd ψ (D0 + (ρ : ZMod n) * (t : ZMod n)) (c + κ * (t : ZMod n))

lemma Fd_inv (ψ : ZMod n → ℂ) (D w : ZMod n) :
    Fd ψ D w = ∑ s : ZMod n, Phi ψ D s * eZMod (s * w) :=
  (fourier_inversion_zmod npos (Fd ψ D) w).symm

/-- **Step (t-average)**: `E_{t∈J} |F̂_{D₀+ρt}(s)|² ≤ (gcd(ρ,n) + n/|J|) M` when `|ĝ|² ≤ M`. -/
lemma t_avg (ψ : ZMod n → ℂ) (hψ : ∀ y, ‖ψ y‖ = 1) (D0 : ZMod n) (ρ t0 : ℤ) (J : ℕ) (hJ : 0 < J)
    (s : ZMod n) (M : ℝ) (hM : ∀ r : ZMod n, ‖psiHat ψ r‖ ^ 2 ≤ M) :
    (1 / (J : ℝ)) * ∑ t ∈ Ico t0 (t0 + J), ‖Phi ψ (D0 + (ρ : ZMod n) * (t : ZMod n)) s‖ ^ 2 ≤
      ((Int.gcd ρ n : ℝ) + n / J) * M := by
  classical
  have hB := npos (n := n)
  have hBr : (0 : ℝ) < n := by exact_mod_cast hB
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  set f : ZMod n → ℝ := fun D => ‖Phi ψ D s‖ ^ 2
  have hfib : ∑ t ∈ Ico t0 (t0 + J), f (D0 + (ρ : ZMod n) * (t : ZMod n)) ≤
      ((J : ℝ) * (Int.gcd ρ n : ℝ) / n + 1) * ∑ D : ZMod n, f D := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
      (g := fun t : ℤ => D0 + (ρ : ZMod n) * (t : ZMod n)) (fun _ _ => Finset.mem_univ _),
      Finset.mul_sum]
    apply Finset.sum_le_sum; intro D _
    have hc : ∑ t ∈ (Ico t0 (t0 + (J : ℤ))).filter
          (fun t : ℤ => D0 + (ρ : ZMod n) * (t : ZMod n) = D),
        f (D0 + (ρ : ZMod n) * (t : ZMod n)) =
        ((Ico t0 (t0 + (J : ℤ))).filter (fun t : ℤ => D0 + (ρ : ZMod n) * (t : ZMod n) = D)).card
          * f D := by
      rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.1 ht).2]), Finset.sum_const,
        nsmul_eq_mul]
    rw [hc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    refine le_trans ?_ (count_interval n hB ρ ((D.val : ℤ) - D0.val) t0 J)
    have hsub : (Ico t0 (t0 + (J : ℤ))).filter (fun t : ℤ => D0 + (ρ : ZMod n) * (t : ZMod n) = D) ⊆
        (Ico t0 (t0 + (J : ℤ))).filter (fun t : ℤ => (n : ℤ) ∣ ρ * t - ((D.val : ℤ) - D0.val)) := by
      intro t ht
      have ht' := Finset.mem_filter.1 ht
      refine Finset.mem_filter.2 ⟨ht'.1, ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← ht'.2]; ring
    exact_mod_cast Finset.card_le_card hsub
  have hpb := lem_allbase_phi_parseval_bound hB ψ hψ s M hM
  have hsumD : ∑ D : ZMod n, f D ≤ n * M := by
    have := mul_le_mul_of_nonneg_left hpb hBr.le
    rw [← mul_assoc, mul_one_div_cancel hBr.ne', one_mul] at this
    exact this
  have hM0 : 0 ≤ M := le_trans (sq_nonneg _) (hM 0)
  calc (1 / (J : ℝ)) * ∑ t ∈ Ico t0 (t0 + J), f (D0 + (ρ : ZMod n) * (t : ZMod n))
      ≤ (1 / (J : ℝ)) * (((J : ℝ) * (Int.gcd ρ n : ℝ) / n + 1) * (n * M)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_trans hfib (mul_le_mul_of_nonneg_left hsumD (by positivity))
    _ = ((Int.gcd ρ n : ℝ) + n / J) * M := by
        field_simp

/-- `β_κ(s) = E_{t∈J} \widehat{F_{D₀+ρt}}(s) e(sκt/n)`, the `c`-Fourier coefficient of `Γ(·, κ)`. -/
noncomputable def betaK (ψ : ZMod n → ℂ) (D0 : ZMod n) (ρ t0 : ℤ) (J : ℕ) (κ s : ZMod n) : ℂ :=
  (1 / (J : ℂ)) * ∑ t ∈ Ico t0 (t0 + J),
    Phi ψ (D0 + (ρ : ZMod n) * (t : ZMod n)) s * eZMod (s * κ * (t : ZMod n))

lemma Gam_eq (ψ : ZMod n → ℂ) (D0 : ZMod n) (ρ t0 : ℤ) (J : ℕ) (c κ : ZMod n) :
    Gam ψ D0 ρ t0 J c κ = ∑ s : ZMod n, betaK ψ D0 ρ t0 J κ s * eZMod (s * c) := by
  have hB := npos (n := n)
  rw [Gam]
  simp_rw [Fd_inv]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s _
  rw [betaK, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro t _
  rw [mul_add, eZMod_add hB]; ring

/-- Per-frequency bound: `E_{κ∈K} |β_κ(s)|² ≤ (gcd(s,m)/m + 1/|J|) E_{t∈J} |F̂_{D₀+ρt}(s)|²`. -/
lemma step_s (ψ : ZMod n → ℂ) (g₁ m : ℕ) (hn : n = g₁ * m) (hm : 0 < m)
    (B D0 : ZMod n) (ρ t0 : ℤ) (J : ℕ) (hJ : 0 < J) (s : ZMod n) :
    (1 / (m : ℝ)) * ∑ j ∈ range m, ‖betaK ψ D0 ρ t0 J (B + (g₁ : ZMod n) * (j : ZMod n)) s‖ ^ 2 ≤
      ((Int.gcd (s.val : ℤ) m : ℝ) / m + 1 / J) *
        ((1 / (J : ℝ)) * ∑ t ∈ Ico t0 (t0 + J), ‖Phi ψ (D0 + (ρ : ZMod n) * (t : ZMod n)) s‖ ^ 2) := by
  have hB := npos (n := n)
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hka := kappa_avg g₁ m hn hm s t0 J
    (fun t => Phi ψ (D0 + (ρ : ZMod n) * (t : ZMod n)) s * eZMod (s * B * (t : ZMod n)))
  have hxn : ∀ t : ℤ, ‖Phi ψ (D0 + (ρ : ZMod n) * (t : ZMod n)) s * eZMod (s * B * (t : ZMod n))‖ =
      ‖Phi ψ (D0 + (ρ : ZMod n) * (t : ZMod n)) s‖ := by
    intro t; rw [norm_mul, norm_eZMod, mul_one]
  simp_rw [hxn] at hka
  have hnormβ : ∀ j : ℕ, ‖betaK ψ D0 ρ t0 J (B + (g₁ : ZMod n) * (j : ZMod n)) s‖ ^ 2 =
      (1 / (J : ℝ)) ^ 2 * ‖∑ t ∈ Ico t0 (t0 + J),
        Phi ψ (D0 + (ρ : ZMod n) * (t : ZMod n)) s * eZMod (s * B * (t : ZMod n)) *
          eZMod (s * (g₁ : ZMod n) * (j : ZMod n) * (t : ZMod n))‖ ^ 2 := by
    intro j
    have hsum : ∑ t ∈ Ico t0 (t0 + (J : ℤ)), Phi ψ (D0 + (ρ : ZMod n) * (t : ZMod n)) s *
          eZMod (s * (B + (g₁ : ZMod n) * (j : ZMod n)) * (t : ZMod n)) =
        ∑ t ∈ Ico t0 (t0 + (J : ℤ)), Phi ψ (D0 + (ρ : ZMod n) * (t : ZMod n)) s *
          eZMod (s * B * (t : ZMod n)) * eZMod (s * (g₁ : ZMod n) * (j : ZMod n) * (t : ZMod n)) := by
      apply Finset.sum_congr rfl; intro t _
      rw [show s * (B + (g₁ : ZMod n) * (j : ZMod n)) * (t : ZMod n) =
          s * B * (t : ZMod n) + s * (g₁ : ZMod n) * (j : ZMod n) * (t : ZMod n) by ring,
        eZMod_add hB]
      ring
    rw [betaK, hsum, norm_mul, mul_pow, norm_div, norm_one, Complex.norm_natCast]
  simp_rw [hnormβ]
  rw [← Finset.mul_sum]
  set G : ℝ := (Int.gcd (s.val : ℤ) m : ℝ)
  set P : ℝ := ∑ t ∈ Ico t0 (t0 + J), ‖Phi ψ (D0 + (ρ : ZMod n) * (t : ZMod n)) s‖ ^ 2
  have hP : ∑ t ∈ Ico t0 (t0 + J), ‖Phi ψ (D0 + (ρ : ZMod n) * (t : ZMod n)) s‖ ^ 2 *
      ((J : ℝ) * G / m + 1) = P * ((J : ℝ) * G / m + 1) := by rw [Finset.sum_mul]
  rw [hP] at hka
  calc (1 / (m : ℝ)) * ((1 / (J : ℝ)) ^ 2 * _)
      ≤ (1 / (m : ℝ)) * ((1 / (J : ℝ)) ^ 2 * (m * (P * ((J : ℝ) * G / m + 1)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hka (by positivity)
    _ = (G / m + 1 / J) * ((1 / (J : ℝ)) * P) := by
        field_simp

/-- **`prop:appJ-var`** (`Q₀`-free variance bound). `n = g₁m`, `K = {B + g₁j : j < m}`
(`|K| = m = n/g₁`), `J = [t₀, t₀+|J|)`, `|ĝ_L(s)|² ≤ M` for all `s`:
`E_{c∈ℤ/n} E_{κ∈K} |Γ(c,κ)|² ≤ 1/|J| + g₁ τ(n/g₁) (gcd(ρ,n) + n/|J|) M`. -/
theorem appJ_var (ψ : ZMod n → ℂ) (hψ : ∀ y, ‖ψ y‖ = 1) (g₁ m : ℕ) (hn : n = g₁ * m) (hm : 0 < m)
    (B D0 : ZMod n) (ρ t0 : ℤ) (J : ℕ) (hJ : 0 < J) (M : ℝ)
    (hM : ∀ r : ZMod n, ‖psiHat ψ r‖ ^ 2 ≤ M) :
    (1 / (n : ℝ)) * ∑ c : ZMod n, (1 / (m : ℝ)) * ∑ j ∈ range m,
        ‖Gam ψ D0 ρ t0 J c (B + (g₁ : ZMod n) * (j : ZMod n))‖ ^ 2 ≤
      1 / J + g₁ * (m.divisors.card : ℝ) * ((Int.gcd ρ n : ℝ) + n / J) * M := by
  have hB := npos (n := n)
  have hBr : (0 : ℝ) < n := by exact_mod_cast hB
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hM0 : 0 ≤ M := le_trans (sq_nonneg _) (hM 0)
  have hP : ∀ κ, (1 / (n : ℝ)) * ∑ c : ZMod n, ‖Gam ψ D0 ρ t0 J c κ‖ ^ 2 =
      ∑ s : ZMod n, ‖betaK ψ D0 ρ t0 J κ s‖ ^ 2 := by
    intro κ; simp_rw [Gam_eq]; exact parseval_inv _
  have hswap : (1 / (n : ℝ)) * ∑ c : ZMod n, (1 / (m : ℝ)) * ∑ j ∈ range m,
        ‖Gam ψ D0 ρ t0 J c (B + (g₁ : ZMod n) * (j : ZMod n))‖ ^ 2 =
      ∑ s : ZMod n, (1 / (m : ℝ)) * ∑ j ∈ range m,
        ‖betaK ψ D0 ρ t0 J (B + (g₁ : ZMod n) * (j : ZMod n)) s‖ ^ 2 := by
    rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, mul_comm (1 / (n : ℝ)), mul_assoc,
      Finset.mul_sum]
    simp_rw [hP]
    rw [Finset.sum_comm, Finset.mul_sum]
  rw [hswap]
  have hEt1 : ∑ s : ZMod n, (1 / (J : ℝ)) *
      ∑ t ∈ Ico t0 (t0 + J), ‖Phi ψ (D0 + (ρ : ZMod n) * (t : ZMod n)) s‖ ^ 2 = 1 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have : ∀ t ∈ Ico t0 (t0 + (J : ℤ)),
        ∑ s : ZMod n, ‖Phi ψ (D0 + (ρ : ZMod n) * (t : ZMod n)) s‖ ^ 2 = 1 :=
      fun t _ => lem_allbase_phi_parseval_b hB ψ hψ _
    rw [Finset.sum_congr rfl this, Finset.sum_const]
    simp only [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul, mul_one]
    field_simp
  have hgsum : ∑ s : ZMod n, (Int.gcd (s.val : ℤ) m : ℝ) ≤ g₁ * m * m.divisors.card := by
    have : ∀ s : ZMod n, (Int.gcd ((s.val : ℕ) : ℤ) ((m : ℕ) : ℤ) : ℝ) =
        ((fun v => (Nat.gcd v m : ℝ)) s.val) := by
      intro s; rw [Int.gcd_natCast_natCast]
    simp_rw [this]
    rw [sum_zmod_val (fun v => (Nat.gcd v m : ℝ))]
    have h := sum_gcd_range g₁ m hm
    have e : range n = range (g₁ * m) := by rw [hn]
    rw [e]
    exact_mod_cast h
  set W : ℝ := ((Int.gcd ρ n : ℝ) + n / J) * M with hW
  have hW0 : 0 ≤ W := by positivity
  calc ∑ s : ZMod n, (1 / (m : ℝ)) * ∑ j ∈ range m,
        ‖betaK ψ D0 ρ t0 J (B + (g₁ : ZMod n) * (j : ZMod n)) s‖ ^ 2
      ≤ ∑ s : ZMod n, ((Int.gcd (s.val : ℤ) m : ℝ) / m + 1 / J) *
        ((1 / (J : ℝ)) * ∑ t ∈ Ico t0 (t0 + J), ‖Phi ψ (D0 + (ρ : ZMod n) * (t : ZMod n)) s‖ ^ 2) :=
        Finset.sum_le_sum (fun s _ => step_s ψ g₁ m hn hm B D0 ρ t0 J hJ s)
    _ = ∑ s : ZMod n, ((Int.gcd (s.val : ℤ) m : ℝ) / m) *
          ((1 / (J : ℝ)) * ∑ t ∈ Ico t0 (t0 + J), ‖Phi ψ (D0 + (ρ : ZMod n) * (t : ZMod n)) s‖ ^ 2) +
        (1 / J) * ∑ s : ZMod n, (1 / (J : ℝ)) *
          ∑ t ∈ Ico t0 (t0 + J), ‖Phi ψ (D0 + (ρ : ZMod n) * (t : ZMod n)) s‖ ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro s _; ring
    _ ≤ ∑ s : ZMod n, ((Int.gcd (s.val : ℤ) m : ℝ) / m) * W + (1 / J) * 1 := by
        rw [hEt1]
        refine add_le_add ?_ le_rfl
        apply Finset.sum_le_sum; intro s _
        apply mul_le_mul_of_nonneg_left (t_avg ψ hψ D0 ρ t0 J hJ s M hM)
        positivity
    _ = (∑ s : ZMod n, (Int.gcd (s.val : ℤ) m : ℝ)) * (W / m) + 1 / J := by
        rw [Finset.sum_mul, mul_one]; congr 1
        apply Finset.sum_congr rfl; intro s _; ring
    _ ≤ (g₁ * m * m.divisors.card) * (W / m) + 1 / J := by
        refine add_le_add ?_ le_rfl
        exact mul_le_mul_of_nonneg_right hgsum (by positivity)
    _ = 1 / J + g₁ * (m.divisors.card : ℝ) * ((Int.gcd ρ n : ℝ) + n / J) * M := by
        rw [hW]; field_simp; ring

end H4P.SpecD5.WinAC
