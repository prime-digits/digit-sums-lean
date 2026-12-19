import DigitSums.H1.SH.CoreMuArith
/-!
# Core estimate of `prop:small-height` for `f = μ`: characters, twists, rescaled weights

* `char_expansion_g` (Step 3 for `μ`): for `g ∣ s`, `s'' = s/g`, the sum
  `∑_m 1_{gm ≡ a (q)} 1_{(m,s)=1} f(m) G(m) e(h'm/s'')` is bounded by
  `√s''/(φ(q)φ(s'')) ∑_{χ mod q} ∑_{ψ mod s''} |∑_m f(m) χ(m) ψ_s(m) G(m)|`, where `ψ_s` is `ψ`
  lifted to modulus `s` (so that `ψ_s(m) = ψ(m) 1_{(m,s)=1}`); there is no error term.
* `chi_psi_eq`: `χ(m) ψ_s(m) = 1_{(m, qs) = 1} χ*(m) ψ_s(m)`, and `one_one_eq` for the principal
  pair, `= 1_{(m, qs) = 1}`.
* `Fw_scale`: `F(c x)` is again a weight `Fw` with `Δ/c, L/c, U/c, βc`.
* `MellinData.scale`: the Mellin data of `x ↦ F_q(c x)` (transform `c^{-it} F̃_q(t)`).
-/

open Finset MeasureTheory Complex
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace DigitSums.H1.SH

open DigitSums.H1.Spec (e)

namespace CoreMu

open Classical CoreLam

/-- `ψ` lifted from `s/g` to `s`. -/
def lift {s s2 : ℕ} (h : s2 ∣ s) (ψ : DirichletCharacter ℂ s2) : DirichletCharacter ℂ s :=
  DirichletCharacter.changeLevel h ψ

lemma lift_apply {s s2 : ℕ} (h : s2 ∣ s) (ψ : DirichletCharacter ℂ s2) (m : ℕ) :
    lift h ψ (m : ZMod s) = if Nat.Coprime m s then ψ (m : ZMod s2) else 0 := by
  split_ifs with hm
  · have hc : IsCoprime (m : ℤ) (s : ℤ) := Nat.isCoprime_iff_coprime.2 hm
    have := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ h hc
    simpa [lift] using this
  · exact MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])

lemma lift_injective {s s2 : ℕ} [NeZero s] (h : s2 ∣ s) :
    Function.Injective (lift (s := s) h) :=
  DirichletCharacter.changeLevel_injective h

lemma lift_one {s s2 : ℕ} (h : s2 ∣ s) : lift h (1 : DirichletCharacter ℂ s2) = 1 :=
  DirichletCharacter.changeLevel_one h

lemma lift_ne_one {s s2 : ℕ} [NeZero s] (h : s2 ∣ s) {ψ : DirichletCharacter ℂ s2}
    (hψ : ψ ≠ 1) : lift h ψ ≠ 1 :=
  fun h' => hψ ((DirichletCharacter.changeLevel_eq_one_iff h).1 h')

/-- Pointwise expansion for `(q, g)`. -/
lemma pointwise_g (q s g : ℕ) [NeZero q] [NeZero (s / g)] (hs : s ≠ 0) (hgs : g ∣ s) (hqs : Nat.Coprime q s)
    (a : ℕ) (ha : Nat.Coprime a q) (h : ℤ) (hh : IsCoprime h (s : ℤ)) (m : ℕ) :
    (if g * m ≡ a [MOD q] ∧ Nat.Coprime m s then e ((h : ℝ) * m / ((s / g : ℕ) : ℝ)) else 0)
      = ((q.totient : ℂ) * (s / g).totient)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
          ∑ ψ : DirichletCharacter ℂ (s / g),
            (χ⁻¹ (a : ZMod q) * χ (g : ZMod q) * gaussSum ψ⁻¹ ZMod.stdAddChar *
              ψ (h : ZMod (s / g))) *
              (χ (m : ZMod q) * lift (Nat.div_dvd_of_dvd hgs) ψ (m : ZMod s)) := by
  have hφq : (q.totient : ℂ) ≠ 0 := DigitSums.H4P.HL.C.totient_ne_zero_complex q
  have hφs : ((s / g).totient : ℂ) ≠ 0 := DigitSums.H4P.HL.C.totient_ne_zero_complex (s / g)
  have hgq : Nat.Coprime g q := Nat.Coprime.coprime_dvd_left hgs hqs.symm
  by_cases hm : Nat.Coprime m (q * s)
  · have hmq : Nat.Coprime m q := Nat.Coprime.coprime_mul_right_right hm
    have hms : Nat.Coprime m s := Nat.Coprime.coprime_mul_left_right hm
    have hms2 : Nat.Coprime m (s / g) := Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hgs) hms
    have hgmu : IsUnit ((g * m : ℕ) : ZMod q) :=
      (ZMod.isUnit_iff_coprime _ q).2 (Nat.coprime_mul_iff_left.2 ⟨hgq, hmq⟩)
    have hχ : ∑ χ : DirichletCharacter ℂ q, χ⁻¹ (a : ZMod q) * (χ (g : ZMod q) * χ (m : ZMod q))
        = if g * m ≡ a [MOD q] then (q.totient : ℂ) else 0 := by
      have := DigitSums.H4P.HL.C.sum_inv_mul_eq q _ hgmu (a : ZMod q)
      simp only [Nat.cast_mul, map_mul] at this
      rw [this]
      congr 1
      apply propext
      rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    have hψ : e ((h : ℝ) * m / ((s / g : ℕ) : ℝ)) = (((s / g).totient : ℂ))⁻¹ *
        ∑ ψ : DirichletCharacter ℂ (s / g),
          gaussSum ψ⁻¹ ZMod.stdAddChar * ψ (h : ZMod (s / g)) * ψ (m : ZMod (s / g)) := by
      have hc : IsCoprime (m : ℤ) ((s / g : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 hms2
      have hh2 : IsCoprime h ((s / g : ℕ) : ℤ) := by
        have : ((s / g : ℕ) : ℤ) ∣ (s : ℤ) := Int.natCast_dvd_natCast.2 (Nat.div_dvd_of_dvd hgs)
        exact hh.of_isCoprime_of_dvd_right this
      have := DigitSums.H4P.HL.C.char_expansion_e (s / g) h (m : ℤ) hh2 hc
      rw [CoreLam.eH1_eq]
      have e1 : ((h : ℝ) * ((m : ℤ) : ℝ) / ((s / g : ℕ) : ℝ)) = (h : ℝ) * m / ((s / g : ℕ) : ℝ) := by
        push_cast; ring
      rw [e1] at this
      rw [this]
      simp only [Int.cast_natCast]
    have hlift : ∀ ψ : DirichletCharacter ℂ (s / g),
        lift (Nat.div_dvd_of_dvd hgs) ψ (m : ZMod s) = ψ (m : ZMod (s / g)) := fun ψ => by
      rw [lift_apply, if_pos hms]
    simp only [hlift]
    have key : ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ (s / g),
        (χ⁻¹ (a : ZMod q) * χ (g : ZMod q) * gaussSum ψ⁻¹ ZMod.stdAddChar * ψ (h : ZMod (s / g))) *
          (χ (m : ZMod q) * ψ (m : ZMod (s / g)))
        = (∑ χ : DirichletCharacter ℂ q, χ⁻¹ (a : ZMod q) * (χ (g : ZMod q) * χ (m : ZMod q))) *
          ∑ ψ : DirichletCharacter ℂ (s / g), gaussSum ψ⁻¹ ZMod.stdAddChar *
            ψ (h : ZMod (s / g)) * ψ (m : ZMod (s / g)) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun ψ _ => ?_
      ring
    rw [key, hχ]
    by_cases hc : g * m ≡ a [MOD q]
    · rw [if_pos ⟨hc, hms⟩, if_pos hc, hψ]; field_simp
    · rw [if_neg (fun h => hc h.1), if_neg hc]; simp
  · -- both sides vanish
    have hR : ∀ (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ (s / g)),
        χ (m : ZMod q) * lift (Nat.div_dvd_of_dvd hgs) ψ (m : ZMod s) = 0 := by
      intro χ ψ
      rw [Nat.coprime_mul_iff_right] at hm
      by_cases h1 : Nat.Coprime m q
      · have h2 : ¬ Nat.Coprime m s := fun h2 => hm ⟨h1, h2⟩
        rw [lift_apply, if_neg h2, mul_zero]
      · rw [MulChar.map_nonunit χ (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]
    simp only [hR, mul_zero, Finset.sum_const_zero]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hm
    refine Nat.Coprime.mul_right ?_ h2
    have hg : Nat.gcd (g * m) q = Nat.gcd a q := Nat.ModEq.gcd_eq h1
    rw [ha] at hg
    exact Nat.Coprime.coprime_mul_left hg

/-- **Character expansion for `(q, g)`** (Step 3 for `μ`). -/
theorem char_expansion_g (q s g : ℕ) [NeZero q] [NeZero (s / g)] (hs : s ≠ 0) (hgs : g ∣ s)
    (hqs : Nat.Coprime q s) (a : ℕ) (ha : Nat.Coprime a q) (h : ℤ) (hh : IsCoprime h (s : ℤ))
    (S : Finset ℕ) (f G : ℕ → ℂ) :
    ‖∑ m ∈ S, (if g * m ≡ a [MOD q] ∧ Nat.Coprime m s then
        f m * G m * e ((h : ℝ) * m / ((s / g : ℕ) : ℝ)) else 0)‖
      ≤ Real.sqrt ((s / g : ℕ) : ℝ) / ((q.totient : ℝ) * (s / g).totient) *
          ∑ χ : DirichletCharacter ℂ q, ∑ ψ : DirichletCharacter ℂ (s / g),
            ‖∑ m ∈ S, f m * χ (m : ZMod q) * lift (Nat.div_dvd_of_dvd hgs) ψ (m : ZMod s) *
              G m‖ := by
  have hs2 : s / g ≠ 0 := NeZero.ne _
  have hpt := pointwise_g q s g hs hgs hqs a ha h hh
  set s2 := s / g with hs2d
  set c : DirichletCharacter ℂ q → DirichletCharacter ℂ s2 → ℂ := fun χ ψ =>
    χ⁻¹ (a : ZMod q) * χ (g : ZMod q) * gaussSum ψ⁻¹ ZMod.stdAddChar * ψ (h : ZMod s2) with hc
  have e1 : ∑ m ∈ S, (if g * m ≡ a [MOD q] ∧ Nat.Coprime m s then
        f m * G m * e ((h : ℝ) * m / ((s2 : ℕ) : ℝ)) else 0)
      = ((q.totient : ℂ) * s2.totient)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
          ∑ ψ : DirichletCharacter ℂ s2, c χ ψ *
            ∑ m ∈ S, f m * χ (m : ZMod q) * lift (Nat.div_dvd_of_dvd hgs) ψ (m : ZMod s) *
              G m := by
    have : ∀ m ∈ S, (if g * m ≡ a [MOD q] ∧ Nat.Coprime m s then
          f m * G m * e ((h : ℝ) * m / ((s2 : ℕ) : ℝ)) else 0)
        = f m * G m * (if g * m ≡ a [MOD q] ∧ Nat.Coprime m s then
            e ((h : ℝ) * m / ((s2 : ℕ) : ℝ)) else 0) := fun m _ => by
      split_ifs <;> ring
    rw [Finset.sum_congr rfl this]
    have hpt' : ∀ m, (if g * m ≡ a [MOD q] ∧ Nat.Coprime m s then
        e ((h : ℝ) * m / ((s2 : ℕ) : ℝ)) else 0) = _ := hpt
    simp_rw [hpt', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  have hcb : ∀ χ ψ, ‖c χ ψ‖ ≤ Real.sqrt s2 := by
    intro χ ψ
    simp only [hc, norm_mul]
    have h1 := DirichletCharacter.norm_le_one χ⁻¹ (a : ZMod q)
    have h1' := DirichletCharacter.norm_le_one χ (g : ZMod q)
    have h2 := K4 s2 ψ⁻¹
    have h3 := DirichletCharacter.norm_le_one ψ (h : ZMod s2)
    calc ‖χ⁻¹ (a : ZMod q)‖ * ‖χ (g : ZMod q)‖ * ‖gaussSum ψ⁻¹ ZMod.stdAddChar‖ *
          ‖ψ (h : ZMod s2)‖
        ≤ 1 * 1 * Real.sqrt s2 * 1 := by gcongr
      _ = Real.sqrt s2 := by ring
  have hφ : (0 : ℝ) < (q.totient : ℝ) * s2.totient := by
    have h1 : 0 < q.totient := Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    have h2 : 0 < s2.totient := Nat.totient_pos.2 (Nat.pos_of_ne_zero hs2)
    positivity
  rw [e1, norm_mul, norm_inv, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
    div_eq_mul_inv, mul_comm (Real.sqrt _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun χ _ => (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ψ _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hcb χ ψ) (norm_nonneg _)

/-- `χ(m) = χ*(m)` for `(m, q) = 1`. -/
lemma chi_eq_primitive {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (m : ℕ)
    (hm : Nat.Coprime m q) :
    χ (m : ZMod q) = χ.primitiveCharacter (m : ZMod χ.conductor) := by
  conv_lhs => rw [← DirichletCharacter.changeLevel_primitiveCharacter χ]
  have hc : IsCoprime (m : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 hm
  have := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ.primitiveCharacter
    (DirichletCharacter.conductor_dvd_level χ) hc
  simpa using this

/-- **The twist**: `χ(m) ψ(m) = 1_{(m, qs)=1} χ*(m) ψ(m)` for `ψ` modulo `s`. -/
lemma chi_psi_eq {q s : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ s)
    (m : ℕ) :
    χ (m : ZMod q) * ψ (m : ZMod s)
      = (if Nat.Coprime m (q * s) then 1 else 0) * lamPair χ ψ m := by
  unfold lamPair
  by_cases hm : Nat.Coprime m (q * s)
  · rw [if_pos hm, one_mul, chi_eq_primitive χ m (Nat.Coprime.coprime_mul_right_right hm)]
  · rw [if_neg hm, zero_mul]
    rw [Nat.coprime_mul_iff_right] at hm
    by_cases h1 : Nat.Coprime m q
    · have h2 : ¬ Nat.Coprime m s := fun h2 => hm ⟨h1, h2⟩
      rw [MulChar.map_nonunit ψ (by rwa [ZMod.isUnit_iff_coprime]), mul_zero]
    · rw [MulChar.map_nonunit χ (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]

/-- The principal pair: `χ₀(m) ψ₀(m) = 1_{(m, qs)=1}`. -/
lemma one_one_eq (q s : ℕ) (m : ℕ) :
    (1 : DirichletCharacter ℂ q) (m : ZMod q) * (1 : DirichletCharacter ℂ s) (m : ZMod s)
      = (if Nat.Coprime m (q * s) then 1 else 0) * 1 := by
  rw [one_apply_nat, one_apply_nat, mul_one]
  by_cases h1 : Nat.Coprime m q <;> by_cases h2 : Nat.Coprime m s
  · rw [if_pos h1, if_pos h2, if_pos (Nat.Coprime.mul_right h1 h2), mul_one]
  · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (Nat.Coprime.coprime_mul_left_right h)),
      mul_zero]
  · rw [if_neg h1, if_neg (fun h => h1 (Nat.Coprime.coprime_mul_right_right h)), zero_mul]
  · rw [if_neg h1, if_neg (fun h => h1 (Nat.Coprime.coprime_mul_right_right h)), zero_mul]

/-! ### Rescaled weights -/

lemma wI_scale (ϱ : ℝ → ℝ) (Δ L U c x : ℝ) (hc : 0 < c) :
    wI ϱ Δ L U (c * x) = wI ϱ (Δ / c) (L / c) (U / c) x := by
  unfold wI
  have h1 : (c * x - L) / Δ = (x - L / c) / (Δ / c) := by
    rcases eq_or_ne Δ 0 with rfl | hΔ
    · simp
    · field_simp
  have h2 : (U - c * x) / Δ = (U / c - x) / (Δ / c) := by
    rcases eq_or_ne Δ 0 with rfl | hΔ
    · simp
    · field_simp
  rw [h1, h2]

lemma Fw_scale (ϱ : ℝ → ℝ) (Δ L U β c x : ℝ) (hc : 0 < c) :
    Fw ϱ Δ L U β (c * x) = Fw ϱ (Δ / c) (L / c) (U / c) (β * c) x := by
  unfold Fw
  rw [wI_scale ϱ Δ L U c x hc, show β * (c * x) = β * c * x by ring]

/-- Mellin data of the rescaled weights `x ↦ F_q(c x)`. -/
theorem MellinData.scale {Qs : Finset ℕ} {Fq Ftq : ℕ → ℝ → ℂ} {C1 C2 T1 : ℝ}
    (hMD : MellinData Qs Fq Ftq C1 C2 T1) (c : ℝ) (hc : 0 < c) :
    MellinData Qs (fun q x => Fq q (c * x))
      (fun q t => (c : ℂ) ^ (-((t : ℂ) * I)) * Ftq q t) C1 C2 T1 := by
  have hnorm : ∀ t : ℝ, ‖(c : ℂ) ^ (-((t : ℂ) * I))‖ = 1 := fun t => by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hc]; simp
  have hcont : Continuous (fun t : ℝ => (c : ℂ) ^ (-((t : ℂ) * I))) :=
    Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hc.ne'))
  refine ⟨fun q hq => ?_, fun q hq => hcont.mul (hMD.cont q hq), fun q hq x hx => ?_,
    fun q hq t => ?_, fun q hq t ht => ?_⟩
  · refine (hMD.integrable q hq).bdd_mul (c := 1) hcont.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun t => (hnorm t).le
  · rw [hMD.inv q hq (c * x) (mul_pos hc hx)]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only
    rw [show ((c * x : ℝ) : ℂ) = (c : ℂ) * (x : ℂ) by push_cast; ring,
      Complex.mul_cpow_ofReal_nonneg hc.le hx.le]
    ring
  · rw [norm_mul, hnorm, one_mul]; exact hMD.bound1 q hq t
  · rw [norm_mul, hnorm, one_mul]; exact hMD.bound2 q hq t ht

end CoreMu

end DigitSums.H1.SH
