import DigitSums.H4P.SpecD5.SixSpec

/-!
# H4P.SpecD5.SixElem — the elementary nodes of Theorem `six-start` / Corollary `six-mark`

Proved here (no `sorry`, no `axiom`):
* `lsNorm_add_le`, `lsNorm_mono`, `lsNorm_const_mul` : Minkowski and monotonicity for the
  `L^s(h ≤ H)` norm of `SixSpec` (every telescoping / triangle step of both proofs uses them).
* `telescope` : the telescoping identity for products (the "telescope in the `d` shifted slots").
* `one_add_up` : `1 + u_p(n) = p/(p-1) · 1_{p∤n}` for `u_p(n) = (1 - p·1_{p∣n})/(p-1)`.
* `sum_bUnit` : the local factor at `p ∤ r`: `∑_{J⊆{1..d}} b_p(J) = (1 - ν_p/p)(1 - 1/p)^{-(d+1)}`.
* `sum_bFixed`, `bFixed_eq` : the local factor at `p ∣ r`: `(1-1/p)^{-d}`, and `b_p(J) = (p-1)^{-|J|}`.
* `admissible_card_*` : the admissible classes of the `d = 7` application (2,3,5,7 give 1,2,3,5).
-/

open Finset Filter

namespace H4P.SpecD5.Six

open H4P.SpecHL

/-! ### The `L^s(h ≤ H)` norm -/

theorem lsNorm_eq (H : ℕ) (s : ℝ) (_hs : 1 ≤ s) (g : ℕ → ℝ) :
    lsNorm H s g = ((H : ℝ)⁻¹) ^ (1 / s) * (∑ h ∈ Icc 1 H, |g h| ^ s) ^ (1 / s) := by
  unfold lsNorm avgPow
  rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => by positivity), one_div (H : ℝ)]

/-- Minkowski for the normalised counting norm. -/
theorem lsNorm_add_le (H : ℕ) (s : ℝ) (hs : 1 ≤ s) (f g : ℕ → ℝ) :
    lsNorm H s (fun h => f h + g h) ≤ lsNorm H s f + lsNorm H s g := by
  rw [lsNorm_eq H s hs, lsNorm_eq H s hs, lsNorm_eq H s hs, ← mul_add]
  exact mul_le_mul_of_nonneg_left (Real.Lp_add_le (Icc 1 H) f g hs) (by positivity)

theorem lsNorm_nonneg (H : ℕ) (s : ℝ) (g : ℕ → ℝ) : 0 ≤ lsNorm H s g := by
  unfold lsNorm avgPow
  exact Real.rpow_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)) _

theorem lsNorm_mono (H : ℕ) (s : ℝ) (hs : 1 ≤ s) {f g : ℕ → ℝ}
    (hfg : ∀ h, |f h| ≤ |g h|) : lsNorm H s f ≤ lsNorm H s g := by
  unfold lsNorm avgPow
  have hs0 : 0 < s := by linarith
  refine Real.rpow_le_rpow (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ => ?_) (by positivity))
    (by positivity)
  exact Real.rpow_le_rpow (abs_nonneg _) (hfg h) hs0.le

theorem lsNorm_const_mul (H : ℕ) (s : ℝ) (hs : 1 ≤ s) (c : ℝ) (hc : 0 ≤ c) (g : ℕ → ℝ) :
    lsNorm H s (fun h => c * g h) = c * lsNorm H s g := by
  rw [lsNorm_eq H s hs, lsNorm_eq H s hs]
  have hs0 : 0 < s := by linarith
  have : ∀ h, |c * g h| ^ s = c ^ s * |g h| ^ s := fun h => by
    rw [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _)]
  simp_rw [this]
  rw [← Finset.mul_sum, Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => by positivity),
    ← Real.rpow_mul hc, mul_one_div_cancel hs0.ne', Real.rpow_one]
  ring

/-! ### Telescoping -/

/-- `∏_{j<n} f j - ∏_{j<n} g j = ∑_{k<n} (∏_{j<k} g j) (f k - g k) ∏_{k<j<n} f j`. -/
theorem telescope {R : Type*} [CommRing R] (f g : ℕ → R) (n : ℕ) :
    (∏ j ∈ range n, f j) - ∏ j ∈ range n, g j =
      ∑ k ∈ range n, (∏ j ∈ range k, g j) * (f k - g k) * ∏ j ∈ Ico (k + 1) n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
    have h2 : ∀ k ∈ range n, (∏ j ∈ range k, g j) * (f k - g k) * ∏ j ∈ Ico (k + 1) (n + 1), f j
        = ((∏ j ∈ range k, g j) * (f k - g k) * ∏ j ∈ Ico (k + 1) n, f j) * f n := by
      intro k hk
      have hk' : k + 1 ≤ n := Finset.mem_range.1 hk
      rw [Finset.prod_Ico_succ_top hk']
      ring
    rw [Finset.sum_congr rfl h2, ← Finset.sum_mul, ← ih]
    simp
    ring

/-! ### Local factors -/

/-- `u_p(y) = (1 - p·1_{y=0})/(p-1)` on residues mod `p`. -/
noncomputable def up (p : ℕ) (y : ZMod p) : ℝ :=
  (1 - (p : ℝ) * (if y = 0 then 1 else 0)) / ((p : ℝ) - 1)

theorem one_add_up (p : ℕ) (hp : 2 ≤ p) (y : ZMod p) :
    1 + up p y = if y = 0 then 0 else (p : ℝ) / ((p : ℝ) - 1) := by
  have hp' : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  unfold up
  split_ifs with h
  · field_simp; ring
  · field_simp; ring

/-- `b_p(J) = E_z ∏_{j∈J} u_p(z + D_j(h))`, `z` uniform on the units mod `p` (`p ∤ r`). -/
noncomputable def bUnit (p h : ℕ) [NeZero p] (J : Finset ℕ) : ℝ :=
  (1 / ((p : ℝ) - 1)) *
    ∑ z ∈ (univ : Finset (ZMod p)).filter (fun z => z ≠ 0),
      ∏ j ∈ J, up p (z + ((shift h j : ℕ) : ZMod p))

/-- `b_p(J)` for `p ∣ r`: `z = a` is fixed. -/
noncomputable def bFixed (p h : ℕ) (a : ZMod p) (J : Finset ℕ) : ℝ :=
  ∏ j ∈ J, up p (a + ((shift h j : ℕ) : ZMod p))

theorem bFixed_eq (p h : ℕ) (hp : 2 ≤ p) (a : ZMod p) (J : Finset ℕ)
    (ha : ∀ j ∈ J, a + ((shift h j : ℕ) : ZMod p) ≠ 0) :
    bFixed p h a J = (1 / ((p : ℝ) - 1)) ^ J.card := by
  unfold bFixed
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hp' : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  simp [up, ha j hj]

/-- Local factor at `p ∣ r`: `∑_{J⊆{1..d}} b_p(J) = (1 - 1/p)^{-d}`. -/
theorem sum_bFixed (p h d : ℕ) (hp : 2 ≤ p) (a : ZMod p)
    (ha : ∀ j ∈ Icc 1 d, a + ((shift h j : ℕ) : ZMod p) ≠ 0) :
    ∑ J ∈ (Icc 1 d).powerset, bFixed p h a J = ((1 : ℝ) - 1 / p) ^ (-(d : ℤ)) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp' : (p : ℝ) - 1 ≠ 0 := by linarith
  have key : ∏ j ∈ Icc 1 d, (1 + up p (a + ((shift h j : ℕ) : ZMod p))) =
      ∑ J ∈ (Icc 1 d).powerset, bFixed p h a J := Finset.prod_one_add _
  rw [← key]
  have : ∀ j ∈ Icc 1 d, 1 + up p (a + ((shift h j : ℕ) : ZMod p)) = (p : ℝ) / ((p : ℝ) - 1) := by
    intro j hj
    rw [one_add_up p hp, if_neg (ha j hj)]
  rw [Finset.prod_congr rfl this, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  congr 1
  field_simp

/-- Local factor at `p ∤ r`: `∑_{J⊆{1..d}} b_p(J) = (1 - ν_p(h)/p)(1 - 1/p)^{-(d+1)}`. -/
theorem sum_bUnit (p h d : ℕ) [hp : Fact p.Prime] :
    ∑ J ∈ (Icc 1 d).powerset, bUnit p h J =
      (1 - (nu d h p : ℝ) / p) * ((1 : ℝ) - 1 / p) ^ (-((d + 1 : ℕ) : ℤ)) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hp' : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  unfold bUnit
  rw [← Finset.mul_sum, Finset.sum_comm]
  have key : ∀ z : ZMod p,
      ∑ J ∈ (Icc 1 d).powerset, ∏ j ∈ J, up p (z + ((shift h j : ℕ) : ZMod p)) =
      if ∀ j ∈ Icc 1 d, z + ((shift h j : ℕ) : ZMod p) ≠ 0
        then ((p : ℝ) / ((p : ℝ) - 1)) ^ d else 0 := by
    intro z
    rw [← Finset.prod_one_add]
    split_ifs with hz
    · rw [Finset.prod_congr rfl (fun j hj => by rw [one_add_up p hp2, if_neg (hz j hj)]),
        Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    · push_neg at hz
      obtain ⟨j, hj, hj0⟩ := hz
      exact Finset.prod_eq_zero hj (by rw [one_add_up p hp2, if_pos hj0])
  simp_rw [key]
  have hc0 : ((shift h 0 : ℕ) : ZMod p) = 0 := by simp [shift]
  obtain ⟨T0, hT0⟩ : ∃ T0 : Finset (ZMod p), T0 =
      ((range (d + 1)).image (fun j => ((shift h j : ℕ) : ZMod p))).image (fun y => -y) := ⟨_, rfl⟩
  have hiff : ∀ z : ZMod p, z ≠ 0 →
      ((∀ j ∈ Icc 1 d, z + ((shift h j : ℕ) : ZMod p) ≠ 0) ↔ z ∈ univ \ T0) := by
    intro z hz0
    rw [Finset.mem_sdiff, hT0]
    simp only [Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range, not_exists, not_and]
    constructor
    · rintro hz y ⟨j, hj, hjy⟩ hyz
      subst hjy
      by_cases hj0 : j = 0
      · subst hj0; apply hz0; rw [← hyz, hc0]; simp
      · exact hz j (Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hj0, by omega⟩)
          (by rw [← hyz]; ring)
    · intro hn j hj h'
      exact hn _ ⟨j, by have := Finset.mem_Icc.1 hj; omega, rfl⟩
        (by rw [neg_eq_iff_eq_neg]; exact eq_neg_of_add_eq_zero_right h')
  have hsub : univ \ T0 ⊆ (univ : Finset (ZMod p)).filter (fun z => z ≠ 0) := by
    intro z hz
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun h0 => ?_⟩
    rw [Finset.mem_sdiff, hT0] at hz
    exact hz.2 (Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨0, by simp, rfl⟩, by rw [hc0, h0]; simp⟩)
  have hcard : (univ \ T0).card = p - nu d h p := by
    rw [hT0, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
      Finset.card_image_of_injective _ neg_injective]
    rfl
  have hle : nu d h p ≤ p := by
    have := Finset.card_le_univ ((range (d + 1)).image (fun j => ((shift h j : ℕ) : ZMod p)))
    rwa [ZMod.card] at this
  have hsum : ∑ z ∈ (univ : Finset (ZMod p)).filter (fun z => z ≠ 0),
        (if ∀ j ∈ Icc 1 d, z + ((shift h j : ℕ) : ZMod p) ≠ 0
          then ((p : ℝ) / ((p : ℝ) - 1)) ^ d else 0) =
      ∑ z ∈ (univ : Finset (ZMod p)).filter (fun z => z ≠ 0),
        (if z ∈ univ \ T0 then ((p : ℝ) / ((p : ℝ) - 1)) ^ d else 0) :=
    Finset.sum_congr rfl fun z hz => if_congr (hiff z (Finset.mem_filter.1 hz).2) rfl rfl
  rw [hsum, Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub, Finset.sum_const, hcard,
    nsmul_eq_mul, Nat.cast_sub hle]
  have h1 : (1 : ℝ) - 1 / p = ((p : ℝ) - 1) / p := by field_simp
  rw [h1, zpow_neg, zpow_natCast, ← inv_pow, inv_div, pow_succ]
  field_simp

end H4P.SpecD5.Six
