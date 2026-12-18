import DigitSums.H4P.HL_Parseval
import DigitSums.H4P.HL.D.R13_PairCorr

/-!
# R13.1 / R13.2a / R13.3a (Duet E): the Fourier side of `lem:parseval-sharp`

Paper: `notes/duet/out/D/h4-v7.2/H4-final-v7.3.tex`, proof of `lem:parseval-sharp`, l.269–275:

> Extending `|y| < X'` to all `y ∈ ℤ` adds only nonnegative terms. By exact Parseval in `z, y ∈ ℤ`
> (using `|f̂(-α)| = |f̂(α)|` since `f` is real-valued), the left-hand side of (parseval-sharp) is
> at most `(X')^{-2} ∬_{𝕋²} |f̂(α)|² |f̂(β)|² K_{q,L_0}(β-α) dα dβ`,
> `K_{q,L_0}(ξ) := |L_0^{-1} ∑_{t=1}^{L_0} e(qtξ)|²`.

Duet D (`D/R13_PairCorr.lean`) proved that the left side, summed over all `y, z`, equals
`Ψ = L^{-2} ∑_{t,t'∈[L]} c_f(q(t'-t))²` (`sum_avgT_sq_eq`). This file proves the paper's Fourier
form of `Ψ` and the elementary facts about `F = |f̂|²` and `K` used later.

Conventions are those of `HL_Parseval` (node T7a): `f̂(α) = ∑_{n∈S} f(n) e(-nα)` (`fhat`),
`𝕋 = [0,1]` as interval integrals.

## Main results (DRAFT: written, not compiled — `/home/claude/gate/READY` was absent)

* `psiT_eq_integral` (**R13.1**): for `f` vanishing off `S` and `q ≥ 1`,
  `L^{-2} ∑_{t,t'∈[L]} c_f(q(t'-t))² = ∫₀¹∫₀¹ F(α) F(β) K_{q,L}(β-α) dβ dα`, `F = |f̂|²`.
  Proof: D's `sum_avgT_sq_eq` + T7a's `fourier_identity_real` with the kernel
  `Ψ(m) = L^{-1} 1[m ∈ q·[1,L]]`, whose `Ψ̌(ξ) = L^{-1} ∑_t e(qtξ)`.
* `integral_Fsq` (**R13.3a**, Parseval): `∫₀¹ F = ∑_{n∈S} f(n)²`.
* `Kq_nonneg`, `Kq_le_one`, `Kq_neg`, `continuous_Kq` (**R13.2a**): `0 ≤ K ≤ 1`, `K` even, continuous.
* `Fsq_nonneg`, `Fsq_le`, `continuous_Fsq`: `0 ≤ F ≤ (∑|f|)²`, continuous.
-/

open Finset Complex
open scoped ComplexConjugate

namespace H4P.HL.E.R13

open H4P.SpecHL H4P.HL

/-- `F(α) = |f̂(α)|²`, `f̂(α) = ∑_{n∈S} f(n) e(-nα)`. -/
noncomputable def Fsq (S : Finset ℤ) (f : ℤ → ℝ) (α : ℝ) : ℝ :=
  ‖fhat S (fun n => (f n : ℂ)) α‖ ^ 2

/-- The kernel `K_{q,L}(ξ) = |L⁻¹ ∑_{t=1}^{L} e(qtξ)|²` (l.272). -/
noncomputable def Kq (q L : ℕ) (ξ : ℝ) : ℝ :=
  ‖(1 / (L : ℂ)) * ∑ t ∈ Icc 1 L, e ((q : ℝ) * t * ξ)‖ ^ 2

/-! ### Elementary properties of `F` and `K` -/

theorem Fsq_nonneg (S : Finset ℤ) (f : ℤ → ℝ) (α : ℝ) : 0 ≤ Fsq S f α := by
  unfold Fsq; positivity

theorem continuous_fhat (S : Finset ℤ) (g : ℤ → ℂ) : Continuous (fhat S g) := by
  have h : fhat S g = fun α => ∑ n ∈ S, g n * e (-((n : ℝ) * α)) := rfl
  rw [h]
  exact continuous_finsetSum _ fun n _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id).neg)

theorem continuous_Fsq (S : Finset ℤ) (f : ℤ → ℝ) : Continuous (Fsq S f) := by
  have h : Fsq S f = fun α => ‖fhat S (fun n => (f n : ℂ)) α‖ ^ 2 := rfl
  rw [h]
  exact (continuous_fhat S _).norm.pow 2

theorem Fsq_le (S : Finset ℤ) (f : ℤ → ℝ) (α : ℝ) :
    Fsq S f α ≤ (∑ n ∈ S, |f n|) ^ 2 := by
  unfold Fsq
  have h : ‖fhat S (fun n => (f n : ℂ)) α‖ ≤ ∑ n ∈ S, |f n| := by
    unfold fhat
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun n _ => ?_))
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem Kq_nonneg (q L : ℕ) (ξ : ℝ) : 0 ≤ Kq q L ξ := by
  unfold Kq; positivity

theorem Kq_le_one (q L : ℕ) (ξ : ℝ) : Kq q L ξ ≤ 1 := by
  unfold Kq
  have h : ‖(1 / (L : ℂ)) * ∑ t ∈ Icc 1 L, e ((q : ℝ) * t * ξ)‖ ≤ 1 := by
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL; simp
    · have hL' : (0 : ℝ) < L := by exact_mod_cast hL
      have h1 : ‖∑ t ∈ Icc 1 L, e ((q : ℝ) * t * ξ)‖ ≤ L := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp [norm_e]
      have h2 : ‖(1 / (L : ℂ))‖ = 1 / (L : ℝ) := by
        rw [norm_div, norm_one, Complex.norm_natCast]
      rw [norm_mul, h2]
      calc 1 / (L : ℝ) * ‖∑ t ∈ Icc 1 L, e ((q : ℝ) * t * ξ)‖ ≤ 1 / (L : ℝ) * L :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := by field_simp
  calc ‖(1 / (L : ℂ)) * ∑ t ∈ Icc 1 L, e ((q : ℝ) * t * ξ)‖ ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = 1 := one_pow 2

theorem Kq_neg (q L : ℕ) (ξ : ℝ) : Kq q L (-ξ) = Kq q L ξ := by
  have h : (1 / (L : ℂ)) * ∑ t ∈ Icc 1 L, e ((q : ℝ) * t * (-ξ)) =
      (starRingEnd ℂ) ((1 / (L : ℂ)) * ∑ t ∈ Icc 1 L, e ((q : ℝ) * t * ξ)) := by
    rw [map_mul, map_sum, map_div₀, map_one, Complex.conj_natCast]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [conj_e]
    congr 1
    ring
  unfold Kq
  rw [h, Complex.norm_conj]

theorem continuous_Kq (q L : ℕ) : Continuous (Kq q L) := by
  have h : Kq q L = fun ξ => ‖(1 / (L : ℂ)) * ∑ t ∈ Icc 1 L, e ((q : ℝ) * t * ξ)‖ ^ 2 := rfl
  rw [h]
  exact ((continuous_const.mul (continuous_finsetSum _ fun t _ =>
    continuous_e.comp (continuous_const.mul continuous_id))).norm).pow 2

/-! ### R13.3a: Parseval `∫₀¹ |f̂|² = ∑ f²` -/

theorem integral_Fsq (S : Finset ℤ) (f : ℤ → ℝ) :
    ∫ α in (0 : ℝ)..1, Fsq S f α = ∑ n ∈ S, f n ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hpt : ∀ α : ℝ, ((Fsq S f α : ℝ) : ℂ) =
      ∑ p ∈ S ×ˢ S, ((f p.1 : ℂ) * conj (f p.2 : ℂ)) * e (((p.2 - p.1 : ℤ) : ℝ) * α) := by
    intro α
    have h1 : fhat S (fun n => (f n : ℂ)) α = ∑ n ∈ S, (f n : ℂ) * e ((n : ℝ) * (-α)) := by
      unfold fhat; simp_rw [mul_neg]
    unfold Fsq
    rw [Complex.ofReal_pow, h1]
    refine (normSq_trig S (fun n => (f n : ℂ)) (-α)).trans (sum_congr rfl fun p _ => ?_)
    try dsimp only
    congr 2
    push_cast
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro p _
    exact (continuous_const.mul
      (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  simp_rw [intervalIntegral.integral_const_mul, integral_e_int]
  rw [sum_product]
  push_cast
  refine sum_congr rfl fun a ha => ?_
  rw [Finset.sum_eq_single a]
  · simp [dlt, Complex.conj_ofReal, sq]
  · intro b _ hb
    simp [dlt, sub_eq_zero, hb]
  · intro h
    exact absurd ha h

/-! ### R13.1: the Fourier form of `Ψ` -/

/-- **R13.1 (l.270–272): "exact Parseval in `z, y ∈ ℤ`".** For `f` vanishing off `S`, `q ≥ 1`:
`L^{-2} ∑_{t,t'∈[L]} c_f(q(t'-t))² = ∫₀¹∫₀¹ |f̂(α)|² |f̂(β)|² K_{q,L}(β-α) dβ dα`. -/
theorem psiT_eq_integral (S : Finset ℤ) (f : ℤ → ℝ) (hf : ∀ n, n ∉ S → f n = 0) (q L : ℕ)
    (hq : 1 ≤ q) :
    D.R13.PsiT q L (Icc 1 L) (D.R13.corr S f) =
      ∫ α in (0 : ℝ)..1, ∫ β in (0 : ℝ)..1, Fsq S f α * Fsq S f β * Kq q L (β - α) := by
  classical
  obtain ⟨SΨ, hSΨ⟩ : ∃ s : Finset ℤ, s = (Icc 1 L).image (fun t : ℕ => (q : ℤ) * t) := ⟨_, rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℤ → ℝ, ∀ m, Ψ m = if m ∈ SΨ then 1 / (L : ℝ) else 0 :=
    ⟨fun m => if m ∈ SΨ then 1 / (L : ℝ) else 0, fun _ => rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : Finset ℤ, Y = (S ×ˢ S).image (fun p => p.2 - p.1) := ⟨_, rfl⟩
  obtain ⟨Z, hZd⟩ : ∃ Z : Finset ℤ, Z = (S ×ˢ Icc 1 L).image (fun p => p.1 - (q : ℤ) * p.2) :=
    ⟨_, rfl⟩
  have hY : ∀ a ∈ S, ∀ b ∈ S, b - a ∈ Y := fun a ha b hb => by
    rw [hYd]; exact mem_image.2 ⟨(a, b), mem_product.2 ⟨ha, hb⟩, rfl⟩
  have hZ : ∀ n ∈ S, ∀ t ∈ Icc 1 L, n - (q : ℤ) * t ∈ Z := fun n hn t ht => by
    rw [hZd]; exact mem_image.2 ⟨(n, t), mem_product.2 ⟨hn, ht⟩, rfl⟩
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hinj : ∀ t₁ t₂ : ℕ, (q : ℤ) * t₁ = (q : ℤ) * t₂ → t₁ = t₂ := by
    intro t₁ t₂ h
    exact_mod_cast mul_left_cancel₀ hq0 h
  have hmemΨ : ∀ m, m ∈ SΨ ↔ ∃ t ∈ Icc 1 L, (q : ℤ) * t = m := by
    intro m; rw [hSΨ, mem_image]
  have hΨs : ∀ m, m ∉ SΨ → Ψ m = 0 := fun m hm => by rw [hΨ, if_neg hm]
  -- `Ψ(m) = ∑_{t∈[L]} [m = qt]/L`
  have hΨsum : ∀ m : ℤ, Ψ m = ∑ t ∈ Icc 1 L, if m = (q : ℤ) * t then 1 / (L : ℝ) else 0 := by
    intro m
    by_cases hm : m ∈ SΨ
    · obtain ⟨t₀, ht₀, rfl⟩ := (hmemΨ m).1 hm
      rw [hΨ, if_pos hm, Finset.sum_eq_single t₀
        (fun t _ hne => if_neg fun h => hne (hinj _ _ h).symm) (fun h => absurd ht₀ h), if_pos rfl]
    · rw [hΨs m hm]
      symm
      exact sum_eq_zero fun t ht => if_neg fun h => hm ((hmemΨ m).2 ⟨t, ht, h.symm⟩)
  -- pointwise: `avgT = ∑_n Ψ(n - z) f(n) f(n+y)`
  have hpt : ∀ y z : ℤ, D.R13.avgT q L (Icc 1 L) f y z =
      ∑ n ∈ S, Ψ (n - z) * f n * f (n + y) := by
    intro y z
    have h1 : ∀ n ∈ S, Ψ (n - z) * f n * f (n + y) =
        ∑ t ∈ Icc 1 L, if n = z + (q : ℤ) * t then 1 / (L : ℝ) * (f n * f (n + y)) else 0 := by
      intro n _
      rw [hΨsum, sum_mul, sum_mul]
      refine sum_congr rfl fun t _ => ?_
      by_cases h : n = z + (q : ℤ) * t
      · rw [if_pos (sub_eq_iff_eq_add'.2 h), if_pos h]; ring
      · rw [if_neg (fun h' => h (sub_eq_iff_eq_add'.1 h')), if_neg h]; ring
    rw [sum_congr rfl h1, sum_comm]
    unfold D.R13.avgT
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [hf _ hmem]; ring
  have hcpt : ∀ y z : ℤ, D.R13.avgT q L (Icc 1 L) f y z ^ 2 =
      ‖∑ n ∈ S, (Ψ (n - z) : ℂ) * (f n : ℂ) * (f (n + y) : ℂ)‖ ^ 2 := by
    intro y z
    have : (∑ n ∈ S, (Ψ (n - z) : ℂ) * (f n : ℂ) * (f (n + y) : ℂ)) =
        ((D.R13.avgT q L (Icc 1 L) f y z : ℝ) : ℂ) := by
      rw [hpt]; push_cast <;> rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  -- the kernel
  have hker : ∀ ξ : ℝ, ‖kerhat SΨ (fun n => (Ψ n : ℂ)) ξ‖ ^ 2 = Kq q L ξ := by
    intro ξ
    unfold kerhat Kq
    try dsimp only
    congr 2
    rw [hSΨ, sum_image (fun t₁ _ t₂ _ h => hinj t₁ t₂ h), mul_sum]
    refine sum_congr rfl fun t ht => ?_
    have hm : (q : ℤ) * t ∈ SΨ := (hmemΨ _).2 ⟨t, ht, rfl⟩
    rw [hΨ, if_pos hm]
    push_cast <;> ring_nf
  rw [← D.R13.sum_avgT_sq_eq S f hf q L (Icc 1 L) Y Z hY hZ]
  simp_rw [hcpt]
  rw [sum_comm]
  refine (fourier_identity_real S S SΨ Z Y (fun n => (f n : ℂ)) f Ψ hf hΨs
    (fun n hn k hk => by
      obtain ⟨t, ht, rfl⟩ := (hmemΨ k).1 hk
      exact hZ n hn t ht)
    (fun n hn m hm => hY n hn m hm)).trans ?_
  refine intervalIntegral.integral_congr fun α _ => ?_
  try dsimp only
  refine intervalIntegral.integral_congr fun β _ => ?_
  try dsimp only
  rw [hker]
  rfl

end H4P.HL.E.R13
