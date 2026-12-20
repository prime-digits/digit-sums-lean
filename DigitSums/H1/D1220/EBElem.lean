import Mathlib
import DigitSums.H1.D1220.EBSpec

/-!
# D1220.EB — elementary inputs for prop:base-endblock ⇐ prop:base-endblock-char

* `norm_g_le_one`: `|f(m)| ≤ 1`.
* `g_eq_zero_of_bad`: a prescription `dv s ≥ b` makes the cylinder empty.
* `nonCopMass_le`: `Σ_{m<b^n,(m,q)>1} |Λ(m) f(m)| ≤ b n log q` (the prime powers `p^k < b^n`
  with `p ∣ q` all divide `q^{bn}`, and `Σ_{d ∣ M} Λ(d) = log M`).  This is the paper's
  "omitted prime powers" cost (l. 1419–1421).
* `Mf_ge`: `M_f ≥ b^{n - 2⌈κn⌉ - n^{0.4}}` for a nonempty end-block cylinder.
* `growth`: `exp(x/80000) x^B ≤ K b^{0.98x - 2 - x^{0.4}}` for `x ≥ 1`.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace D1220.EB

open DigitSums.H1.EndBlock

lemma norm_g_le_one (b : ℕ) (C : TwCyl) (m : ℕ) : ‖C.g b m‖ ≤ 1 := by
  unfold TwCyl.g
  rw [norm_mul, norm_prod]
  have hp : ∏ t : Fin C.T, ‖ee ((C.u t : ℝ) * (C.xR b t m : ℝ) / (C.r0 : ℝ))‖ = 1 :=
    Finset.prod_eq_one fun t _ => norm_ee _
  rw [hp, mul_one]
  split_ifs <;> simp

lemma g_eq_zero_of_bad {b : ℕ} (hb : 0 < b) (C : TwCyl) (h : ∃ s ∈ C.Z, b ≤ C.dv s) (m : ℕ) :
    C.g b m = 0 := by
  obtain ⟨s, hs, hbs⟩ := h
  unfold TwCyl.g
  have : ¬ inZ b C.Z C.dv m := by
    intro hz
    have h1 := hz s hs
    have h2 : dig b s m < b := Nat.mod_lt _ hb
    omega
  rw [if_neg this, zero_mul]

lemma norm_LamF_le (b : ℕ) (C : TwCyl) (m : ℕ) :
    ‖LamF b C m‖ ≤ ArithmeticFunction.vonMangoldt m := by
  unfold LamF
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (norm_g_le_one b C m)

/-- Omitted prime powers: `E(q) ≤ b n log q`. -/
theorem nonCopMass_le {b : ℕ} (_hb : 2 ≤ b) (C : TwCyl) (n q : ℕ) (hq : 1 ≤ q) :
    nonCopMass (LamF b C) (b ^ n) q ≤ (b * n : ℝ) * Real.log q := by
  set s := (range (b ^ n)).filter (fun m => ¬ Nat.Coprime m q)
  have h1 : nonCopMass (LamF b C) (b ^ n) q ≤ ∑ m ∈ s, ArithmeticFunction.vonMangoldt m :=
    sum_le_sum fun m _ => norm_LamF_le b C m
  have hM : q ^ (b * n) ≠ 0 := pow_ne_zero _ (by omega)
  have h2 : ∑ m ∈ s, ArithmeticFunction.vonMangoldt m ≤
      ∑ m ∈ (q ^ (b * n)).divisors, ArithmeticFunction.vonMangoldt m := by
    rw [← Finset.sum_filter_ne_zero]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    intro m hm
    obtain ⟨hms, hne⟩ := mem_filter.1 hm
    obtain ⟨hmr, hcop⟩ := mem_filter.1 hms
    have hpp : IsPrimePow m := ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hne
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).1 hpp
    have hpq : p ∣ q := by
      by_contra hnd
      exact hcop (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd))
    have hlt : p ^ k < b ^ n := mem_range.1 hmr
    have hkle : k ≤ b * n := by
      have h2k : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      have hbn : b ^ n ≤ 2 ^ (b * n) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le n
      have : 2 ^ k < 2 ^ (b * n) := lt_of_le_of_lt h2k (lt_of_lt_of_le hlt hbn)
      exact ((Nat.pow_lt_pow_iff_right (by norm_num)).1 this).le
    refine Nat.mem_divisors.2 ⟨?_, hM⟩
    exact (pow_dvd_pow_of_dvd hpq k).trans (pow_dvd_pow q hkle)
  have h3 : ∑ m ∈ (q ^ (b * n)).divisors, ArithmeticFunction.vonMangoldt m =
      (b * n : ℝ) * Real.log q := by
    rw [ArithmeticFunction.vonMangoldt_sum, Nat.cast_pow, Real.log_pow]; push_cast; ring
  linarith

/-- `M_f ≥ b^{n - |Z|}` for a nonempty cylinder. -/
lemma Mf_eq {b n : ℕ} (hb : 1 ≤ b) (C : TwCyl) (hZ : C.Z ⊆ range n)
    (hdv : ∀ s ∈ C.Z, C.dv s < b) :
    Mf b n C = (b : ℝ) ^ (n - C.Z.card) := by
  unfold Mf
  rw [cardZ_eq hb hZ hdv]
  congr 1
  rw [← Finset.sdiff_eq_filter, Finset.card_sdiff_of_subset hZ, card_range]

lemma card_collar2_le (n c : ℕ) : (collar2 n c).card ≤ 2 * c := by
  unfold collar2
  refine (card_union_le _ _).trans ?_
  rw [card_range, Nat.card_Ico]; omega

lemma card_Z_le {b n : ℕ} {κ : ℝ} {r0 : ℕ} {C : TwCyl} (hC : IsTwEndBlock b n κ r0 C) :
    (C.Z.card : ℝ) ≤ 2 * ⌈κ * n⌉₊ + (n : ℝ) ^ (0.4 : ℝ) := by
  have h1 : C.Z.card ≤ (C.Z \ collar2 n ⌈κ * n⌉₊).card + (collar2 n ⌈κ * n⌉₊).card := by
    have := Finset.card_sdiff_add_card_inter C.Z (collar2 n ⌈κ * n⌉₊)
    have h2 := card_le_card (inter_subset_right (s₁ := C.Z) (s₂ := collar2 n ⌈κ * n⌉₊))
    omega
  have h3 := card_collar2_le n ⌈κ * n⌉₊
  have h4 := hC.interior
  have : (C.Z.card : ℝ) ≤ ((C.Z \ collar2 n ⌈κ * n⌉₊).card : ℝ) + (2 * ⌈κ * n⌉₊ : ℕ) := by
    exact_mod_cast h1.trans (by omega)
  push_cast at this
  linarith

lemma ceil_le_of_kappa {κ : ℝ} (hκ : κ ≤ 1 / 100) (n : ℕ) :
    (⌈κ * n⌉₊ : ℝ) ≤ (n : ℝ) / 100 + 1 := by
  rcases le_or_gt (κ * n) 0 with h | h
  · rw [Nat.ceil_eq_zero.2 h]; simp; positivity
  · have := Nat.ceil_lt_add_one h.le
    have hn : κ * n ≤ n / 100 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    linarith

/-- `M_f ≥ b^{0.98 n - 2 - n^{0.4}}` for a nonempty end-block cylinder of width `κ ≤ 1/100`. -/
theorem Mf_ge {b n : ℕ} (hb : 2 ≤ b) {κ : ℝ} (hκ : κ ≤ 1 / 100) {r0 : ℕ} {C : TwCyl}
    (hC : IsTwEndBlock b n κ r0 C) (hdv : ∀ s ∈ C.Z, C.dv s < b) :
    (b : ℝ) ^ ((49 / 50 : ℝ) * n - 2 - (n : ℝ) ^ (0.4 : ℝ)) ≤ Mf b n C := by
  rw [Mf_eq (by omega) C hC.Zsub hdv]
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hb1
  have hZn : C.Z.card ≤ n := by
    have := card_le_card hC.Zsub; rwa [card_range] at this
  rw [Nat.cast_sub hZn]
  have h1 := card_Z_le hC
  have h2 := ceil_le_of_kappa hκ n
  linarith

/-- `√x ≤ a x + 1/(4a)`. -/
lemma sqrt_le_lin (x a : ℝ) (hx : 0 ≤ x) (ha : 0 < a) : Real.sqrt x ≤ a * x + 1 / (4 * a) := by
  have hs := Real.sq_sqrt hx
  set s := Real.sqrt x
  have key : a * x + 1 / (4 * a) - s = (2 * a * s - 1) ^ 2 / (4 * a) := by
    rw [← hs]; field_simp; ring
  have : 0 ≤ (2 * a * s - 1) ^ 2 / (4 * a) := by positivity
  linarith

/-- `x^{0.4} ≤ √x` for `x ≥ 1`. -/
lemma rpow04_le_sqrt (x : ℝ) (hx : 1 ≤ x) : x ^ (0.4 : ℝ) ≤ Real.sqrt x := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

/-- Growth: for `b ≥ 2`, `B ≥ 0` there is `K` with
`exp(x/80000) x^B ≤ K b^{0.98x - 2 - x^{0.4}}` for all `x ≥ 1`. -/
theorem growth {b : ℕ} (hb : 2 ≤ b) (B : ℝ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 1 ≤ x →
      Real.exp (x / 80000) * x ^ B ≤ K * (b : ℝ) ^ ((49 / 50 : ℝ) * x - 2 - x ^ (0.4 : ℝ)) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hlb : Real.log 2 ≤ Real.log b :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hb)
  have hl2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  set L := Real.log b with hL
  have hLpos : 0 < L := by linarith
  -- a := 0.1 / (2B+1) for the log term, 0.1 for the x^{0.4} term
  set a : ℝ := 1 / (10 * (2 * B + 1)) with ha
  have ha0 : 0 < a := by positivity
  set c0 : ℝ := (2 * B + 1) * (1 / (4 * a)) + L * (1 / (4 * (1 / 10))) + 2 * L with hc0
  refine ⟨Real.exp c0, Real.exp_pos _, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hsq := sqrt_le_lin x a hx0.le ha0
  have hsq' := sqrt_le_lin x (1 / 10) hx0.le (by norm_num)
  have h04 := rpow04_le_sqrt x hx
  have hlog : Real.log x ≤ 2 * Real.sqrt x := by
    have := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.sqrt_eq_rpow]; linarith
  -- rewrite both sides as exponentials
  have hlhs : Real.exp (x / 80000) * x ^ B = Real.exp (x / 80000 + B * Real.log x) := by
    rw [Real.exp_add, Real.rpow_def_of_pos hx0, mul_comm (Real.log x) B]
  have hrhs : Real.exp c0 * (b : ℝ) ^ ((49 / 50 : ℝ) * x - 2 - x ^ (0.4 : ℝ)) =
      Real.exp (c0 + L * ((49 / 50 : ℝ) * x - 2 - x ^ (0.4 : ℝ))) := by
    rw [Real.rpow_def_of_pos hb0, ← Real.exp_add, hL]
  rw [hlhs, hrhs, Real.exp_le_exp]
  -- B log x ≤ 2B √x ≤ (2B+1) √x ≤ (2B+1)(a x + 1/(4a)) = x/10 + ...
  have hBlog : B * Real.log x ≤ (2 * B + 1) * Real.sqrt x := by
    have : B * Real.log x ≤ B * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left hlog hB
    have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    nlinarith
  have hA : (2 * B + 1) * Real.sqrt x ≤ (2 * B + 1) * (a * x + 1 / (4 * a)) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have hax : (2 * B + 1) * (a * x) = x / 10 := by
    rw [ha]; field_simp
  have hpow : L * x ^ (0.4 : ℝ) ≤ L * ((1 / 10) * x + 1 / (4 * (1 / 10))) :=
    mul_le_mul_of_nonneg_left (h04.trans hsq') hLpos.le
  -- linear coefficient: 1/80000 + 1/10 + L/10 ≤ 0.98 L
  have hcoef : x / 80000 + x / 10 + L * ((1 / 10) * x) ≤ L * ((49 / 50 : ℝ) * x) := by
    have : (1 / 80000 + 1 / 10 : ℝ) ≤ L * (49 / 50 - 1 / 10) := by nlinarith
    nlinarith
  nlinarith [hA, hax, hpow, hcoef, hBlog]

end D1220.EB
