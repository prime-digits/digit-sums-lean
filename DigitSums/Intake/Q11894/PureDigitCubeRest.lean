import Mathlib

/-!
# PureDigitCubeRest — Arbitrary-`L` `lem:cube` (`U^t` Gowers Engine), Universal Carry-Count,
`d ≥ 2` Degree-Lowering Band Elimination, `d = 1` Pair Cancellation & Two-Channel Parseval

Task Q11894 (`P4-LEAN-CUBEBOX`, continuing Q11843), Paper 4 v7.6.

Proves unconditionally (zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`):
1. **Block 1 — Arbitrary-`L` `lem:cube` (`PT-H4-017` / `Q11602`) & Cyclic Gowers `U^t(ℤ/b^L ℤ)`**:
   - `cyc_sb_block_isolation`: exact `3q`-digit block carry absorption on `ℤ/b^L ℤ` (zero wrap-around error).
   - `cyc_multi_block_cube_decay`: per-shift exponential decay `(blockTheta b q γ)^(goodBlockCount b q (L / (3*q)) s)` for arbitrary `L : ℕ`.
   - `cyclic_gowers_ut_decay`: full cyclic Gowers `U^t(ℤ/b^L ℤ)` contraction `‖gowersPow b t L γ‖ ≤ C_t * (b^L)^(-c_t)`
     for ALL `b ≥ 2`, `t ≥ 1`, `(b - 1)γ ∉ ℤ`, and ALL `L : ℕ`, with explicit `L`-independent constants `C_t, c_t > 0`.
2. **Block 2 — Universal Elementary Monotonicity Carry-Count (`d ≥ 1`) & Truncation**:
   - `mono_mod_bad_card_le`: for any strictly increasing `f : ℕ → ℕ` with step `≥ δ ≥ 1`,
     the carry-zone count `#{y < Y : f y % M + Δ ≥ M} ≤ (Δ / δ + 1) * ((f Y - f 0) / M + 2)`.
   - `cubeProdZ_mono_trunc_error`: exact `b^L`-truncation error bound for any monotone `f : ℕ → ℕ`
     (applies uniformly to `P(k(a + y))` for every degree `d ≥ 1`).
3. **Block 3 — Universal `d ≥ 2` Degree-Lowering Band-0 / Band-`d` Elimination & `d = 2` Exact Linearization**:
   - `poly_mod_pow_shift_inv`: `P(k(a₀ + t M)) ≡ P(k a₀) [ZMOD M]` (exact Band-0 invariance in `t`).
   - `poly_deg_lowering_mod_pow`: for `deg P = d ≥ 1`, the leading `t^d` term vanishes identically mod `M^d`,
     strictly lowering `t`-degree from `d` to `d - 1`.
   - `quad_band1_exact_linear`: exact Band-1 linear-in-`t` expansion for every quadratic `P : ℤ[X]`.
   - `quad_cubeProdZ_band_factor`: exact Band-0 / Band-1 factorization of `cubeProdZ` for quadratics outside carries.
4. **Block 4 — `d = 1` Non-Resonant `PurePairCube` Tools**:
   - `close_pair_interchannel_cancel`: exact inter-channel high-digit cancellation when `n₂ % b^L + (n₁ - n₂) < b^L`.
   - `two_channel_cyclic_parseval`: exact Parseval identity on `ℤ/Nℤ` for `Nat.Coprime α N`, plus Fourier overlap bound.
5. **Block 5 (ONE MORE STEP) — Exact `U^2` Fourier 4th-Moment Identity, `L^4`/`L^∞` Decay & Digit DFT Product**:
   - `gowers_u2_eq_sum_dft_pow_four`: `gowersPow b 2 L γ = ∑ h < b^L, (‖dft (b^L) g_L h‖^4 : ℂ)`.
   - `dft_digit_l4_decay` & `dft_digit_linf_decay`: unconditional power-saving `L^4` and `L^∞` Fourier decay on `ℤ/b^L ℤ`.
   - `dft_digit_step`: exact base-`b` multiplicative step of `dft (b^(L+1)) g_{L+1} h` (Mauduit-Rivat product formula).
-/

open Finset BigOperators Polynomial

namespace Intake.Q11894

/-! ### Core Definitions (Verbatim Duet A / Q11762 / Q11843) -/

noncomputable def e (t : ℝ) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * (t : ℂ))

def sb (b : ℕ) (n : ℤ) : ℕ :=
  (Nat.digits b n.natAbs).sum

noncomputable def conjPow (k : ℕ) (z : ℂ) : ℂ :=
  if Even k then z else starRingEnd ℂ z

def cubeWeight {r : ℕ} (ω : Fin r → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin r => ω i = true)).card

noncomputable def cubeProdZ {r : ℕ} (A : ℤ → ℂ) (y : ℤ) (s : Fin r → ℤ) : ℂ :=
  ∏ ω : Fin r → Bool, conjPow (cubeWeight ω) (A (y + ∑ j : Fin r, if ω j then s j else 0))

/-! ### Basic Character, Conjugation, and Base-`b` Digit Helpers -/

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  have harg : 2 * ↑Real.pi * Complex.I * (t : ℂ) = (((2 * Real.pi * t) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma e_sub (x y : ℝ) : e (x - y) = e x * starRingEnd ℂ (e y) := by
  unfold e; rw [← Complex.exp_conj, ← Complex.exp_add]; congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

lemma e_neg (x : ℝ) : e (-x) = starRingEnd ℂ (e x) := by
  have := e_sub 0 x
  rw [zero_sub] at this
  have h0 : e 0 = 1 := by unfold e; simp
  rw [h0, one_mul] at this
  exact this

lemma e_zero : e 0 = 1 := by unfold e; simp

lemma e_eq_one_iff (t : ℝ) : e t = 1 ↔ ∃ z : ℤ, t = z := by
  unfold e
  have harg : 2 * ↑Real.pi * Complex.I * (t : ℂ) = (t : ℂ) * (2 * ↑Real.pi * Complex.I) := by ring
  rw [harg, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨z, hz⟩
    have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    exact ⟨z, by exact_mod_cast mul_right_cancel₀ h2pi hz⟩
  · rintro ⟨z, rfl⟩; exact ⟨z, by push_cast; rfl⟩

lemma e_int (z : ℤ) : e (z : ℝ) = 1 := (e_eq_one_iff (z : ℝ)).2 ⟨z, rfl⟩

lemma e_add_int (t : ℝ) (z : ℤ) : e (t + (z : ℝ)) = e t := by
  rw [e_add, e_int, mul_one]

lemma e_mod_nat (N : ℕ) (hN : 0 < N) (m : ℕ) :
    e (((m % N : ℕ) : ℝ) / (N : ℝ)) = e ((m : ℝ) / (N : ℝ)) := by
  have hdm : m = N * (m / N) + m % N := (Nat.div_add_mod m N).symm
  have hR : (m : ℝ) / (N : ℝ) = ((m % N : ℕ) : ℝ) / (N : ℝ) + ((m / N : ℕ) : ℤ) := by
    have hNne : (N : ℝ) ≠ 0 := by positivity
    have h1 : (m : ℝ) = (N : ℝ) * ((m / N : ℕ) : ℝ) + ((m % N : ℕ) : ℝ) := by exact_mod_cast hdm
    rw [h1, Int.cast_natCast]; field_simp [hNne]; ring
  rw [hR, e_add_int]

lemma e_neg_mod_nat (N : ℕ) (hN : 0 < N) (m : ℕ) :
    e (-(((m % N : ℕ) : ℝ) / (N : ℝ))) = e (-((m : ℝ) / (N : ℝ))) := by
  rw [e_neg, e_neg, e_mod_nat N hN m]

lemma norm_one_add_e_lt_two (t : ℝ) (hni : ∀ z : ℤ, t ≠ z) : ‖(1 : ℂ) + e t‖ < 2 := by
  have hne : e t ≠ 1 := fun h => by obtain ⟨z, hz⟩ := (e_eq_one_iff _).1 h; exact hni z hz
  have hns : (e t).re ^ 2 + (e t).im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq (e t)
    rw [norm_e, one_pow, Complex.normSq_apply] at this; nlinarith
  have hre_lt : (e t).re < 1 := by
    have hle : (e t).re ≤ 1 := (Complex.re_le_norm _).trans (norm_e t).le
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso; apply hne
      have him0 : (e t).im = 0 := by nlinarith
      exact Complex.ext heq him0
  have hsq : ‖(1 : ℂ) + e t‖ ^ 2 < 2 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    nlinarith
  nlinarith [norm_nonneg ((1 : ℂ) + e t)]

lemma conjPow_mul (k : ℕ) (z w : ℂ) : conjPow k (z * w) = conjPow k z * conjPow k w := by
  unfold conjPow; split_ifs; rfl; exact map_mul (starRingEnd ℂ) z w

lemma norm_conjPow (k : ℕ) (z : ℂ) : ‖conjPow k z‖ = ‖z‖ := by
  unfold conjPow; split_ifs; rfl; exact Complex.norm_conj z

lemma conjPow_e (k : ℕ) (t : ℝ) : conjPow k (e t) = e (((-1 : ℝ) ^ k) * t) := by
  unfold conjPow
  split_ifs with hk
  · rw [hk.neg_one_pow, one_mul]
  · rw [Nat.not_even_iff_odd.1 hk |>.neg_one_pow, neg_one_mul, e_neg]

lemma norm_cubeProdZ_e (r : ℕ) (g : ℤ → ℝ) (y : ℤ) (s : Fin r → ℤ) :
    ‖cubeProdZ (fun u => e (g u)) y s‖ = 1 := by
  unfold cubeProdZ; rw [norm_prod]
  refine Finset.prod_eq_one fun ω _ => ?_
  rw [norm_conjPow, norm_e]

lemma sb_div_mod (b n : ℕ) (hb : 2 ≤ b) :
    sb b ((n : ℕ) : ℤ) = n % b + sb b ((n / b : ℕ) : ℤ) := by
  unfold sb; simp only [Int.natAbs_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.digits_def' (by omega : 1 < b) hn, List.sum_cons]

lemma sb_split_pow (b : ℕ) (hb : 2 ≤ b) :
    ∀ (lam n : ℕ), sb b (n : ℤ) = sb b ((n % b ^ lam : ℕ) : ℤ) + sb b ((n / b ^ lam : ℕ) : ℤ)
  | 0, n => by simp [sb]
  | lam + 1, n => by
    have h1 := sb_div_mod b n hb
    have h2 := sb_split_pow b hb lam (n / b)
    have h3 := sb_div_mod b (n % b ^ (lam + 1)) hb
    have hmod_mod : (n % b ^ (lam + 1)) % b = n % b := by
      rw [pow_succ, mul_comm, Nat.mod_mul_right_mod]
    have hmod_div : (n % b ^ (lam + 1)) / b = (n / b) % b ^ lam := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have hdiv_div : (n / b) / b ^ lam = n / b ^ (lam + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [h1, h2, h3, hmod_mod, hmod_div, hdiv_div]; omega

lemma sb_of_lt (b n : ℕ) (hb : 2 ≤ b) (hn : n < b) : sb b (n : ℤ) = n := by
  have h := sb_div_mod b n hb
  rw [Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn] at h
  simpa [sb] using h

lemma sb_pow_eq_one (b k : ℕ) (hb : 2 ≤ b) : sb b ((b ^ k : ℕ) : ℤ) = 1 := by
  have h := sb_split_pow b hb k (b ^ k)
  rw [Nat.mod_self, Nat.div_self (pow_pos (by omega) k)] at h
  have h0 : sb b ((0 : ℕ) : ℤ) = 0 := by simp [sb]
  have h1 : sb b ((1 : ℕ) : ℤ) = 1 := sb_of_lt b 1 hb (by omega)
  omega

lemma sum_neg_one_pow_cubeWeight (q : ℕ) (hq : 1 ≤ q) :
    ∑ ω : Fin q → Bool, (-1 : ℝ) ^ cubeWeight ω = 0 := by
  match q, hq with
  | q' + 1, _ =>
    let f0 : (Fin q' → Bool) ↪ (Fin (q' + 1) → Bool) :=
      ⟨fun ω' => @Fin.cons q' (fun _ => Bool) false ω',
       fun _ _ h => by funext i; simpa using congr_fun h i.succ⟩
    let f1 : (Fin q' → Bool) ↪ (Fin (q' + 1) → Bool) :=
      ⟨fun ω' => @Fin.cons q' (fun _ => Bool) true ω',
       fun _ _ h => by funext i; simpa using congr_fun h i.succ⟩
    have huniv : (Finset.univ : Finset (Fin (q' + 1) → Bool)) =
        Finset.univ.map f0 ∪ Finset.univ.map f1 := by
      ext ω; simp only [mem_univ, mem_union, mem_map, true_and, true_iff]
      cases h0 : ω 0
      · left; exact ⟨Fin.tail ω, by funext i; refine Fin.cases h0.symm (fun _ => rfl) i⟩
      · right; exact ⟨Fin.tail ω, by funext i; refine Fin.cases h0.symm (fun _ => rfl) i⟩
    have hdisj : Disjoint (Finset.univ.map f0) (Finset.univ.map f1) := by
      rw [Finset.disjoint_left]; intro ω h1 h2
      simp only [mem_map] at h1 h2
      rcases h1 with ⟨w1, _, rfl⟩; rcases h2 with ⟨w2, _, h2⟩
      exact Bool.noConfusion (congr_fun h2 0)
    rw [huniv, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ω' _ => ?_
    have hw0 : cubeWeight (f0 ω') = cubeWeight ω' := by
      unfold cubeWeight
      have h : Finset.univ.filter (fun i : Fin (q' + 1) => f0 ω' i = true) =
          (Finset.univ.filter (fun j : Fin q' => ω' j = true)).map (Fin.succEmb q') := by
        ext i; refine Fin.cases (by simp [f0]; rfl) (fun j => by simp [f0, Fin.succEmb]; rfl) i
      rw [h, Finset.card_map]
    have hw1 : cubeWeight (f1 ω') = cubeWeight ω' + 1 := by
      unfold cubeWeight
      have h : Finset.univ.filter (fun i : Fin (q' + 1) => f1 ω' i = true) =
          insert 0 ((Finset.univ.filter (fun j : Fin q' => ω' j = true)).map (Fin.succEmb q')) := by
        ext i; refine Fin.cases (by simp [f1]; rfl) (fun j => by simp [f1, Fin.succEmb]; rfl) i
      rw [h, Finset.card_insert_of_notMem (by simp [Fin.succEmb]), Finset.card_map, add_comm]
    rw [hw0, hw1, pow_succ]; ring

lemma prod_e_eq_e_sum {α : Type*} (S : Finset α) (g : α → ℝ) :
    ∏ x ∈ S, e (g x) = e (∑ x ∈ S, g x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [e_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, e_add]

/-! ### Block 1: Arbitrary-`L` `lem:cube` (`PT-H4-017` / `Q11602`) & Cyclic Gowers `U^t(ℤ/b^L ℤ)` -/

/-- Explicit `q`-tuple `a* = (1, b - 1, (b - 1)b, ..., (b - 1)b^(q - 2))` for `q ≥ 1`. -/
def aStar (b q : ℕ) (j : Fin q) : ℕ :=
  if j.val = 0 then 1 else (b - 1) * b ^ (j.val - 1)

lemma aStar_pos (b q : ℕ) (hb : 2 ≤ b) (j : Fin q) : 0 < aStar b q j := by
  unfold aStar; split_ifs
  · exact Nat.one_pos
  · exact Nat.mul_pos (by omega) (pow_pos (by omega) _)

lemma aStar_sum_aux (b : ℕ) (hb : 2 ≤ b) :
    ∀ (m : ℕ), ∑ j ∈ range (m + 1), (if j = 0 then 1 else (b - 1) * b ^ (j - 1)) = b ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, aStar_sum_aux b hb m]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have h1 : b ^ m + (b - 1) * b ^ m = (1 + (b - 1)) * b ^ m := by ring
    rw [h1, show 1 + (b - 1) = b by omega, pow_succ']

lemma aStar_sum (b q : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q) :
    ∑ j : Fin q, aStar b q j = b ^ (q - 1) := by
  match q, hq with
  | m + 1, _ =>
    unfold aStar
    rw [Fin.sum_univ_eq_sum_range (fun j => if j = 0 then 1 else (b - 1) * b ^ (j - 1))]
    exact aStar_sum_aux b hb m

lemma aStar_subsum_le (b q : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q) (ω : Fin q → Bool) :
    (∑ j : Fin q, if ω j then aStar b q j else 0) ≤ b ^ (q - 1) := by
  rw [← aStar_sum b q hb hq]
  exact Finset.sum_le_sum fun j _ => by cases ω j <;> simp

lemma aStar_subsum_lt (b q : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q) (ω : Fin q → Bool)
    (hω : ω ≠ fun _ => true) :
    (∑ j : Fin q, if ω j then aStar b q j else 0) < b ^ (q - 1) := by
  have hex : ∃ j₀ : Fin q, ω j₀ = false := by
    by_contra h; push_neg at h
    apply hω; funext j; exact Bool.eq_true_of_not_eq_false (h j)
  rcases hex with ⟨j₀, hj₀⟩
  rw [← aStar_sum b q hb hq]
  refine Finset.sum_lt_sum (fun j _ => by cases ω j <;> simp) ⟨j₀, mem_univ j₀, ?_⟩
  simp [hj₀, aStar_pos b q hb j₀]

lemma aStar_cubeProdZ_ratio (b q : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q) (γ : ℝ) :
    cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) (((b - 1) * b ^ (q - 1) : ℕ) : ℤ)
        (fun j => (aStar b q j : ℤ)) =
      e (((-1 : ℝ) ^ (q + 1)) * (((b : ℝ) - 1) * γ)) *
        cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) 0 (fun j => (aStar b q j : ℤ)) := by
  let top : Fin q → Bool := fun _ => true
  have htop_wt : cubeWeight top = q := by unfold cubeWeight; simp [top]
  unfold cubeProdZ
  have hstep : ∀ ω : Fin q → Bool,
      conjPow (cubeWeight ω)
        (e (γ * (sb b ((((b - 1) * b ^ (q - 1) : ℕ) : ℤ) +
          ∑ j : Fin q, if ω j then (aStar b q j : ℤ) else 0) : ℝ))) =
      (if ω = top then (1 : ℂ) else e (((-1 : ℝ) ^ cubeWeight ω) * (((b : ℝ) - 1) * γ))) *
        conjPow (cubeWeight ω)
          (e (γ * (sb b (0 + ∑ j : Fin q, if ω j then (aStar b q j : ℤ) else 0) : ℝ))) := by
    intro ω
    have hsum_cast : (∑ j : Fin q, if ω j then (aStar b q j : ℤ) else 0) =
        ((∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) := by
      push_cast; refine Finset.sum_congr rfl fun j _ => by cases ω j <;> simp
    rw [hsum_cast, zero_add]
    by_cases hω : ω = top
    · subst hω; simp only [↓reduceIte, one_mul]
      have htop_sum : (∑ j : Fin q, if top j then aStar b q j else 0) = b ^ (q - 1) := by
        simpa [top] using aStar_sum b q hb hq
      rw [htop_sum]
      have hadd : (((b - 1) * b ^ (q - 1) : ℕ) : ℤ) + ((b ^ (q - 1) : ℕ) : ℤ) =
          ((b ^ q : ℕ) : ℤ) := by
        have hN : (b - 1) * b ^ (q - 1) + b ^ (q - 1) = b ^ q := by
          have : (b - 1) * b ^ (q - 1) + b ^ (q - 1) = ((b - 1) + 1) * b ^ (q - 1) := by ring
          rw [this, show b - 1 + 1 = b by omega, ← pow_succ', Nat.sub_add_cancel hq]
        exact_mod_cast hN
      rw [hadd, sb_pow_eq_one b q hb, sb_pow_eq_one b (q - 1) hb]
    · rw [if_neg hω]
      set m : ℕ := ∑ j : Fin q, if ω j then aStar b q j else 0
      have hm_lt : m < b ^ (q - 1) := aStar_subsum_lt b q hb hq ω hω
      have hsb_add : sb b (((b - 1) * b ^ (q - 1) + m : ℕ) : ℤ) = (b - 1) + sb b (m : ℤ) := by
        have h := sb_split_pow b hb (q - 1) ((b - 1) * b ^ (q - 1) + m)
        have hM : 0 < b ^ (q - 1) := pow_pos (by omega) _
        have hmod : ((b - 1) * b ^ (q - 1) + m) % b ^ (q - 1) = m := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hm_lt]
        have hdiv : ((b - 1) * b ^ (q - 1) + m) / b ^ (q - 1) = b - 1 := by
          rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hm_lt, add_zero]
        rw [hmod, hdiv, sb_of_lt b (b - 1) hb (by omega)] at h; omega
      have hcast : (((b - 1) * b ^ (q - 1) : ℕ) : ℤ) + (m : ℤ) =
          (((b - 1) * b ^ (q - 1) + m : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast, hsb_add, conjPow_e, conjPow_e, ← e_add]
      congr 1
      have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ b)
      push_cast; rw [hb1]; ring
  simp_rw [hstep, Finset.prod_mul_distrib]
  congr 1
  have hprod_e : ∏ ω : Fin q → Bool,
      (if ω = top then (1 : ℂ) else e (((-1 : ℝ) ^ cubeWeight ω) * (((b : ℝ) - 1) * γ))) =
      e ((∑ ω ∈ Finset.univ.erase top, (-1 : ℝ) ^ cubeWeight ω) * (((b : ℝ) - 1) * γ)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ top), if_pos rfl, one_mul]
    have hcongr : ∏ ω ∈ Finset.univ.erase top,
        (if ω = top then (1 : ℂ) else e (((-1 : ℝ) ^ cubeWeight ω) * (((b : ℝ) - 1) * γ))) =
        ∏ ω ∈ Finset.univ.erase top, e (((-1 : ℝ) ^ cubeWeight ω) * (((b : ℝ) - 1) * γ)) :=
      Finset.prod_congr rfl fun ω hω => if_neg (Finset.ne_of_mem_erase hω)
    rw [hcongr, prod_e_eq_e_sum, Finset.sum_mul]
  rw [hprod_e]
  have hsum_erase : ∑ ω ∈ Finset.univ.erase top, (-1 : ℝ) ^ cubeWeight ω = (-1 : ℝ) ^ (q + 1) := by
    have h0 := sum_neg_one_pow_cubeWeight q hq
    rw [← Finset.add_sum_erase Finset.univ _ (mem_univ top), htop_wt] at h0
    rw [pow_succ]; linarith
  rw [hsum_erase]

noncomputable def aStarAvg (b q : ℕ) (γ : ℝ) : ℂ :=
  ((b : ℂ) ^ q)⁻¹ * ∑ d ∈ range (b ^ q),
    cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) (d : ℤ) (fun j => (aStar b q j : ℤ))

theorem aStar_strict_contraction (b q : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) :
    ‖aStarAvg b q γ‖ < 1 := by
  let d1 : ℕ := (b - 1) * b ^ (q - 1)
  have hd1_pos : 0 < d1 := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hd1_lt : d1 < b ^ q := by
    have h1 : d1 + b ^ (q - 1) = b ^ q := by
      dsimp only [d1]
      have : (b - 1) * b ^ (q - 1) + b ^ (q - 1) = ((b - 1) + 1) * b ^ (q - 1) := by ring
      rw [this, show b - 1 + 1 = b by omega, ← pow_succ', Nat.sub_add_cancel hq]
    have h2 : 0 < b ^ (q - 1) := pow_pos (by omega) _
    omega
  have hbqp : (0 : ℝ) < ((b ^ q : ℕ) : ℝ) := by positivity
  unfold aStarAvg
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, ← Nat.cast_pow,
    inv_mul_lt_iff₀ hbqp, mul_one]
  set F : ℕ → ℂ := fun d =>
    cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) (d : ℤ) (fun j => (aStar b q j : ℤ))
  have hFnorm : ∀ d, ‖F d‖ = 1 := fun d => norm_cubeProdZ_e q _ (d : ℤ) _
  set R := (range (b ^ q)).erase 0 |>.erase d1
  have h0_mem : 0 ∈ range (b ^ q) := mem_range.2 (pow_pos (by omega) q)
  have hd1_mem : d1 ∈ (range (b ^ q)).erase 0 := mem_erase.2 ⟨hd1_pos.ne', mem_range.2 hd1_lt⟩
  have hsplit : ∑ d ∈ range (b ^ q), F d = (F 0 + F d1) + ∑ d ∈ R, F d := by
    rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hd1_mem]; ring
  rw [hsplit]
  have hpair : ‖F 0 + F d1‖ < 2 := by
    have hrat := aStar_cubeProdZ_ratio b q hb hq γ
    change F d1 = e (((-1 : ℝ) ^ (q + 1)) * (((b : ℝ) - 1) * γ)) * F 0 at hrat
    rw [hrat, show F 0 + e (((-1 : ℝ) ^ (q + 1)) * (((b : ℝ) - 1) * γ)) * F 0 =
      (1 + e (((-1 : ℝ) ^ (q + 1)) * (((b : ℝ) - 1) * γ))) * F 0 by ring,
      norm_mul, hFnorm 0, mul_one]
    apply norm_one_add_e_lt_two
    intro z hz
    rcases Nat.even_or_odd (q + 1) with he | ho
    · rw [he.neg_one_pow, one_mul] at hz; exact hγ z hz
    · rw [ho.neg_one_pow, neg_one_mul] at hz; exact hγ (-z) (by push_cast; linarith)
  have hRcard : R.card + 2 = b ^ q := by
    dsimp only [R]
    rw [Finset.card_erase_of_mem hd1_mem, Finset.card_erase_of_mem h0_mem, Finset.card_range]
    have : 2 ≤ b ^ q := by
      calc 2 ≤ b := hb
        _ = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ q := Nat.pow_le_pow_right (by omega) hq
    omega
  have hrest : ‖∑ d ∈ R, F d‖ ≤ (R.card : ℝ) := (norm_sum_le _ _).trans (by simp [hFnorm])
  have hcardR : (2 : ℝ) + (R.card : ℝ) = ((b ^ q : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 + R.card = b ^ q)
  calc ‖(F 0 + F d1) + ∑ d ∈ R, F d‖
      ≤ ‖F 0 + F d1‖ + ‖∑ d ∈ R, F d‖ := norm_add_le _ _
    _ < 2 + (R.card : ℝ) := by linarith
    _ = ((b ^ q : ℕ) : ℝ) := hcardR

def blockVal (b B t n : ℕ) : ℕ :=
  (n / b ^ (t * B)) % b ^ B

def isGoodBlock (b q t : ℕ) (s : Fin q → ℕ) : Prop :=
  ∀ j : Fin q, blockVal b (3 * q) t (s j) = aStar b q j * b ^ q

instance (b q t : ℕ) (s : Fin q → ℕ) : Decidable (isGoodBlock b q t s) := by
  unfold isGoodBlock; infer_instance

def goodBlockCount (b q T : ℕ) (s : Fin q → ℕ) : ℕ :=
  ((range T).filter (fun t => isGoodBlock b q t s)).card

def fromBlocks (b B T : ℕ) (blk : Fin T → ℕ) : ℕ :=
  ∑ t : Fin T, blk t * b ^ (t.val * B)

noncomputable def blockTheta (b q : ℕ) (γ : ℝ) : ℝ :=
  1 - ((b ^ (2 * q) : ℕ) : ℝ)⁻¹ * (1 - ‖aStarAvg b q γ‖)

noncomputable def avgBlockEta (b q : ℕ) (γ : ℝ) : ℝ :=
  1 - ((b ^ (3 * q * q + 2 * q) : ℕ) : ℝ)⁻¹ * (1 - ‖aStarAvg b q γ‖)

lemma avgBlockEta_nonneg (b q : ℕ) (hb : 2 ≤ b) (γ : ℝ) : 0 ≤ avgBlockEta b q γ := by
  unfold avgBlockEta
  have h1 : (1 : ℝ) ≤ ((b ^ (3 * q * q + 2 * q) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow _ b (by omega)
  have hinv : ((b ^ (3 * q * q + 2 * q) : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have h2 : 1 - ‖aStarAvg b q γ‖ ≤ 1 := by linarith [norm_nonneg (aStarAvg b q γ)]
  have hinv0 : (0 : ℝ) ≤ ((b ^ (3 * q * q + 2 * q) : ℕ) : ℝ)⁻¹ := by positivity
  nlinarith

lemma avgBlockEta_lt_one (b q : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) :
    avgBlockEta b q γ < 1 := by
  unfold avgBlockEta
  have hrho : ‖aStarAvg b q γ‖ < 1 := aStar_strict_contraction b q hb hq γ hγ
  have hinv : (0 : ℝ) < ((b ^ (3 * q * q + 2 * q) : ℕ) : ℝ)⁻¹ := by positivity
  nlinarith

lemma nat_lt_pow_self (b q : ℕ) (hb : 2 ≤ b) : q < b ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ]
    have h1 : 1 ≤ b ^ q := Nat.one_le_pow q b (by omega)
    nlinarith

/-- Cyclic cube product on `ℤ/b^L ℤ` for the base-`b` digit-sum character `g_L(u) = e(γ s_b(u % b^L))`. -/
noncomputable def cycCubeProd (b q L : ℕ) (γ : ℝ) (y : ℕ) (s : Fin q → ℕ) : ℂ :=
  ∏ ω : Fin q → Bool, conjPow (cubeWeight ω)
    (e (γ * (sb b (((y + ∑ j : Fin q, if ω j then s j else 0) % b ^ L : ℕ) : ℤ) : ℝ)))

lemma norm_cycCubeProd (b q L : ℕ) (γ : ℝ) (y : ℕ) (s : Fin q → ℕ) :
    ‖cycCubeProd b q L γ y s‖ = 1 := by
  unfold cycCubeProd; rw [norm_prod]
  refine Finset.prod_eq_one fun ω _ => by rw [norm_conjPow, norm_e]

/-- **Exact Cyclic Carry-Absorption Lemma (`cyc_sb_block_isolation`)**:
If `(t + 1) * (3 * q) ≤ L`, block `t` of `s` is good, and block `t` of `y₀` is `0`, then
adding `d * b^(t*3q + q)` (`d < b^q`) produces ZERO carry past `(t + 1) * 3 q ≤ L`, so even
AFTER reducing modulo `b^L`, `s_b` changes by **exactly** `s_b(d + ∑ ω_j a*_j) - s_b(∑ ω_j a*_j)`. -/
lemma cyc_sb_block_isolation (b q L t : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q)
    (htL : (t + 1) * (3 * q) ≤ L)
    (s : Fin q → ℕ) (hgood : isGoodBlock b q t s)
    (y₀ : ℕ) (hy₀ : blockVal b (3 * q) t y₀ = 0)
    (d : ℕ) (hd : d < b ^ q) (ω : Fin q → Bool) :
    sb b (((y₀ + d * b ^ (t * (3 * q) + q) + ∑ j : Fin q, if ω j then s j else 0) % b ^ L : ℕ) : ℤ) +
      sb b ((∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) =
    sb b (((y₀ + ∑ j : Fin q, if ω j then s j else 0) % b ^ L : ℕ) : ℤ) +
      sb b ((d + ∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) := by
  set B := 3 * q with hB
  set P := b ^ (t * B) with hP
  set M := b ^ B with hM
  have hPpos : 0 < P := pow_pos (by omega) _
  have hMpos : 0 < M := pow_pos (by omega) _
  have hbqpos : 0 < b ^ q := pow_pos (by omega) _
  set Aω : ℕ := ∑ j : Fin q, if ω j then aStar b q j else 0
  set S_lo : ℕ := y₀ % P + ∑ j : Fin q, if ω j then s j % P else 0
  set S_hi : ℕ := y₀ / (P * M) + ∑ j : Fin q, if ω j then s j / (P * M) else 0
  set c_in : ℕ := S_lo / P
  have hcin_lt : c_in < b ^ q := by
    have hSlo_lt : S_lo < (q + 1) * P := by
      have h1 : y₀ % P < P := Nat.mod_lt y₀ hPpos
      have h2 : (∑ j : Fin q, if ω j then s j % P else 0) ≤ q * P := by
        calc (∑ j : Fin q, if ω j then s j % P else 0)
            ≤ ∑ _j : Fin q, P := Finset.sum_le_sum fun j _ => by
              cases ω j; simp; exact (Nat.mod_lt (s j) hPpos).le
          _ = q * P := by simp
      dsimp only [S_lo]; nlinarith
    have hdiv_le : c_in ≤ q := by
      have : S_lo / P < q + 1 := (Nat.div_lt_iff_lt_mul hPpos).2 hSlo_lt
      omega
    exact lt_of_le_of_lt hdiv_le (nat_lt_pow_self b q hb)
  have hdecomp : ∀ n : ℕ, n = (n / (P * M)) * (P * M) + blockVal b B t n * P + n % P := by
    intro n
    have h1 := Nat.div_add_mod n P
    have h2 := Nat.div_add_mod (n / P) M
    have h3 : (n / P) / M = n / (P * M) := Nat.div_div_eq_div_mul n P M
    unfold blockVal; rw [← hP, ← hM]
    calc n = P * (n / P) + n % P := h1.symm
      _ = P * (M * (n / P / M) + n / P % M) + n % P := by rw [h2]
      _ = (n / (P * M)) * (P * M) + n / P % M * P + n % P := by rw [h3]; ring
  set K := L - (t + 1) * B
  have hL_eq : L = t * B + B + K := by
    have h1 : t * B + B = (t + 1) * B := by ring
    dsimp only [K]; omega
  have hbL_eq : b ^ L = (P * M) * b ^ K := by
    rw [hL_eq, pow_add, pow_add, ← hP, ← hM]
  have hval : ∀ x : ℕ, x < b ^ q →
      sb b (((y₀ + x * b ^ (t * B + q) + ∑ j : Fin q, if ω j then s j else 0) % b ^ L : ℕ) : ℤ) =
        sb b ((S_hi % b ^ K : ℕ) : ℤ) + sb b ((x + Aω : ℕ) : ℤ) + sb b (c_in : ℤ) +
          sb b ((S_lo % P : ℕ) : ℤ) := by
    intro x hx
    have hsum_eq : y₀ + x * b ^ (t * B + q) + (∑ j : Fin q, if ω j then s j else 0) =
        (S_hi * M + ((x + Aω) * b ^ q + c_in)) * P + S_lo % P := by
      have hy0_eq := hdecomp y₀
      rw [hy₀, zero_mul, add_zero] at hy0_eq
      have hs_eq : (∑ j : Fin q, if ω j then s j else 0) =
          (∑ j : Fin q, if ω j then s j / (P * M) else 0) * (P * M) +
          (Aω * b ^ q) * P +
          ∑ j : Fin q, if ω j then s j % P else 0 := by
        have hterm : ∀ j : Fin q, (if ω j then s j else 0) =
            (if ω j then s j / (P * M) else 0) * (P * M) +
            (if ω j then aStar b q j else 0) * b ^ q * P +
            (if ω j then s j % P else 0) := by
          intro j; cases ω j
          · simp
          · simp only [↓reduceIte]
            have hj := hdecomp (s j); rw [hgood j] at hj; linarith
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
      have hpow : b ^ (t * B + q) = b ^ q * P := by rw [pow_add, mul_comm]
      have hSlo_dm : c_in * P + S_lo % P = S_lo := by
        dsimp only [c_in]; rw [mul_comm]; exact Nat.div_add_mod S_lo P
      dsimp only [S_hi, S_lo] at hSlo_dm ⊢
      rw [hpow, hs_eq]; nlinarith
    have hmid_lt : (x + Aω) * b ^ q + c_in < M := by
      have hAω_le : Aω ≤ b ^ (q - 1) := aStar_subsum_le b q hb hq ω
      have hbq1 : b ^ (q - 1) ≤ b ^ q := Nat.pow_le_pow_right (by omega) (Nat.sub_le q 1)
      have hxA : x + Aω < 2 * b ^ q := by omega
      have h2b : 2 * b ^ q ≤ b ^ (2 * q) := by
        have h1 : 2 ≤ b ^ q := by
          calc 2 ≤ b := hb
            _ = b ^ 1 := (pow_one b).symm
            _ ≤ b ^ q := Nat.pow_le_pow_right (by omega) hq
        calc 2 * b ^ q ≤ b ^ q * b ^ q := Nat.mul_le_mul_right _ h1
          _ = b ^ (2 * q) := by rw [← pow_add, two_mul]
      have hxA2 : x + Aω + 1 ≤ b ^ (2 * q) := by omega
      have hM_eq : M = b ^ (2 * q) * b ^ q := by rw [hM, hB, ← pow_add]; congr 1; omega
      rw [hM_eq]
      calc (x + Aω) * b ^ q + c_in < (x + Aω) * b ^ q + b ^ q := Nat.add_lt_add_left hcin_lt _
        _ = (x + Aω + 1) * b ^ q := by ring
        _ ≤ b ^ (2 * q) * b ^ q := Nat.mul_le_mul_right _ hxA2
    -- Reduce modulo `b^L = (P * M) * b^K`: only `S_hi` is reduced mod `b^K`!
    have hrem_PM : ((x + Aω) * b ^ q + c_in) * P + S_lo % P < P * M := by
      calc ((x + Aω) * b ^ q + c_in) * P + S_lo % P
          < ((x + Aω) * b ^ q + c_in) * P + P := Nat.add_lt_add_left (Nat.mod_lt S_lo hPpos) _
        _ = (((x + Aω) * b ^ q + c_in) + 1) * P := by ring
        _ ≤ M * P := Nat.mul_le_mul_right P hmid_lt
        _ = P * M := mul_comm M P
    have hmod_bL :
        (y₀ + x * b ^ (t * B + q) + ∑ j : Fin q, if ω j then s j else 0) % b ^ L =
        ((S_hi % b ^ K) * M + ((x + Aω) * b ^ q + c_in)) * P + S_lo % P := by
      rw [hsum_eq, hbL_eq]
      have hdmK := Nat.div_add_mod S_hi (b ^ K)
      have hrew : (S_hi * M + ((x + Aω) * b ^ q + c_in)) * P + S_lo % P =
          ((P * M) * b ^ K) * (S_hi / b ^ K) +
          (((S_hi % b ^ K) * M + ((x + Aω) * b ^ q + c_in)) * P + S_lo % P) := by
        have h1 : S_hi = b ^ K * (S_hi / b ^ K) + S_hi % b ^ K := hdmK.symm
        conv_lhs => rw [h1]
        ring
      have hlt_bL : ((S_hi % b ^ K) * M + ((x + Aω) * b ^ q + c_in)) * P + S_lo % P < (P * M) * b ^ K := by
        have hKpos : 0 < b ^ K := pow_pos (by omega) K
        calc ((S_hi % b ^ K) * M + ((x + Aω) * b ^ q + c_in)) * P + S_lo % P
            = (S_hi % b ^ K) * (P * M) + (((x + Aω) * b ^ q + c_in) * P + S_lo % P) := by ring
          _ < (S_hi % b ^ K) * (P * M) + P * M := Nat.add_lt_add_left hrem_PM _
          _ = (S_hi % b ^ K + 1) * (P * M) := by ring
          _ ≤ b ^ K * (P * M) := Nat.mul_le_mul_right _ (Nat.mod_lt S_hi hKpos)
          _ = (P * M) * b ^ K := mul_comm _ _
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_bL]
    rw [hmod_bL]
    have hsplit1 := sb_split_pow b hb (t * B)
      (((S_hi % b ^ K) * M + ((x + Aω) * b ^ q + c_in)) * P + S_lo % P)
    rw [← hP, mul_comm _ P, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt S_lo hPpos),
      Nat.mul_add_div hPpos, Nat.div_eq_of_lt (Nat.mod_lt S_lo hPpos), add_zero] at hsplit1
    have hsplit2 := sb_split_pow b hb B ((S_hi % b ^ K) * M + ((x + Aω) * b ^ q + c_in))
    rw [← hM, mul_comm (S_hi % b ^ K) M, Nat.mul_add_mod, Nat.mod_eq_of_lt hmid_lt,
      Nat.mul_add_div hMpos, Nat.div_eq_of_lt hmid_lt, add_zero] at hsplit2
    have hsplit3 := sb_split_pow b hb q ((x + Aω) * b ^ q + c_in)
    rw [mul_comm (x + Aω), Nat.mul_add_mod, Nat.mod_eq_of_lt hcin_lt,
      Nat.mul_add_div hbqpos, Nat.div_eq_of_lt hcin_lt, add_zero] at hsplit3
    rw [mul_comm _ P, hsplit1, mul_comm (S_hi % b ^ K) M, hsplit2, mul_comm (x + Aω), hsplit3]; ring
  have h1 := hval d hd
  have h2 := hval 0 hbqpos
  simp only [zero_mul, add_zero, zero_add] at h2
  omega

lemma cycCubeProd_block_step (b q L t : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q)
    (htL : (t + 1) * (3 * q) ≤ L) (γ : ℝ)
    (s : Fin q → ℕ) (hgood : isGoodBlock b q t s)
    (y₀ : ℕ) (hy₀ : blockVal b (3 * q) t y₀ = 0)
    (d : ℕ) (hd : d < b ^ q) :
    cycCubeProd b q L γ (y₀ + d * b ^ (t * (3 * q) + q)) s =
      cycCubeProd b q L γ y₀ s *
        starRingEnd ℂ (cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) 0 (fun j => (aStar b q j : ℤ))) *
        cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) (d : ℤ) (fun j => (aStar b q j : ℤ)) := by
  unfold cycCubeProd cubeProdZ
  rw [map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω _ => ?_
  have hiso := cyc_sb_block_isolation b q L t hb hq htL s hgood y₀ hy₀ d hd ω
  have hcast_a : (∑ j : Fin q, if ω j then (aStar b q j : ℤ) else 0) =
      ((∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) := by
    push_cast; refine Finset.sum_congr rfl fun j _ => by cases ω j <;> simp
  rw [hcast_a, zero_add]
  have hadd3 : (d : ℤ) + ((∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) =
      ((d + ∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) := by push_cast; rfl
  rw [hadd3]
  simp only [conjPow_e, ← e_neg, ← e_add]
  congr 1
  have hisoR : (sb b (((y₀ + d * b ^ (t * (3 * q) + q) + ∑ j : Fin q, if ω j then s j else 0) % b ^ L : ℕ) : ℤ) : ℝ) +
      (sb b ((∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) : ℝ) =
    (sb b (((y₀ + ∑ j : Fin q, if ω j then s j else 0) % b ^ L : ℕ) : ℤ) : ℝ) +
      (sb b ((d + ∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) : ℝ) := by
    exact_mod_cast hiso
  have hmul := congr_arg (fun z : ℝ => (-1) ^ cubeWeight ω * (γ * z)) hisoR
  simp only [mul_add] at hmul
  linarith

-- Block manipulation helpers (compact)
lemma blockVal_add_mul_pow_ne (b B t t₀ y₀ v₀ : ℕ) (hb : 2 ≤ b)
    (hy₀ : blockVal b B t₀ y₀ = 0) (hv₀ : v₀ < b ^ B) (hne : t ≠ t₀) :
    blockVal b B t (y₀ + v₀ * b ^ (t₀ * B)) = blockVal b B t y₀ := by
  have hPpos : 0 < b ^ (t * B) := pow_pos (by omega) _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (t + 1) * B ≤ t₀ * B := Nat.mul_le_mul_right B hlt
    have hpow : b ^ (t₀ * B) = b ^ (t * B) * (b ^ B * b ^ (t₀ * B - (t + 1) * B)) := by
      rw [← pow_add, ← pow_add]; congr 1
      have : t * B + (B + (t₀ * B - (t + 1) * B)) = (t + 1) * B + (t₀ * B - (t + 1) * B) := by
        rw [Nat.add_mul, one_mul]; omega
      omega
    unfold blockVal
    rw [hpow, show v₀ * (b ^ (t * B) * (b ^ B * b ^ (t₀ * B - (t + 1) * B))) =
      b ^ (t * B) * (b ^ B * (v₀ * b ^ (t₀ * B - (t + 1) * B))) by ring,
      Nat.add_mul_div_left _ _ hPpos, Nat.add_mul_mod_self_left]
  · have hP0pos : 0 < b ^ (t₀ * B) := pow_pos (by omega) _
    have hQpos : 0 < b ^ ((t₀ + 1) * B) := pow_pos (by omega) _
    have hQeq : b ^ ((t₀ + 1) * B) = b ^ (t₀ * B) * b ^ B := by rw [Nat.add_mul, one_mul, pow_add]
    have hy0_decomp : y₀ = b ^ ((t₀ + 1) * B) * (y₀ / b ^ ((t₀ + 1) * B)) + y₀ % b ^ (t₀ * B) := by
      have h1 := Nat.div_add_mod y₀ (b ^ (t₀ * B))
      have h2 := Nat.div_add_mod (y₀ / b ^ (t₀ * B)) (b ^ B)
      have h3 : (y₀ / b ^ (t₀ * B)) / b ^ B = y₀ / b ^ ((t₀ + 1) * B) := by
        rw [Nat.div_div_eq_div_mul, ← hQeq]
      unfold blockVal at hy₀; rw [hy₀, add_zero, h3] at h2
      calc y₀ = b ^ (t₀ * B) * (y₀ / b ^ (t₀ * B)) + y₀ % b ^ (t₀ * B) := h1.symm
        _ = b ^ (t₀ * B) * (b ^ B * (y₀ / b ^ ((t₀ + 1) * B))) + y₀ % b ^ (t₀ * B) := by rw [← h2]
        _ = b ^ ((t₀ + 1) * B) * (y₀ / b ^ ((t₀ + 1) * B)) + y₀ % b ^ (t₀ * B) := by rw [hQeq]; ring
    have hrem_lt : v₀ * b ^ (t₀ * B) + y₀ % b ^ (t₀ * B) < b ^ ((t₀ + 1) * B) := by
      rw [hQeq]
      calc v₀ * b ^ (t₀ * B) + y₀ % b ^ (t₀ * B)
          < v₀ * b ^ (t₀ * B) + b ^ (t₀ * B) := Nat.add_lt_add_left (Nat.mod_lt y₀ hP0pos) _
        _ = (v₀ + 1) * b ^ (t₀ * B) := by ring
        _ ≤ b ^ B * b ^ (t₀ * B) := Nat.mul_le_mul_right _ hv₀
        _ = b ^ (t₀ * B) * b ^ B := mul_comm _ _
    have hdiv_eq : (y₀ + v₀ * b ^ (t₀ * B)) / b ^ ((t₀ + 1) * B) = y₀ / b ^ ((t₀ + 1) * B) := by
      conv_lhs => rw [hy0_decomp]
      rw [add_assoc, add_comm (y₀ % b ^ (t₀ * B)), Nat.mul_add_div hQpos, Nat.div_eq_of_lt hrem_lt, add_zero]
    have hle : (t₀ + 1) * B ≤ t * B := Nat.mul_le_mul_right B hgt
    have hpow : b ^ (t * B) = b ^ ((t₀ + 1) * B) * b ^ (t * B - (t₀ + 1) * B) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    unfold blockVal
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_eq]

lemma blockVal_fromBlocks_zero_of_not_mem (b B T : ℕ) (hb : 2 ≤ b)
    (S : Finset (Fin T)) (blk : Fin T → ℕ)
    (hblk : ∀ t ∈ S, blk t < b ^ B) (y₀ : ℕ) (hy₀ : ∀ t ∈ S, blockVal b B t.val y₀ = 0)
    (t₀ : Fin T) (ht₀ : t₀ ∉ S) (ht₀y : blockVal b B t₀.val y₀ = 0) :
    blockVal b B t₀.val (y₀ + ∑ t ∈ S, blk t * b ^ (t.val * B)) = 0 := by
  induction S using Finset.induction_on generalizing y₀ with
  | empty => simpa using ht₀y
  | @insert a S' ha ih =>
    have ha_ne : t₀ ≠ a := fun h => ht₀ (h ▸ mem_insert_self a S')
    have ht₀' : t₀ ∉ S' := fun h => ht₀ (mem_insert_of_mem h)
    rw [Finset.sum_insert ha, ← add_assoc]
    apply ih (fun t ht => hblk t (mem_insert_of_mem ht)) (y₀ + blk a * b ^ (a.val * B))
    · intro t ht
      have hta : t.val ≠ a.val := fun h => ha (Fin.ext h ▸ ht)
      rw [blockVal_add_mul_pow_ne b B t.val a.val y₀ (blk a) hb
        (hy₀ a (mem_insert_self a S')) (hblk a (mem_insert_self a S')) hta]
      exact hy₀ t (mem_insert_of_mem ht)
    · exact ht₀'
    · rw [blockVal_add_mul_pow_ne b B t₀.val a.val y₀ (blk a) hb
        (hy₀ a (mem_insert_self a S')) (hblk a (mem_insert_self a S')) (Fin.val_ne_of_ne ha_ne)]
      exact ht₀y

lemma fromBlocks_lt (b B : ℕ) (hb : 2 ≤ b) :
    ∀ (T : ℕ) (blk : Fin T → ℕ), (∀ t, blk t < b ^ B) → fromBlocks b B T blk < b ^ (T * B)
  | 0, _, _ => by simp [fromBlocks]
  | T + 1, blk, hblk => by
    unfold fromBlocks; rw [Fin.sum_univ_castSucc]
    have hih := fromBlocks_lt b B hb T (fun i => blk i.castSucc) (fun i => hblk i.castSucc)
    simp only [Fin.val_castSucc, Fin.val_last]
    have hpow : b ^ ((T + 1) * B) = b ^ B * b ^ (T * B) := by rw [Nat.add_mul, one_mul, pow_add, mul_comm]
    rw [hpow]
    calc (∑ i : Fin T, blk i.castSucc * b ^ (i.val * B)) + blk (Fin.last T) * b ^ (T * B)
        < b ^ (T * B) + blk (Fin.last T) * b ^ (T * B) := Nat.add_lt_add_right hih _
      _ = (blk (Fin.last T) + 1) * b ^ (T * B) := by ring
      _ ≤ b ^ B * b ^ (T * B) := Nat.mul_le_mul_right _ (hblk (Fin.last T))

lemma blockVal_fromBlocks (b B T : ℕ) (hb : 2 ≤ b) (blk : Fin T → ℕ)
    (hblk : ∀ t, blk t < b ^ B) (t₀ : Fin T) :
    blockVal b B t₀.val (fromBlocks b B T blk) = blk t₀ := by
  unfold fromBlocks
  rw [← Finset.add_sum_erase Finset.univ _ (mem_univ t₀), add_comm]
  set rest := ∑ t ∈ Finset.univ.erase t₀, blk t * b ^ (t.val * B)
  have hrest_zero : blockVal b B t₀.val rest = 0 := by
    simpa [rest] using blockVal_fromBlocks_zero_of_not_mem b B T hb (Finset.univ.erase t₀) blk
      (fun t _ => hblk t) 0 (fun t _ => by simp [blockVal]) t₀ (notMem_erase t₀ _) (by simp [blockVal])
  have hPpos : 0 < b ^ (t₀.val * B) := pow_pos (by omega) _
  have hQeq : b ^ ((t₀.val + 1) * B) = b ^ (t₀.val * B) * b ^ B := by rw [Nat.add_mul, one_mul, pow_add]
  have hrest_decomp : rest = b ^ ((t₀.val + 1) * B) * (rest / b ^ ((t₀.val + 1) * B)) +
      rest % b ^ (t₀.val * B) := by
    have h1 := Nat.div_add_mod rest (b ^ (t₀.val * B))
    have h2 := Nat.div_add_mod (rest / b ^ (t₀.val * B)) (b ^ B)
    have h3 : (rest / b ^ (t₀.val * B)) / b ^ B = rest / b ^ ((t₀.val + 1) * B) := by
      rw [Nat.div_div_eq_div_mul, ← hQeq]
    unfold blockVal at hrest_zero; rw [hrest_zero, add_zero, h3] at h2
    calc rest = b ^ (t₀.val * B) * (rest / b ^ (t₀.val * B)) + rest % b ^ (t₀.val * B) := h1.symm
      _ = b ^ (t₀.val * B) * (b ^ B * (rest / b ^ ((t₀.val + 1) * B))) + rest % b ^ (t₀.val * B) := by rw [← h2]
      _ = b ^ ((t₀.val + 1) * B) * (rest / b ^ ((t₀.val + 1) * B)) + rest % b ^ (t₀.val * B) := by rw [hQeq]; ring
  unfold blockVal; conv_lhs => rw [hrest_decomp]
  rw [show b ^ ((t₀.val + 1) * B) * (rest / b ^ ((t₀.val + 1) * B)) + rest % b ^ (t₀.val * B) +
      blk t₀ * b ^ (t₀.val * B) =
      b ^ (t₀.val * B) * (b ^ B * (rest / b ^ ((t₀.val + 1) * B)) + blk t₀) +
      rest % b ^ (t₀.val * B) by rw [hQeq]; ring,
    Nat.mul_add_div hPpos, Nat.div_eq_of_lt (Nat.mod_lt rest hPpos), add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (hblk t₀)]

lemma fromBlocks_toBlocks (b B : ℕ) (hb : 2 ≤ b) :
    ∀ (T n : ℕ), n < b ^ (T * B) → fromBlocks b B T (fun t => blockVal b B t.val n) = n
  | 0, n, hn => by simp only [zero_mul, pow_zero, Nat.lt_one_iff] at hn; simp [fromBlocks, hn]
  | T + 1, n, hn => by
    unfold fromBlocks; rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hPpos : 0 < b ^ (T * B) := pow_pos (by omega) _
    have hih := fromBlocks_toBlocks b B hb T (n % b ^ (T * B)) (Nat.mod_lt n hPpos)
    have hcongr : (∑ i : Fin T, blockVal b B i.val n * b ^ (i.val * B)) =
        ∑ i : Fin T, blockVal b B i.val (n % b ^ (T * B)) * b ^ (i.val * B) := by
      refine Finset.sum_congr rfl fun i _ => ?_; congr 1; unfold blockVal
      have hle : (i.val + 1) * B ≤ T * B := Nat.mul_le_mul_right B i.isLt
      have hpow : b ^ (T * B) = b ^ (i.val * B) * (b ^ B * b ^ (T * B - (i.val + 1) * B)) := by
        rw [← pow_add, ← pow_add]; congr 1
        have : i.val * B + (B + (T * B - (i.val + 1) * B)) =
            (i.val + 1) * B + (T * B - (i.val + 1) * B) := by rw [Nat.add_mul, one_mul]; omega
        omega
      rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
    unfold fromBlocks at hih; rw [hcongr, hih]
    have hdiv_lt : n / b ^ (T * B) < b ^ B := by
      rw [Nat.div_lt_iff_lt_mul hPpos, ← pow_add]; simpa [Nat.add_mul, one_mul, add_comm] using hn
    unfold blockVal; rw [Nat.mod_eq_of_lt hdiv_lt, mul_comm _ (b ^ (T * B)), add_comm]
    exact Nat.div_add_mod n (b ^ (T * B))

lemma sum_range_pow_mul_eq_sum_piFinset {M : Type*} [AddCommMonoid M]
    (b B T : ℕ) (hb : 2 ≤ b) (f : ℕ → M) :
    ∑ n ∈ range (b ^ (T * B)), f n =
      ∑ blk ∈ Fintype.piFinset (fun _ : Fin T => range (b ^ B)), f (fromBlocks b B T blk) := by
  refine Finset.sum_bij (fun n _ => fun t : Fin T => blockVal b B t.val n) ?_ ?_ ?_ ?_
  · intro n _; rw [Fintype.mem_piFinset]; intro t; exact mem_range.2 (Nat.mod_lt _ (pow_pos (by omega) B))
  · intro n₁ hn₁ n₂ hn₂ heq
    rw [← fromBlocks_toBlocks b B hb T n₁ (mem_range.1 hn₁),
      ← fromBlocks_toBlocks b B hb T n₂ (mem_range.1 hn₂), heq]
  · intro blk hblk; rw [Fintype.mem_piFinset] at hblk
    refine ⟨fromBlocks b B T blk, mem_range.2 (fromBlocks_lt b B hb T blk (fun t => mem_range.1 (hblk t))), ?_⟩
    funext t; exact blockVal_fromBlocks b B T hb blk (fun t' => mem_range.1 (hblk t')) t
  · intro n hn; rw [fromBlocks_toBlocks b B hb T n (mem_range.1 hn)]

lemma sum_piFinset_update {α : Type*} [Fintype α] [DecidableEq α] {M : Type*} [AddCommMonoid M]
    (s : α → Finset ℕ) (t₀ : α) (A : Finset ℕ) (ht₀ : s t₀ = {0}) (f : (α → ℕ) → M) :
    ∑ g ∈ Fintype.piFinset (Function.update s t₀ A), f g =
      ∑ v ∈ A, ∑ g ∈ Fintype.piFinset s, f (Function.update g t₀ v) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ => Function.update p.2 t₀ p.1) ?_ ?_ ?_ ?_).symm
  · intro ⟨v, g⟩ hp; rw [Finset.mem_product, Fintype.mem_piFinset] at hp; rw [Fintype.mem_piFinset]
    intro t; by_cases ht : t = t₀
    · subst ht; simp [hp.1]
    · simp [ht, hp.2 t]
  · intro ⟨v₁, g₁⟩ hp₁ ⟨v₂, g₂⟩ hp₂ heq
    rw [Finset.mem_product, Fintype.mem_piFinset] at hp₁ hp₂
    refine Prod.ext (by simpa using congr_fun heq t₀) ?_
    funext t; by_cases ht : t = t₀
    · subst ht
      have h1 : g₁ t ∈ ({0} : Finset ℕ) := ht₀ ▸ hp₁.2 t
      have h2 : g₂ t ∈ ({0} : Finset ℕ) := ht₀ ▸ hp₂.2 t
      simp only [mem_singleton] at h1 h2; dsimp only; rw [h1, h2]
    · simpa [ht] using congr_fun heq t
  · intro h hh; rw [Fintype.mem_piFinset] at hh
    refine ⟨(h t₀, Function.update h t₀ 0), ?_, ?_⟩
    · rw [Finset.mem_product, Fintype.mem_piFinset]
      refine ⟨by simpa using hh t₀, fun t => ?_⟩
      by_cases ht : t = t₀
      · subst ht; simp [ht₀]
      · simpa [ht] using hh t
    · funext t; by_cases ht : t = t₀ <;> simp [ht]
  · intro _ _; rfl

lemma cyc_multi_block_cube_decay_aux (b q L T : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q)
    (hTL : T * (3 * q) ≤ L) (γ : ℝ) (s : Fin q → ℕ) (S : Finset (Fin T)) :
    ∀ (y₀ : ℕ), (∀ t ∈ S, blockVal b (3 * q) t.val y₀ = 0) →
      ‖∑ blk ∈ Fintype.piFinset (fun t : Fin T => if t ∈ S then range (b ^ (3 * q)) else {0}),
          cycCubeProd b q L γ (y₀ + ∑ t ∈ S, blk t * b ^ (t.val * (3 * q))) s‖ ≤
        ∏ t ∈ S, (((b ^ (3 * q) : ℕ) : ℝ) *
          (if isGoodBlock b q t.val s then blockTheta b q γ else 1)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro y₀ _
    have hsing : Fintype.piFinset (fun _ : Fin T => ({0} : Finset ℕ)) = {fun _ => 0} := by
      ext g; simp [funext_iff]
    simp only [notMem_empty, ↓reduceIte, hsing, sum_singleton, sum_empty, add_zero, prod_empty]
    rw [norm_cycCubeProd]
  | @insert t₀ S' ht₀ ih =>
    intro y₀ hy₀
    set fS : Fin T → Finset ℕ := fun t => if t ∈ S' then range (b ^ (3 * q)) else {0}
    have hfS_upd : (fun t : Fin T => if t ∈ insert t₀ S' then range (b ^ (3 * q)) else {0}) =
        Function.update fS t₀ (range (b ^ (3 * q))) := by
      funext t; by_cases ht : t = t₀
      · subst ht; simp
      · simp [fS, ht]
    have hfS_t0 : fS t₀ = {0} := by simp [fS, ht₀]
    rw [hfS_upd, sum_piFinset_update fS t₀ (range (b ^ (3 * q))) hfS_t0]
    have hsum_rew : ∀ v ∈ range (b ^ (3 * q)), ∀ blk ∈ Fintype.piFinset fS,
        y₀ + ∑ t ∈ insert t₀ S', Function.update blk t₀ v t * b ^ (t.val * (3 * q)) =
          (y₀ + v * b ^ (t₀.val * (3 * q))) + ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) := by
      intro v _ blk _
      rw [Finset.sum_insert ht₀, Function.update_self]
      have hcongr : ∑ t ∈ S', Function.update blk t₀ v t * b ^ (t.val * (3 * q)) =
          ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) :=
        Finset.sum_congr rfl fun t ht => by
          have hne : t ≠ t₀ := fun h => ht₀ (h ▸ ht)
          rw [Function.update_of_ne hne]
      rw [hcongr]; ring
    have hrewrite :
        ∑ v ∈ range (b ^ (3 * q)), ∑ blk ∈ Fintype.piFinset fS,
          cycCubeProd b q L γ (y₀ + ∑ t ∈ insert t₀ S', Function.update blk t₀ v t * b ^ (t.val * (3 * q))) s =
        ∑ v ∈ range (b ^ (3 * q)), ∑ blk ∈ Fintype.piFinset fS,
          cycCubeProd b q L γ ((y₀ + v * b ^ (t₀.val * (3 * q))) + ∑ t ∈ S', blk t * b ^ (t.val * (3 * q))) s :=
      Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun blk hblk => by rw [hsum_rew v hv blk hblk]
    rw [hrewrite, Finset.prod_insert ht₀]
    set P_S : ℝ := ∏ t ∈ S', (((b ^ (3 * q) : ℕ) : ℝ) *
      (if isGoodBlock b q t.val s then blockTheta b q γ else 1))
    have hinner_bound : ∀ v ∈ range (b ^ (3 * q)),
        ‖∑ blk ∈ Fintype.piFinset fS,
          cycCubeProd b q L γ ((y₀ + v * b ^ (t₀.val * (3 * q))) + ∑ t ∈ S', blk t * b ^ (t.val * (3 * q))) s‖ ≤ P_S := by
      intro v hv; apply ih (y₀ + v * b ^ (t₀.val * (3 * q)))
      intro t ht
      have hne : t.val ≠ t₀.val := fun h => ht₀ (Fin.ext h ▸ ht)
      rw [blockVal_add_mul_pow_ne b (3 * q) t.val t₀.val y₀ v hb
        (hy₀ t₀ (mem_insert_self t₀ S')) (mem_range.1 hv) hne]
      exact hy₀ t (mem_insert_of_mem ht)
    by_cases hgood : isGoodBlock b q t₀.val s
    · rw [if_pos hgood]
      have ht0L : (t₀.val + 1) * (3 * q) ≤ L := le_trans (Nat.mul_le_mul_right (3 * q) t₀.isLt) hTL
      set A : Finset ℕ := (range (b ^ q)).image (fun d => d * b ^ q)
      have hinj : ∀ d₁ ∈ range (b ^ q), ∀ d₂ ∈ range (b ^ q), d₁ * b ^ q = d₂ * b ^ q → d₁ = d₂ :=
        fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) q) h
      have hA_sub : A ⊆ range (b ^ (3 * q)) := by
        intro v hv; simp only [A, mem_image, mem_range] at hv ⊢
        rcases hv with ⟨d, hd, rfl⟩
        have h1 : b ^ q * b ^ q ≤ b ^ (3 * q) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
        calc d * b ^ q < b ^ q * b ^ q := Nat.mul_lt_mul_of_pos_right hd (pow_pos (by omega) q)
          _ ≤ b ^ (3 * q) := h1
      rw [← Finset.sum_sdiff hA_sub]
      have hact_eq :
          ∑ v ∈ A, ∑ blk ∈ Fintype.piFinset fS,
            cycCubeProd b q L γ ((y₀ + v * b ^ (t₀.val * (3 * q))) + ∑ t ∈ S', blk t * b ^ (t.val * (3 * q))) s =
          (starRingEnd ℂ (cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) 0 (fun j => (aStar b q j : ℤ))) *
            (((b : ℂ) ^ q) * aStarAvg b q γ)) *
          (∑ blk ∈ Fintype.piFinset fS,
            cycCubeProd b q L γ (y₀ + ∑ t ∈ S', blk t * b ^ (t.val * (3 * q))) s) := by
        rw [Finset.sum_image hinj]
        have hterm : ∀ d ∈ range (b ^ q), ∀ blk ∈ Fintype.piFinset fS,
            cycCubeProd b q L γ ((y₀ + d * b ^ q * b ^ (t₀.val * (3 * q))) +
                ∑ t ∈ S', blk t * b ^ (t.val * (3 * q))) s =
            (starRingEnd ℂ (cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) 0 (fun j => (aStar b q j : ℤ))) *
              cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) (d : ℤ) (fun j => (aStar b q j : ℤ))) *
            cycCubeProd b q L γ (y₀ + ∑ t ∈ S', blk t * b ^ (t.val * (3 * q))) s := by
          intro d hd blk hblk; rw [Fintype.mem_piFinset] at hblk
          have hblk_lt : ∀ t ∈ S', blk t < b ^ (3 * q) := fun t ht => by simpa [fS, ht] using hblk t
          have hzero : blockVal b (3 * q) t₀.val (y₀ + ∑ t ∈ S', blk t * b ^ (t.val * (3 * q))) = 0 :=
            blockVal_fromBlocks_zero_of_not_mem b (3 * q) T hb S' blk hblk_lt y₀
              (fun t ht => hy₀ t (mem_insert_of_mem ht)) t₀ ht₀ (hy₀ t₀ (mem_insert_self t₀ S'))
          have harg : (y₀ + d * b ^ q * b ^ (t₀.val * (3 * q))) + ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) =
              (y₀ + ∑ t ∈ S', blk t * b ^ (t.val * (3 * q))) + d * b ^ (t₀.val * (3 * q) + q) := by
            rw [pow_add]; ring
          rw [harg, cycCubeProd_block_step b q L t₀.val hb hq ht0L γ s hgood _ hzero d (mem_range.1 hd)]
          ring
        have h1 := Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun blk hblk => hterm d hd blk hblk
        rw [h1]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; congr 1
        rw [← Finset.mul_sum]; congr 1; unfold aStarAvg
        have hbq_ne : ((b : ℂ) ^ q) ≠ 0 := pow_ne_zero q (Nat.cast_ne_zero.2 (by omega))
        rw [mul_inv_cancel_left₀ hbq_ne]
      have hact_norm :
          ‖∑ v ∈ A, ∑ blk ∈ Fintype.piFinset fS,
            cycCubeProd b q L γ ((y₀ + v * b ^ (t₀.val * (3 * q))) + ∑ t ∈ S', blk t * b ^ (t.val * (3 * q))) s‖ ≤
          ((b ^ q : ℕ) : ℝ) * ‖aStarAvg b q γ‖ * P_S := by
        rw [hact_eq, norm_mul, norm_mul, Complex.norm_conj, norm_cubeProdZ_e, one_mul,
          norm_mul, norm_pow, Complex.norm_natCast, ← Nat.cast_pow]
        exact mul_le_mul_of_nonneg_left (ih y₀ (fun t ht => hy₀ t (mem_insert_of_mem ht))) (by positivity)
      have hrest_norm :
          ‖∑ v ∈ range (b ^ (3 * q)) \ A, ∑ blk ∈ Fintype.piFinset fS,
            cycCubeProd b q L γ ((y₀ + v * b ^ (t₀.val * (3 * q))) + ∑ t ∈ S', blk t * b ^ (t.val * (3 * q))) s‖ ≤
          (((b ^ (3 * q) : ℕ) : ℝ) - ((b ^ q : ℕ) : ℝ)) * P_S := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun v hv => hinner_bound v (Finset.mem_sdiff.1 hv).1).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hA_sub, Finset.card_range,
          Finset.card_image_of_injOn (fun d₁ h₁ d₂ h₂ h => hinj d₁ h₁ d₂ h₂ h), Finset.card_range,
          Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by omega))]
      have htheta_eq : (((b ^ (3 * q) : ℕ) : ℝ) - ((b ^ q : ℕ) : ℝ)) +
          ((b ^ q : ℕ) : ℝ) * ‖aStarAvg b q γ‖ = ((b ^ (3 * q) : ℕ) : ℝ) * blockTheta b q γ := by
        unfold blockTheta
        have h3q : ((b ^ (3 * q) : ℕ) : ℝ) = ((b ^ (2 * q) : ℕ) : ℝ) * ((b ^ q : ℕ) : ℝ) := by
          exact_mod_cast (show b ^ (3 * q) = b ^ (2 * q) * b ^ q by rw [← pow_add]; congr 1; omega)
        have h2q_ne : ((b ^ (2 * q) : ℕ) : ℝ) ≠ 0 := by positivity
        rw [mul_sub, mul_one, h3q]; field_simp [h2q_ne]; ring
      calc ‖(∑ v ∈ range (b ^ (3 * q)) \ A, _) + (∑ v ∈ A, _)‖
          ≤ ‖∑ v ∈ range (b ^ (3 * q)) \ A, _‖ + ‖∑ v ∈ A, _‖ := norm_add_le _ _
        _ ≤ (((b ^ (3 * q) : ℕ) : ℝ) - ((b ^ q : ℕ) : ℝ)) * P_S +
            ((b ^ q : ℕ) : ℝ) * ‖aStarAvg b q γ‖ * P_S := add_le_add hrest_norm hact_norm
        _ = ((b ^ (3 * q) : ℕ) : ℝ) * blockTheta b q γ * P_S := by rw [← add_mul, htheta_eq]
    · rw [if_neg hgood, mul_one]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ v ∈ range (b ^ (3 * q)),
            ‖∑ blk ∈ Fintype.piFinset fS,
              cycCubeProd b q L γ ((y₀ + v * b ^ (t₀.val * (3 * q))) + ∑ t ∈ S', blk t * b ^ (t.val * (3 * q))) s‖
          ≤ ∑ _v ∈ range (b ^ (3 * q)), P_S := Finset.sum_le_sum fun v hv => hinner_bound v hv
        _ = ((b ^ (3 * q) : ℕ) : ℝ) * P_S := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]

/-- **Arbitrary-`L` Per-Shift Cyclic Cube Decay (`cyc_multi_block_cube_decay`)**:
For EVERY `b ≥ 2`, `q ≥ 1`, `L : ℕ`, `γ : ℝ`, and `s : Fin q → ℕ`, the cyclic cube average on
`ℤ/b^L ℤ` decays exponentially in `goodBlockCount b q (L / (3 * q)) s` with zero boundary error. -/
theorem cyc_multi_block_cube_decay (b q L : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q) (γ : ℝ)
    (s : Fin q → ℕ) :
    ‖((b : ℂ) ^ L)⁻¹ * ∑ y ∈ range (b ^ L), cycCubeProd b q L γ y s‖ ≤
      (blockTheta b q γ) ^ (goodBlockCount b q (L / (3 * q)) s) := by
  set T := L / (3 * q)
  set r := L % (3 * q)
  set L₀ := T * (3 * q)
  have hL_eq : L = L₀ + r := by
    have := Nat.div_add_mod L (3 * q); dsimp only [L₀, T, r]; linarith
  have hTL : T * (3 * q) ≤ L := by omega
  have hpos : (0 : ℝ) < ((b ^ L : ℕ) : ℝ) := by positivity
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, ← Nat.cast_pow, inv_mul_le_iff₀ hpos]
  have hsplit : ∑ y ∈ range (b ^ L), cycCubeProd b q L γ y s =
      ∑ y_hi ∈ range (b ^ r), ∑ y_lo ∈ range (b ^ L₀),
        cycCubeProd b q L γ (y_hi * b ^ L₀ + y_lo) s := by
    rw [← Finset.sum_product']
    refine (Finset.sum_bij (fun p _ => p.1 * b ^ L₀ + p.2) ?_ ?_ ?_ ?_).symm
    · intro ⟨yh, yl⟩ hp; rw [Finset.mem_product, mem_range, mem_range] at hp
      rw [mem_range, hL_eq, pow_add, mul_comm (b ^ L₀)]
      calc yh * b ^ L₀ + yl < yh * b ^ L₀ + b ^ L₀ := Nat.add_lt_add_left hp.2 _
        _ = (yh + 1) * b ^ L₀ := by ring
        _ ≤ b ^ r * b ^ L₀ := Nat.mul_le_mul_right _ hp.1
    · intro ⟨yh1, yl1⟩ hp1 ⟨yh2, yl2⟩ hp2 heq
      rw [Finset.mem_product, mem_range, mem_range] at hp1 hp2
      have hL0pos : 0 < b ^ L₀ := pow_pos (by omega) L₀
      have hq_eq : yh1 = yh2 := by
        have := congr_arg (· / b ^ L₀) heq
        simpa [mul_comm _ (b ^ L₀), Nat.mul_add_div hL0pos, Nat.div_eq_of_lt hp1.2, Nat.div_eq_of_lt hp2.2] using this
      have hr_eq : yl1 = yl2 := by
        have := congr_arg (· % b ^ L₀) heq
        simpa [mul_comm _ (b ^ L₀), Nat.mul_add_mod, Nat.mod_eq_of_lt hp1.2, Nat.mod_eq_of_lt hp2.2] using this
      exact Prod.ext hq_eq hr_eq
    · intro y hy; rw [mem_range] at hy
      have hL0pos : 0 < b ^ L₀ := pow_pos (by omega) L₀
      refine ⟨(y / b ^ L₀, y % b ^ L₀), ?_, by rw [mul_comm, Nat.div_add_mod]⟩
      rw [Finset.mem_product, mem_range, mem_range]
      exact ⟨(Nat.div_lt_iff_lt_mul hL0pos).2 (by rw [← pow_add, add_comm, ← hL_eq]; exact hy), Nat.mod_lt y hL0pos⟩
    · intro _ _; rfl
  rw [hsplit]
  refine (norm_sum_le _ _).trans ?_
  have hhi_bound : ∀ y_hi ∈ range (b ^ r),
      ‖∑ y_lo ∈ range (b ^ L₀), cycCubeProd b q L γ (y_hi * b ^ L₀ + y_lo) s‖ ≤
        ((b ^ L₀ : ℕ) : ℝ) * (blockTheta b q γ) ^ (goodBlockCount b q T s) := by
    intro y_hi _
    rw [show L₀ = T * (3 * q) from rfl, sum_range_pow_mul_eq_sum_piFinset b (3 * q) T hb]
    have hy0 : ∀ t : Fin T, blockVal b (3 * q) t.val (y_hi * b ^ L₀) = 0 := by
      intro t; unfold blockVal
      have hle : (t.val + 1) * (3 * q) ≤ L₀ := Nat.mul_le_mul_right (3 * q) t.isLt
      have hpow : b ^ L₀ = b ^ (t.val * (3 * q)) * (b ^ (3 * q) * b ^ (L₀ - (t.val + 1) * (3 * q))) := by
        rw [← pow_add, ← pow_add]; congr 1
        have : t.val * (3 * q) + (3 * q + (L₀ - (t.val + 1) * (3 * q))) =
            (t.val + 1) * (3 * q) + (L₀ - (t.val + 1) * (3 * q)) := by rw [Nat.add_mul, one_mul]; omega
        omega
      have hPpos : 0 < b ^ (t.val * (3 * q)) := pow_pos (by omega) _
      rw [hpow, show y_hi * (b ^ (t.val * (3 * q)) * (b ^ (3 * q) * b ^ (L₀ - (t.val + 1) * (3 * q)))) =
        b ^ (t.val * (3 * q)) * (b ^ (3 * q) * (y_hi * b ^ (L₀ - (t.val + 1) * (3 * q)))) by ring,
        Nat.mul_div_cancel_left _ hPpos, Nat.mul_mod_right]
    have haux := cyc_multi_block_cube_decay_aux b q L T hb hq hTL γ s Finset.univ (y_hi * b ^ L₀) (fun t _ => hy0 t)
    simp only [mem_univ, ↓reduceIte] at haux
    refine haux.trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    · exact_mod_cast (show (b ^ (3 * q)) ^ T = b ^ L₀ by dsimp only [L₀]; rw [← pow_mul, mul_comm])
    · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 1; unfold goodBlockCount
      refine Finset.card_bij (fun (t : Fin T) _ => t.val) ?_ ?_ ?_
      · intro t ht; simp only [mem_filter, mem_univ, true_and, mem_range] at ht ⊢; exact ⟨t.isLt, ht⟩
      · intro t₁ _ t₂ _ h; exact Fin.ext h
      · intro k hk; simp only [mem_filter, mem_range] at hk; exact ⟨⟨k, hk.1⟩, by simp [hk.2], rfl⟩
  refine (Finset.sum_le_sum hhi_bound).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, ← mul_assoc]
  congr 1
  exact_mod_cast (show b ^ r * b ^ L₀ = b ^ L by rw [← pow_add, add_comm, ← hL_eq])

/-- Exact Gowers `U^t(ℤ/b^L ℤ)` norm to the `2^t`-th power for `g_L(u) = e(γ s_b(u % b^L))`. -/
noncomputable def gowersPow (b t L : ℕ) (γ : ℝ) : ℂ :=
  (((b : ℂ) ^ L) ^ (t + 1))⁻¹ *
    ∑ s ∈ Fintype.piFinset (fun _ : Fin t => range (b ^ L)),
      ∑ y ∈ range (b ^ L), cycCubeProd b t L γ y s

lemma sum_blockTheta_goodBlockCount_all_L (b q L : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q) (γ : ℝ) :
    ∑ s ∈ Fintype.piFinset (fun _ : Fin q => range (b ^ L)),
      (blockTheta b q γ) ^ (goodBlockCount b q (L / (3 * q)) s) =
    ((b ^ L : ℕ) : ℝ) ^ q * (avgBlockEta b q γ) ^ (L / (3 * q)) := by
  set T := L / (3 * q)
  set r := L % (3 * q)
  set L₀ := T * (3 * q)
  have hL_eq : L = L₀ + r := by
    have := Nat.div_add_mod L (3 * q); dsimp only [L₀, T, r]; linarith
  have hL0pos : 0 < b ^ L₀ := pow_pos (by omega) L₀
  -- Split each `s j < b^L` as `s_hi j * b^L₀ + s_lo j` (`s_hi j < b^r`, `s_lo j < b^L₀`).
  have hsplit_s :
      ∑ s ∈ Fintype.piFinset (fun _ : Fin q => range (b ^ L)),
        (blockTheta b q γ) ^ (goodBlockCount b q T s) =
      ∑ s_hi ∈ Fintype.piFinset (fun _ : Fin q => range (b ^ r)),
        ∑ s_lo ∈ Fintype.piFinset (fun _ : Fin q => range (b ^ L₀)),
          (blockTheta b q γ) ^ (goodBlockCount b q T s_lo) := by
    rw [← Finset.sum_product']
    refine (Finset.sum_bij (fun p _ => fun j => p.1 j * b ^ L₀ + p.2 j) ?_ ?_ ?_ ?_).symm
    · intro ⟨sh, sl⟩ hp; rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
      rw [Fintype.mem_piFinset]; intro j; rw [mem_range, hL_eq, pow_add, mul_comm (b ^ L₀)]
      have h1 := mem_range.1 (hp.1 j); have h2 := mem_range.1 (hp.2 j)
      calc sh j * b ^ L₀ + sl j < sh j * b ^ L₀ + b ^ L₀ := Nat.add_lt_add_left h2 _
        _ = (sh j + 1) * b ^ L₀ := by ring
        _ ≤ b ^ r * b ^ L₀ := Nat.mul_le_mul_right _ h1
    · intro ⟨sh1, sl1⟩ hp1 ⟨sh2, sl2⟩ hp2 heq
      rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp1 hp2
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · have := congr_arg (· / b ^ L₀) (congr_fun heq j)
        simpa [mul_comm _ (b ^ L₀), Nat.mul_add_div hL0pos,
          Nat.div_eq_of_lt (mem_range.1 (hp1.2 j)), Nat.div_eq_of_lt (mem_range.1 (hp2.2 j))] using this
      · have := congr_arg (· % b ^ L₀) (congr_fun heq j)
        simpa [mul_comm _ (b ^ L₀), Nat.mul_add_mod,
          Nat.mod_eq_of_lt (mem_range.1 (hp1.2 j)), Nat.mod_eq_of_lt (mem_range.1 (hp2.2 j))] using this
    · intro s hs; rw [Fintype.mem_piFinset] at hs
      refine ⟨(fun j => s j / b ^ L₀, fun j => s j % b ^ L₀), ?_, funext fun j => by rw [mul_comm, Nat.div_add_mod]⟩
      rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
      refine ⟨fun j => mem_range.2 ((Nat.div_lt_iff_lt_mul hL0pos).2
        (by rw [← pow_add, add_comm, ← hL_eq]; exact mem_range.1 (hs j))),
        fun j => mem_range.2 (Nat.mod_lt _ hL0pos)⟩
    · intro ⟨sh, sl⟩ hp; rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
      congr 1; unfold goodBlockCount; congr 1
      refine Finset.filter_congr fun t ht => ?_
      have htlt : t < T := mem_range.1 ht
      unfold isGoodBlock; refine forall_congr' fun j => ?_
      have hbv : blockVal b (3 * q) t (sh j * b ^ L₀ + sl j) = blockVal b (3 * q) t (sl j) := by
        unfold blockVal
        have hle : (t + 1) * (3 * q) ≤ L₀ := Nat.mul_le_mul_right (3 * q) htlt
        have hpow : b ^ L₀ = b ^ (t * (3 * q)) * (b ^ (3 * q) * b ^ (L₀ - (t + 1) * (3 * q))) := by
          rw [← pow_add, ← pow_add]; congr 1
          have : t * (3 * q) + (3 * q + (L₀ - (t + 1) * (3 * q))) =
              (t + 1) * (3 * q) + (L₀ - (t + 1) * (3 * q)) := by rw [Nat.add_mul, one_mul]; omega
          omega
        have hPpos : 0 < b ^ (t * (3 * q)) := pow_pos (by omega) _
        rw [hpow, show sh j * (b ^ (t * (3 * q)) * (b ^ (3 * q) * b ^ (L₀ - (t + 1) * (3 * q)))) + sl j =
          sl j + b ^ (t * (3 * q)) * (b ^ (3 * q) * (sh j * b ^ (L₀ - (t + 1) * (3 * q)))) by ring,
          Nat.add_mul_div_left _ _ hPpos, Nat.add_mul_mod_self_left]
      rw [hbv]
  rw [hsplit_s, Finset.sum_const, nsmul_eq_mul]
  have hcard_hi : (Fintype.piFinset (fun _ : Fin q => range (b ^ r))).card = (b ^ r) ^ q := by
    simp [Fintype.card_piFinset]
  rw [hcard_hi]
  -- Evaluate the inner sum over `range (b^L₀)` via `Finset.prod_univ_sum`.
  have hinner : ∑ s_lo ∈ Fintype.piFinset (fun _ : Fin q => range (b ^ L₀)),
      (blockTheta b q γ) ^ (goodBlockCount b q T s_lo) =
      ((b ^ L₀ : ℕ) : ℝ) ^ q * (avgBlockEta b q γ) ^ T := by
    have hterm : ∀ s : Fin q → ℕ,
        (blockTheta b q γ) ^ (goodBlockCount b q T s) =
          ∏ t : Fin T, (if isGoodBlock b q t.val s then blockTheta b q γ else 1) := by
      intro s; rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]; congr 1
      unfold goodBlockCount
      refine Finset.card_bij (fun (k : ℕ) _ => ⟨k, by rename_i hk; exact mem_range.1 (mem_filter.1 hk).1⟩) ?_ ?_ ?_
      · intro k hk; simp only [mem_filter, mem_range, mem_univ, true_and] at hk ⊢; exact hk.2
      · intro k₁ _ k₂ _ h; exact congr_arg Fin.val h
      · intro t ht; simp only [mem_filter, mem_univ, true_and] at ht
        exact ⟨t.val, mem_filter.2 ⟨mem_range.2 t.isLt, ht⟩, Fin.eta t _⟩
    simp_rw [hterm]
    set B := 3 * q
    set V := Fintype.piFinset (fun _ : Fin q => range (b ^ B))
    let aStarBlk : Fin q → ℕ := fun j => aStar b q j * b ^ q
    have haStar_mem : aStarBlk ∈ V := by
      rw [Fintype.mem_piFinset]; intro j; rw [mem_range]
      have hj_le : aStar b q j ≤ b ^ (q - 1) := by
        simpa using aStar_subsum_le b q hb hq (fun i => decide (i = j))
      have h1 : b ^ (q - 1) < b ^ q := Nat.pow_lt_pow_right (by omega) (by omega)
      have h2 : b ^ q * b ^ q ≤ b ^ (3 * q) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
      calc aStar b q j * b ^ q ≤ b ^ (q - 1) * b ^ q := Nat.mul_le_mul_right _ hj_le
        _ < b ^ q * b ^ q := Nat.mul_lt_mul_of_pos_right h1 (pow_pos (by omega) q)
        _ ≤ b ^ B := h2
    have hbij :
        ∑ s ∈ Fintype.piFinset (fun _ : Fin q => range (b ^ L₀)),
          ∏ t : Fin T, (if isGoodBlock b q t.val s then blockTheta b q γ else 1) =
        ∑ blk ∈ Fintype.piFinset (fun _ : Fin T => V),
          ∏ t : Fin T, (if blk t = aStarBlk then blockTheta b q γ else 1) := by
      refine Finset.sum_bij (fun s _ => fun t j => blockVal b B t.val (s j)) ?_ ?_ ?_ ?_
      · intro s _; rw [Fintype.mem_piFinset]; intro t; rw [Fintype.mem_piFinset]; intro j
        exact mem_range.2 (Nat.mod_lt _ (pow_pos (by omega) B))
      · intro s₁ hs₁ s₂ hs₂ heq; rw [Fintype.mem_piFinset] at hs₁ hs₂; funext j
        rw [← fromBlocks_toBlocks b B hb T (s₁ j) (mem_range.1 (hs₁ j)),
          ← fromBlocks_toBlocks b B hb T (s₂ j) (mem_range.1 (hs₂ j))]
        congr 1; funext t; exact congr_fun (congr_fun heq t) j
      · intro blk hblk; rw [Fintype.mem_piFinset] at hblk
        refine ⟨fun j => fromBlocks b B T (fun t => blk t j), ?_, ?_⟩
        · rw [Fintype.mem_piFinset]; intro j; rw [mem_range]
          exact fromBlocks_lt b B hb T (fun t => blk t j) fun t =>
            mem_range.1 ((Fintype.mem_piFinset.1 (hblk t)) j)
        · funext t j
          exact blockVal_fromBlocks b B T hb (fun t' => blk t' j)
            (fun t' => mem_range.1 ((Fintype.mem_piFinset.1 (hblk t')) j)) t
      · intro s _; refine Finset.prod_congr rfl fun t _ => ?_
        have hiff : isGoodBlock b q t.val s ↔ (fun j => blockVal b B t.val (s j)) = aStarBlk := by
          unfold isGoodBlock; exact funext_iff.symm
        simp only [hiff]
    rw [hbij]
    have hfactor := (Finset.prod_univ_sum (t := fun _ : Fin T => V)
      (f := fun _ v => if v = aStarBlk then blockTheta b q γ else 1)).symm
    rw [hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hVsum : ∑ v ∈ V, (if v = aStarBlk then blockTheta b q γ else 1) =
        ((b ^ (3 * q * q) : ℕ) : ℝ) * avgBlockEta b q γ := by
      rw [← Finset.add_sum_erase V _ haStar_mem, if_pos rfl]
      have hrest : ∑ v ∈ V.erase aStarBlk, (if v = aStarBlk then blockTheta b q γ else 1) =
          ((V.card - 1 : ℕ) : ℝ) := by
        have hc : ∑ v ∈ V.erase aStarBlk, (if v = aStarBlk then blockTheta b q γ else 1) =
            ∑ _v ∈ V.erase aStarBlk, (1 : ℝ) :=
          Finset.sum_congr rfl fun v hv => if_neg (Finset.ne_of_mem_erase hv)
        rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem haStar_mem]
      have hVcard : V.card = b ^ (3 * q * q) := by
        simp only [V, B, Fintype.card_piFinset, Finset.card_range, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, ← pow_mul]
      rw [hrest, hVcard, Nat.cast_sub (Nat.one_le_pow _ b (by omega)), Nat.cast_one]
      unfold blockTheta avgBlockEta
      have hpow_add : ((b ^ (3 * q * q + 2 * q) : ℕ) : ℝ) =
          ((b ^ (3 * q * q) : ℕ) : ℝ) * ((b ^ (2 * q) : ℕ) : ℝ) := by
        exact_mod_cast pow_add b (3 * q * q) (2 * q)
      have hne1 : ((b ^ (3 * q * q) : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ((b ^ (2 * q) : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hpow_add]; field_simp [hne1, hne2]; ring
    rw [hVsum, mul_pow]; congr 1
    exact_mod_cast (show (b ^ (3 * q * q)) ^ T = (b ^ L₀) ^ q by
      dsimp only [L₀]; rw [← pow_mul, ← pow_mul]; congr 1; ring)
  rw [hinner, ← mul_assoc]; congr 1
  have hpow_L : (b ^ r) ^ q * (b ^ L₀) ^ q = (b ^ L) ^ q := by
    rw [← mul_pow, ← pow_add, add_comm, ← hL_eq]
  exact_mod_cast hpow_L

/-- **Theorem 1 (`cyclic_gowers_ut_decay` — Full Arbitrary-`L` `lem:cube` / `PT-H4-017` / `Q11602`)**:
For EVERY base `b ≥ 2`, EVERY Gowers order `t ≥ 1`, and EVERY `γ : ℝ` with `(b - 1)γ ∉ ℤ`,
there exist explicit `L`-independent constants `C_t > 0` and `c_t > 0` such that for **ALL `L : ℕ`**,
`‖gowersPow b t L γ‖ ≤ C_t * (b ^ L) ^ (-c_t)`. -/
theorem cyclic_gowers_ut_decay (b t : ℕ) (hb : 2 ≤ b) (ht : 1 ≤ t) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) :
    ∃ C_t c_t : ℝ, 0 < C_t ∧ 0 < c_t ∧
      ∀ L : ℕ, ‖gowersPow b t L γ‖ ≤ C_t * ((b ^ L : ℕ) : ℝ) ^ (-c_t) := by
  set η := avgBlockEta b t γ
  have hη0 : 0 ≤ η := avgBlockEta_nonneg b t hb γ
  have hη1 : η < 1 := avgBlockEta_lt_one b t hb ht γ hγ
  set η' : ℝ := (1 + η) / 2
  have hη'_pos : 0 < η' := by dsimp only [η']; linarith
  have hη'_lt1 : η' < 1 := by dsimp only [η']; linarith
  have hη_le : η ≤ η' := by dsimp only [η']; linarith
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlogη' : Real.log η' < 0 := Real.log_neg hη'_pos hη'_lt1
  set c_t : ℝ := (-Real.log η') / (3 * (t : ℝ) * Real.log (b : ℝ))
  have hc_pos : 0 < c_t := div_pos (by linarith) (by positivity)
  refine ⟨η'⁻¹, c_t, by positivity, hc_pos, ?_⟩
  intro L
  have hbound_eta : ‖gowersPow b t L γ‖ ≤ η ^ (L / (3 * t)) := by
    unfold gowersPow
    have hsplit_pow : (((b : ℂ) ^ L) ^ (t + 1))⁻¹ =
        (((b : ℂ) ^ L) ^ t)⁻¹ * ((b : ℂ) ^ L)⁻¹ := by
      rw [pow_succ, mul_inv]
    rw [hsplit_pow, mul_assoc, Finset.mul_sum, norm_mul, norm_inv, norm_pow, norm_pow,
      Complex.norm_natCast]
    have hpos : (0 : ℝ) < ((b ^ L : ℕ) : ℝ) ^ t := by positivity
    rw [← Nat.cast_pow, inv_mul_le_iff₀ hpos]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun s _ => cyc_multi_block_cube_decay b t L hb ht γ s).trans_eq ?_
    exact sum_blockTheta_goodBlockCount_all_L b t L hb ht γ
  refine hbound_eta.trans ?_
  have h1 : η ^ (L / (3 * t)) ≤ η' ^ (L / (3 * t)) := pow_le_pow_left₀ hη0 hη_le _
  refine h1.trans ?_
  have hdiv_gt : (L : ℝ) / (3 * (t : ℝ)) - 1 < ((L / (3 * t) : ℕ) : ℝ) := by
    have hdm : L < (L / (3 * t) + 1) * (3 * t) := by
      have h1 := Nat.div_add_mod L (3 * t)
      have h2 := Nat.mod_lt L (by omega : 0 < 3 * t)
      nlinarith
    have hdmR : (L : ℝ) < (((L / (3 * t) : ℕ) : ℝ) + 1) * (3 * (t : ℝ)) := by exact_mod_cast hdm
    have h3t : (0 : ℝ) < 3 * (t : ℝ) := by positivity
    have := (div_lt_iff₀ h3t).2 hdmR
    linarith
  have hlog_le : ((L / (3 * t) : ℕ) : ℝ) * Real.log η' ≤ -Real.log η' + (-c_t) * ((L : ℝ) * Real.log (b : ℝ)) := by
    have hmul := mul_lt_mul_of_neg_right hdiv_gt hlogη'
    have hct_eq : (-c_t) * ((L : ℝ) * Real.log (b : ℝ)) = ((L : ℝ) / (3 * (t : ℝ))) * Real.log η' := by
      dsimp only [c_t]; field_simp [hlogb.ne']
    linarith
  have hexp := Real.exp_le_exp.2 hlog_le
  have hbLpos : (0 : ℝ) < ((b ^ L : ℕ) : ℝ) := by positivity
  have hlogbL : Real.log ((b ^ L : ℕ) : ℝ) = (L : ℝ) * Real.log (b : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [Real.exp_add, Real.exp_neg, Real.exp_log hη'_pos, ← hlogbL, mul_comm (-c_t),
    ← Real.rpow_def_of_pos hbLpos] at hexp
  have hlhs : Real.exp (((L / (3 * t) : ℕ) : ℝ) * Real.log η') = η' ^ (L / (3 * t)) := by
    rw [mul_comm, ← Real.rpow_def_of_pos hη'_pos, Real.rpow_natCast]
  rwa [hlhs] at hexp

/-! ### Block 2: Universal Elementary Monotonicity Carry-Count (`d ≥ 1`) & Truncation -/

/-- Step-growth helper: if `f(y + 1) ≥ f(y) + δ` for `y < Y`, then `f(y₂) ≥ f(y₁) + (y₂ - y₁) * δ`. -/
lemma mono_step_growth (f : ℕ → ℕ) (Y δ : ℕ)
    (hstep : ∀ y, y < Y → f y + δ ≤ f (y + 1)) :
    ∀ y₁ y₂, y₁ ≤ y₂ → y₂ ≤ Y → f y₁ + (y₂ - y₁) * δ ≤ f y₂ := by
  intro y₁ y₂ hle hY
  induction y₂ with
  | zero => have : y₁ = 0 := by omega
            subst this; simp
  | succ n ih =>
    by_cases h1 : y₁ ≤ n
    · have hih := ih h1 (by omega)
      have hs := hstep n (by omega)
      have hsub : n + 1 - y₁ = (n - y₁) + 1 := by omega
      rw [hsub, Nat.add_mul, one_mul]; omega
    · have : y₁ = n + 1 := by omega
      subst this; simp

/-- **Theorem 2 (`mono_mod_bad_card_le`)**:
For ANY strictly increasing `f : ℕ → ℕ` on `[0, Y]` with minimum step `δ ≥ 1`, any modulus
`M ≥ 1`, and any threshold `Δ : ℕ`, the number of `y ∈ range Y` in the carry zone
`f y % M + Δ ≥ M` is at most `(Δ / δ + 1) * ((f Y - f 0) / M + 2)`. -/
theorem mono_mod_bad_card_le (f : ℕ → ℕ) (Y M δ Δ : ℕ) (hM : 1 ≤ M) (hδ : 1 ≤ δ)
    (hstep : ∀ y, y < Y → f y + δ ≤ f (y + 1)) :
    ((range Y).filter (fun y => M ≤ f y % M + Δ)).card ≤
      (Δ / δ + 1) * ((f Y - f 0) / M + 2) := by
  set Bad := (range Y).filter (fun y => M ≤ f y % M + Δ)
  set q₀ := f 0 / M
  set q₁ := f Y / M
  have hMpos : 0 < M := by omega
  have hmono : ∀ y₁ y₂, y₁ ≤ y₂ → y₂ ≤ Y → f y₁ ≤ f y₂ := fun y₁ y₂ hle hY => by
    have := mono_step_growth f Y δ hstep y₁ y₂ hle hY; omega
  have hmaps : ∀ y ∈ Bad, f y / M ∈ Ico q₀ (q₁ + 1) := by
    intro y hy; simp only [Bad, mem_filter, mem_range] at hy
    rw [mem_Ico]
    exact ⟨Nat.div_le_div_right (hmono 0 y (Nat.zero_le y) hy.1.le),
      Nat.lt_succ_of_le (Nat.div_le_div_right (hmono y Y hy.1.le le_rfl))⟩
  -- Fiberwise partition by quotient `q = f y / M ∈ [q₀, q₁]`.
  have hcard_eq : Bad.card = ∑ q ∈ Ico q₀ (q₁ + 1), (Bad.filter (fun y => f y / M = q)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  -- Each fiber has cardinality `≤ Δ / δ + 1`.
  have hfiber : ∀ q ∈ Ico q₀ (q₁ + 1), (Bad.filter (fun y => f y / M = q)).card ≤ Δ / δ + 1 := by
    intro q _
    set F := Bad.filter (fun y => f y / M = q)
    rcases F.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · set ymin := F.min' hne
      have hymin_mem : ymin ∈ F := Finset.min'_mem F hne
      have hsub : F ⊆ Ico ymin (ymin + (Δ / δ + 1)) := by
        intro y hy
        rw [mem_Ico]
        have hle : ymin ≤ y := Finset.min'_le F y hy
        refine ⟨hle, ?_⟩
        simp only [F, Bad, mem_filter, mem_range] at hy hymin_mem
        have hgrow := mono_step_growth f Y δ hstep ymin y hle hy.1.1.le
        have hdm1 : M * q + f ymin % M = f ymin := by
          rw [← hymin_mem.2]; exact Nat.div_add_mod (f ymin) M
        have hdm2 : M * q + f y % M = f y := by
          rw [← hy.2]; exact Nat.div_add_mod (f y) M
        have hmod_lt : f y % M < M := Nat.mod_lt (f y) hMpos
        have hdiff_lt : (y - ymin) * δ < Δ := by omega
        have hdiv : y - ymin ≤ Δ / δ := by
          have : y - ymin < Δ / δ + 1 := by
            rw [Nat.lt_iff_add_one_le]
            by_contra hcon; push_neg at hcon
            have h1 : (Δ / δ + 1) * δ ≤ (y - ymin) * δ := Nat.mul_le_mul_right δ (Nat.le_of_lt_succ hcon)
            have h2 : Δ < (Δ / δ + 1) * δ := by
              have := Nat.div_add_mod Δ δ
              have := Nat.mod_lt Δ (by omega : 0 < δ)
              nlinarith
            omega
          omega
        omega
      exact (Finset.card_le_card hsub).trans (by simp)
  rw [hcard_eq]
  refine (Finset.sum_le_sum hfiber).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, mul_comm]
  refine Nat.mul_le_mul_left (Δ / δ + 1) ?_
  -- Bound `q₁ + 1 - q₀ ≤ (f Y - f 0) / M + 2`.
  have hf0_le : f 0 ≤ f Y := hmono 0 Y (Nat.zero_le Y) le_rfl
  have hdm0 := Nat.div_add_mod (f 0) M
  have hdmY := Nat.div_add_mod (f Y) M
  have hdmD := Nat.div_add_mod (f Y - f 0) M
  have hmod0 := Nat.mod_lt (f 0) hMpos
  have hmodY := Nat.mod_lt (f Y) hMpos
  have hmodD := Nat.mod_lt (f Y - f 0) hMpos
  have hsub : f Y - f 0 + f 0 = f Y := Nat.sub_add_cancel hf0_le
  have hq01 : q₀ ≤ q₁ := Nat.div_le_div_right hf0_le
  have hq_le : q₁ ≤ q₀ + (f Y - f 0) / M + 1 := by
    by_contra hcon; push_neg at hcon
    have h1 : M * (q₀ + (f Y - f 0) / M + 2) ≤ M * q₁ := Nat.mul_le_mul_left M hcon
    dsimp only [q₀, q₁] at h1
    rw [mul_add, mul_add] at h1
    have hsum : f Y = M * (f 0 / M) + f 0 % M + (M * ((f Y - f 0) / M) + (f Y - f 0) % M) := by
      rw [hdm0, hdmD, add_comm, hsub]
    have hlt : f Y < M * (f 0 / M) + M * ((f Y - f 0) / M) + M * 2 := by
      rw [hsum]; omega
    have hle : M * (f Y / M) ≤ f Y := Nat.mul_div_le (f Y) M
    exact absurd (h1.trans hle) (not_le.2 hlt)
  have hstep_q : q₁ + 1 ≤ ((f Y - f 0) / M + 2) + q₀ := by omega
  exact Nat.sub_le_of_le_add hstep_q

/-- Carry-free truncation of `cubeProdZ` for a general integer sequence `F : ℕ → ℕ`:
if `F(y + ∑ ω_j s_j) / b^L = F(y) / b^L` for all `ω`, then `cubeProdZ` at `F` equals
`cubeProdZ` at `F % b^L`. -/
lemma cubeProdZ_seq_trunc_eq (b q L : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q) (γ : ℝ)
    (F : ℕ → ℕ) (y : ℕ) (s : Fin q → ℕ)
    (hsame_q : ∀ ω : Fin q → Bool, F (y + ∑ j : Fin q, if ω j then s j else 0) / b ^ L = F y / b ^ L) :
    cubeProdZ (fun u : ℤ => e (γ * (sb b ((F u.toNat : ℕ) : ℤ) : ℝ))) (y : ℤ) (fun j => (s j : ℤ)) =
    cubeProdZ (fun u : ℤ => e (γ * (sb b (((F u.toNat) % b ^ L : ℕ) : ℤ) : ℝ))) (y : ℤ) (fun j => (s j : ℤ)) := by
  unfold cubeProdZ
  have hterm : ∀ ω : Fin q → Bool,
      conjPow (cubeWeight ω)
        (e (γ * (sb b ((F ((y : ℤ) + ∑ j : Fin q, if ω j then (s j : ℤ) else 0).toNat : ℕ) : ℤ) : ℝ))) =
      e (((-1 : ℝ) ^ cubeWeight ω) * (γ * (sb b ((F y / b ^ L : ℕ) : ℤ) : ℝ))) *
      conjPow (cubeWeight ω)
        (e (γ * (sb b (((F ((y : ℤ) + ∑ j : Fin q, if ω j then (s j : ℤ) else 0).toNat) % b ^ L : ℕ) : ℤ) : ℝ))) := by
    intro ω
    have hsum_cast : ((y : ℤ) + ∑ j : Fin q, if ω j then (s j : ℤ) else 0).toNat =
        y + ∑ j : Fin q, if ω j then s j else 0 := by
      have h1 : (∑ j : Fin q, if ω j then (s j : ℤ) else 0) =
          ((∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) := by
        push_cast; refine Finset.sum_congr rfl fun j _ => by cases ω j <;> simp
      rw [h1]; exact_mod_cast Int.toNat_natCast (y + ∑ j : Fin q, if ω j then s j else 0)
    rw [hsum_cast]
    have hsp := sb_split_pow b hb L (F (y + ∑ j : Fin q, if ω j then s j else 0))
    rw [hsame_q ω] at hsp
    rw [hsp, conjPow_e, conjPow_e, ← e_add]
    congr 1; push_cast; ring
  simp_rw [hterm, Finset.prod_mul_distrib, prod_e_eq_e_sum, ← Finset.sum_mul,
    sum_neg_one_pow_cubeWeight q hq, zero_mul, e_zero, one_mul]

/-- **Theorem 3 (`cubeProdZ_mono_trunc_error`)**:
For ANY strictly increasing `F : ℕ → ℕ` with minimum step `δ ≥ 1`, any shift tuple `s : Fin q → ℕ`
whose max cube displacement satisfies `F(y + ∑ s_j) - F(y) ≤ Δ` for all `y < Y`, replacing `F`
by `F % b^L` in the average of `cubeProdZ` over `y ∈ range Y` incurs error at most
`2 * (Δ / δ + 1) * ((F Y - F 0) / b^L + 2) / Y`. -/
theorem cubeProdZ_mono_trunc_error (b q L Y δ Δ : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q)
    (hY : 1 ≤ Y) (hδ : 1 ≤ δ) (γ : ℝ)
    (F : ℕ → ℕ) (s : Fin q → ℕ)
    (hstep : ∀ y, y < Y → F y + δ ≤ F (y + 1))
    (hmono_all : Monotone F)
    (hdisp : ∀ y, y < Y → F (y + ∑ j : Fin q, s j) ≤ F y + Δ) :
    ‖((Y : ℂ)⁻¹) * ∑ y ∈ range Y,
        cubeProdZ (fun u : ℤ => e (γ * (sb b ((F u.toNat : ℕ) : ℤ) : ℝ))) (y : ℤ) (fun j => (s j : ℤ)) -
      ((Y : ℂ)⁻¹) * ∑ y ∈ range Y,
        cubeProdZ (fun u : ℤ => e (γ * (sb b (((F u.toNat) % b ^ L : ℕ) : ℤ) : ℝ))) (y : ℤ) (fun j => (s j : ℤ))‖ ≤
      2 * (((Δ / δ + 1) * ((F Y - F 0) / b ^ L + 2) : ℕ) : ℝ) / (Y : ℝ) := by
  have hYpos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hbLpos : 0 < b ^ L := pow_pos (by omega) L
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast,
    inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hYpos.le
  set Bad := (range Y).filter (fun y => b ^ L ≤ F y % b ^ L + Δ)
  have hzero : ∀ y ∈ range Y, y ∉ Bad →
      cubeProdZ (fun u : ℤ => e (γ * (sb b ((F u.toNat : ℕ) : ℤ) : ℝ))) (y : ℤ) (fun j => (s j : ℤ)) -
      cubeProdZ (fun u : ℤ => e (γ * (sb b (((F u.toNat) % b ^ L : ℕ) : ℤ) : ℝ))) (y : ℤ) (fun j => (s j : ℤ)) = 0 := by
    intro y hy hnb
    have hlt : F y % b ^ L + Δ < b ^ L := by
      by_contra hc; exact hnb (mem_filter.2 ⟨hy, by omega⟩)
    suffices heq :
        cubeProdZ (fun u : ℤ => e (γ * (sb b ((F u.toNat : ℕ) : ℤ) : ℝ))) (y : ℤ) (fun j => (s j : ℤ)) =
        cubeProdZ (fun u : ℤ => e (γ * (sb b (((F u.toNat) % b ^ L : ℕ) : ℤ) : ℝ))) (y : ℤ) (fun j => (s j : ℤ)) by
      rw [heq, sub_self]
    refine cubeProdZ_seq_trunc_eq b q L hb hq γ F y s fun ω => ?_
    have hSω_le : (∑ j : Fin q, if ω j then s j else 0) ≤ ∑ j : Fin q, s j :=
      Finset.sum_le_sum fun j _ => by cases ω j <;> simp
    have hlo : F y ≤ F (y + ∑ j : Fin q, if ω j then s j else 0) :=
      hmono_all (Nat.le_add_right y _)
    have hhi : F (y + ∑ j : Fin q, if ω j then s j else 0) ≤ F y + Δ :=
      (hmono_all (Nat.add_le_add_left hSω_le y)).trans (hdisp y (mem_range.1 hy))
    have hdm := Nat.div_add_mod (F y) (b ^ L)
    set qy := F y / b ^ L
    have hlo_q : b ^ L * qy ≤ F (y + ∑ j : Fin q, if ω j then s j else 0) := by
      calc b ^ L * qy ≤ b ^ L * qy + F y % b ^ L := Nat.le_add_right _ _
        _ = F y := hdm
        _ ≤ F (y + ∑ j : Fin q, if ω j then s j else 0) := hlo
    have hhi_q : F (y + ∑ j : Fin q, if ω j then s j else 0) < b ^ L * (qy + 1) := by
      calc F (y + ∑ j : Fin q, if ω j then s j else 0) ≤ F y + Δ := hhi
        _ = b ^ L * qy + F y % b ^ L + Δ := congr_arg (· + Δ) hdm.symm
        _ < b ^ L * qy + b ^ L := by omega
        _ = b ^ L * (qy + 1) := by ring
    exact le_antisymm
      (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hbLpos).2 (by rw [mul_comm]; exact hhi_q)))
      ((Nat.le_div_iff_mul_le hbLpos).2 (by rw [mul_comm]; exact hlo_q))
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_subset (Finset.filter_subset _ (range Y)) (fun y hy hnb => by rw [hzero y hy hnb, norm_zero])]
  have h2 : ∑ y ∈ Bad,
      ‖cubeProdZ (fun u : ℤ => e (γ * (sb b ((F u.toNat : ℕ) : ℤ) : ℝ))) (y : ℤ) (fun j => (s j : ℤ)) -
        cubeProdZ (fun u : ℤ => e (γ * (sb b (((F u.toNat) % b ^ L : ℕ) : ℤ) : ℝ))) (y : ℤ) (fun j => (s j : ℤ))‖ ≤
      ∑ _y ∈ Bad, (2 : ℝ) :=
    Finset.sum_le_sum fun y _ => by
      calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_cubeProdZ_e, norm_cubeProdZ_e]
        _ = 2 := by norm_num
  refine h2.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard := mono_mod_bad_card_le F Y (b ^ L) δ Δ (Nat.one_le_pow L b (by omega)) hδ hstep
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by norm_num)

/-! ### Block 3: Universal `d ≥ 2` Degree-Lowering Band-0 / Band-`d` Elimination & `d = 2` Linearization -/

/-- **Band-0 Shift Invariance (`poly_mod_pow_shift_inv`)**:
For EVERY polynomial `P : ℤ[X]` and ANY `k a₀ t M : ℤ`, `P(k(a₀ + t * M)) ≡ P(k a₀) [ZMOD M]`.
Hence the low `μ` base-`b` digits of `P(k(a + y₀ + t b^μ + h))` are 100% independent of `t`. -/
theorem poly_mod_pow_shift_inv (P : ℤ[X]) (k a₀ t M : ℤ) :
    P.eval (k * (a₀ + t * M)) ≡ P.eval (k * a₀) [ZMOD M] := by
  have harg : k * (a₀ + t * M) ≡ k * a₀ [ZMOD M] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-(k * t), by ring⟩
  -- Prove by induction on `P` using `Polynomial.induction_on'`
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]; exact hp.add hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Int.ModEq.mul_left c (harg.pow n)

/-- **Universal Degree-Lowering Mod `M^d` (`poly_deg_lowering_mod_pow`)**:
For ANY polynomial `P : ℤ[X]` of degree `d = P.natDegree` and ANY `k a₀ t M : ℤ`,
replacing `P` by its degree-`≤ d - 1` part plus the binomial tail of `P.leadingCoeff * (k a₀ + k t M)^d`
leaves `P(k(a₀ + t * M))` invariant modulo `M^d` — the leading `t^d` term `a_d k^d t^d M^d`
vanishes identically modulo `M^d`. -/
theorem poly_deg_lowering_mod_pow (P : ℤ[X]) (k a₀ t M : ℤ) :
    P.eval (k * (a₀ + t * M)) ≡
      (P - Polynomial.C P.leadingCoeff * Polynomial.X ^ P.natDegree).eval (k * (a₀ + t * M)) +
        P.leadingCoeff * ((k * (a₀ + t * M)) ^ P.natDegree - (k * t * M) ^ P.natDegree) [ZMOD M ^ P.natDegree] := by
  have heval : P.eval (k * (a₀ + t * M)) =
      (P - Polynomial.C P.leadingCoeff * Polynomial.X ^ P.natDegree).eval (k * (a₀ + t * M)) +
        P.leadingCoeff * (k * (a₀ + t * M)) ^ P.natDegree := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring
  rw [heval, Int.modEq_iff_dvd]
  refine ⟨-(P.leadingCoeff * (k * t) ^ P.natDegree), ?_⟩
  rw [mul_pow]; ring

/-- **Exact Quadratic Band-1 Linearization (`quad_band1_exact_linear`)**:
For ANY quadratic `P : ℤ[X]` (`P.natDegree ≤ 2`, with `a₂ = P.coeff 2`, `a₁ = P.coeff 1`),
`P(k(a₀ + t * M)) = P(k a₀) + (2 * a₂ * k² * a₀ + a₁ * k) * t * M + a₂ * k² * t² * M²`.
Modulo `M²`, the quadratic `t²` term vanishes identically, leaving an **exact linear function of `t`**. -/
theorem quad_band1_exact_linear (P : ℤ[X]) (hdeg : P.natDegree ≤ 2) (k a₀ t M : ℤ) :
    P.eval (k * (a₀ + t * M)) =
      P.eval (k * a₀) + (2 * P.coeff 2 * k ^ 2 * a₀ + P.coeff 1 * k) * t * M +
        P.coeff 2 * k ^ 2 * t ^ 2 * M ^ 2 := by
  have hP_eval : ∀ x : ℤ, P.eval x = P.coeff 2 * x ^ 2 + P.coeff 1 * x + P.coeff 0 := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    simp [Finset.sum_range_succ]; ring
  rw [hP_eval (k * (a₀ + t * M)), hP_eval (k * a₀)]
  ring

/-- **Exact Band-0 / Band-1 Cube Factorization for Quadratics (`quad_cubeProdZ_band_factor`)**:
For any quadratic `P : ℤ[X]` with `P.natDegree ≤ 2`, `M = b^μ`, and `x₀ = a + y₀`, if
`F(t, h) = (P(k(x₀ + t * M + h))).toNat` is nonnegative and carry-free across `M² = b^(2μ)`
for every `ω : Fin q → Bool`, then `cubeProdZ` at `t` factors **exactly** as
`C₀(x₀, s) * cubeProdZ_Band1(t, s)`, where `C₀` is independent of `t` and has `‖C₀‖ = 1`,
and `Band1(t, ω) = (P(k(x₀ + h_ω)) / M + (2 a₂ k² (x₀ + h_ω) + a₁ k) * t) % M` is **linear in `t`**! -/
theorem quad_cubeProdZ_band_factor (b q μ : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q) (γ : ℝ)
    (P : ℤ[X]) (hdeg : P.natDegree ≤ 2) (k x₀ t : ℕ) (s : Fin q → ℕ)
    (hnonneg : ∀ ω : Fin q → Bool, 0 ≤ P.eval ((k * (x₀ + t * b ^ μ + ∑ j : Fin q, if ω j then s j else 0) : ℕ) : ℤ))
    (hnonneg0 : ∀ ω : Fin q → Bool, 0 ≤ P.eval ((k * (x₀ + ∑ j : Fin q, if ω j then s j else 0) : ℕ) : ℤ))
    (hlin_nonneg : ∀ ω : Fin q → Bool,
      0 ≤ 2 * P.coeff 2 * (k : ℤ) ^ 2 * ((x₀ + ∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) +
        P.coeff 1 * (k : ℤ))
    (hsame_hi : ∀ ω : Fin q → Bool,
      (P.eval ((k * (x₀ + t * b ^ μ + ∑ j : Fin q, if ω j then s j else 0) : ℕ) : ℤ)).toNat / b ^ (2 * μ) =
      (P.eval ((k * (x₀ + t * b ^ μ) : ℕ) : ℤ)).toNat / b ^ (2 * μ)) :
    cubeProdZ (fun u : ℤ => e (γ * (sb b (P.eval ((k : ℤ) * u)) : ℝ)))
        ((x₀ + t * b ^ μ : ℕ) : ℤ) (fun j => (s j : ℤ)) =
      (∏ ω : Fin q → Bool, conjPow (cubeWeight ω)
        (e (γ * (sb b (((P.eval ((k * (x₀ + ∑ j : Fin q, if ω j then s j else 0) : ℕ) : ℤ)).toNat % b ^ μ : ℕ) : ℤ) : ℝ)))) *
      (∏ ω : Fin q → Bool, conjPow (cubeWeight ω)
        (e (γ * (sb b (((((P.eval ((k * (x₀ + ∑ j : Fin q, if ω j then s j else 0) : ℕ) : ℤ)).toNat / b ^ μ) +
          (2 * P.coeff 2 * (k : ℤ) ^ 2 * ((x₀ + ∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) +
            P.coeff 1 * (k : ℤ)).toNat * t) % b ^ μ : ℕ) : ℤ) : ℝ)))) := by
  set M := b ^ μ
  have hMpos : 0 < M := pow_pos (by omega) μ
  have hM2_eq : b ^ (2 * μ) = M * M := by dsimp only [M]; rw [two_mul, pow_add]
  unfold cubeProdZ
  rw [← Finset.prod_mul_distrib]
  -- Pull out the constant Band-2 quotient `Q_hi = F(t, 0) / b^(2μ)` whose alternating sum vanishes.
  set Q_hi : ℕ := (P.eval ((k * (x₀ + t * M) : ℕ) : ℤ)).toNat / b ^ (2 * μ)
  have hterm : ∀ ω : Fin q → Bool,
      conjPow (cubeWeight ω)
        (e (γ * (sb b (P.eval ((k : ℤ) * (((x₀ + t * M : ℕ) : ℤ) + ∑ j : Fin q, if ω j then (s j : ℤ) else 0))) : ℝ))) =
      e (((-1 : ℝ) ^ cubeWeight ω) * (γ * (sb b (Q_hi : ℤ) : ℝ))) *
      (conjPow (cubeWeight ω)
        (e (γ * (sb b (((P.eval ((k * (x₀ + ∑ j : Fin q, if ω j then s j else 0) : ℕ) : ℤ)).toNat % M : ℕ) : ℤ) : ℝ))) *
       conjPow (cubeWeight ω)
        (e (γ * (sb b (((((P.eval ((k * (x₀ + ∑ j : Fin q, if ω j then s j else 0) : ℕ) : ℤ)).toNat / M) +
          (2 * P.coeff 2 * (k : ℤ) ^ 2 * ((x₀ + ∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) +
            P.coeff 1 * (k : ℤ)).toNat * t) % M : ℕ) : ℤ) : ℝ)))) := by
    intro ω
    set hω : ℕ := ∑ j : Fin q, if ω j then s j else 0
    have harg : (k : ℤ) * (((x₀ + t * M : ℕ) : ℤ) + ∑ j : Fin q, if ω j then (s j : ℤ) else 0) =
        ((k * (x₀ + t * M + hω) : ℕ) : ℤ) := by
      have h1 : (∑ j : Fin q, if ω j then (s j : ℤ) else 0) = (hω : ℤ) := by
        dsimp only [hω]; push_cast; refine Finset.sum_congr rfl fun j _ => by cases ω j <;> simp
      rw [h1]; push_cast; ring
    rw [harg]
    set Val : ℕ := (P.eval ((k * (x₀ + t * M + hω) : ℕ) : ℤ)).toNat
    set Val0 : ℕ := (P.eval ((k * (x₀ + hω) : ℕ) : ℤ)).toNat
    set Slope : ℕ := (2 * P.coeff 2 * (k : ℤ) ^ 2 * ((x₀ + hω : ℕ) : ℤ) + P.coeff 1 * (k : ℤ)).toNat
    have hVal_cast : (Val : ℤ) = P.eval ((k * (x₀ + t * M + hω) : ℕ) : ℤ) := Int.toNat_of_nonneg (hnonneg ω)
    have hVal0_cast : (Val0 : ℤ) = P.eval ((k * (x₀ + hω) : ℕ) : ℤ) := Int.toNat_of_nonneg (hnonneg0 ω)
    have hSlope_cast : (Slope : ℤ) = 2 * P.coeff 2 * (k : ℤ) ^ 2 * ((x₀ + hω : ℕ) : ℤ) + P.coeff 1 * (k : ℤ) :=
      Int.toNat_of_nonneg (hlin_nonneg ω)
    -- Split `Val` into `Val / M²`, `(Val % M²) / M`, and `Val % M`.
    have hsb1 := sb_split_pow b hb (2 * μ) Val
    have hsb2 := sb_split_pow b hb μ (Val % b ^ (2 * μ))
    have hmod_low : (Val % b ^ (2 * μ)) % M = Val % M := by
      rw [hM2_eq, Nat.mod_mul_right_mod]
    have hdiv_mid : (Val % b ^ (2 * μ)) / M = (Val / M) % M := by
      rw [hM2_eq, Nat.mod_mul_right_div_self]
    have hVal_eq_Z : (Val : ℤ) = (Val0 : ℤ) + (Slope : ℤ) * (t : ℤ) * (M : ℤ) +
        P.coeff 2 * (k : ℤ) ^ 2 * (t : ℤ) ^ 2 * (M : ℤ) ^ 2 := by
      rw [hVal_cast, hVal0_cast, hSlope_cast]
      have hlin := quad_band1_exact_linear P hdeg (k : ℤ) ((x₀ + hω : ℕ) : ℤ) (t : ℤ) (M : ℤ)
      have ha1 : (k : ℤ) * (((x₀ + hω : ℕ) : ℤ) + (t : ℤ) * (M : ℤ)) = ((k * (x₀ + t * M + hω) : ℕ) : ℤ) := by
        push_cast; ring
      have ha2 : (k : ℤ) * ((x₀ + hω : ℕ) : ℤ) = ((k * (x₀ + hω) : ℕ) : ℤ) := by push_cast; ring
      rw [ha1, ha2] at hlin; exact hlin
    -- Band 0: `Val % M = Val0 % M`
    have hband0 : Val % M = Val0 % M := by
      have hmodZ : (Val : ℤ) ≡ (Val0 : ℤ) [ZMOD (M : ℤ)] := by
        rw [hVal_eq_Z, Int.modEq_iff_dvd]
        exact ⟨-((Slope : ℤ) * (t : ℤ) + P.coeff 2 * (k : ℤ) ^ 2 * (t : ℤ) ^ 2 * (M : ℤ)), by ring⟩
      exact Int.natCast_modEq_iff.1 hmodZ
    -- Band 1: `(Val / M) % M = (Val0 / M + Slope * t) % M`
    have hband1 : (Val / M) % M = (Val0 / M + Slope * t) % M := by
      have hmodZ2 : (Val : ℤ) ≡ (Val0 : ℤ) + (Slope : ℤ) * (t : ℤ) * (M : ℤ) [ZMOD ((M * M : ℕ) : ℤ)] := by
        rw [hVal_eq_Z, Int.modEq_iff_dvd]
        exact ⟨-(P.coeff 2 * (k : ℤ) ^ 2 * (t : ℤ) ^ 2), by push_cast; ring⟩
      have hmodN2 : Val % (M * M) = (Val0 + Slope * t * M) % (M * M) := by
        have h1 : (Val : ℤ) ≡ ((Val0 + Slope * t * M : ℕ) : ℤ) [ZMOD ((M * M : ℕ) : ℤ)] := by
          simpa [Nat.cast_add, Nat.cast_mul] using hmodZ2
        exact Int.natCast_modEq_iff.1 h1
      have hdiv_eq : (Val / M) % M = ((Val0 + Slope * t * M) / M) % M := by
        rw [← Nat.mod_mul_right_div_self, hmodN2, Nat.mod_mul_right_div_self]
      rw [hdiv_eq, mul_comm (Slope * t) M, Nat.add_mul_div_left _ _ hMpos]
    have hQeq : Val / b ^ (2 * μ) = Q_hi := hsame_hi ω
    rw [← hVal_cast, hsb1, hsb2, hmod_low, hdiv_mid, hband0, hband1, hQeq]
    simp only [conjPow_e, ← e_add]
    congr 1; push_cast; ring
  simp_rw [hterm, Finset.prod_mul_distrib, prod_e_eq_e_sum, ← Finset.sum_mul,
    sum_neg_one_pow_cubeWeight q hq, zero_mul, e_zero, one_mul]

/-! ### Block 4: `d = 1` Non-Resonant `PurePairCube` Tools -/

/-- **Theorem 4 (`close_pair_interchannel_cancel`)**:
For ANY two channels `n₁ ≥ n₂ : ℕ` and any digit cutoff `L : ℕ`, whenever
`n₂ % b^L + (n₁ - n₂) < b^L`, we have `n₁ / b^L = n₂ / b^L`, so ALL base-`b` digits above `b^L`
cancel identically between channel 1 and channel 2:
`e(γ * (sb b n₁ - sb b n₂)) = e(γ * (sb b (n₁ % b^L) - sb b (n₂ % b^L)))`. -/
theorem close_pair_interchannel_cancel (b L n₁ n₂ : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hle : n₂ ≤ n₁) (hnc : n₂ % b ^ L + (n₁ - n₂) < b ^ L) :
    e (γ * (sb b (n₁ : ℤ) : ℝ) - γ * (sb b (n₂ : ℤ) : ℝ)) =
      e (γ * (sb b ((n₁ % b ^ L : ℕ) : ℤ) : ℝ) - γ * (sb b ((n₂ % b ^ L : ℕ) : ℤ) : ℝ)) := by
  have hbLpos : 0 < b ^ L := pow_pos (by omega) L
  have hdm2 := Nat.div_add_mod n₂ (b ^ L)
  have hq_eq : n₁ / b ^ L = n₂ / b ^ L := by
    have hn1_eq : n₁ = b ^ L * (n₂ / b ^ L) + (n₂ % b ^ L + (n₁ - n₂)) := by omega
    rw [hn1_eq, Nat.mul_add_div hbLpos, Nat.div_eq_of_lt hnc, add_zero]
  have hs1 := sb_split_pow b hb L n₁
  have hs2 := sb_split_pow b hb L n₂
  rw [hq_eq] at hs1
  congr 1
  have hs1R : (sb b (n₁ : ℤ) : ℝ) = (sb b ((n₁ % b ^ L : ℕ) : ℤ) : ℝ) + (sb b ((n₂ / b ^ L : ℕ) : ℤ) : ℝ) := by
    exact_mod_cast hs1
  have hs2R : (sb b (n₂ : ℤ) : ℝ) = (sb b ((n₂ % b ^ L : ℕ) : ℤ) : ℝ) + (sb b ((n₂ / b ^ L : ℕ) : ℤ) : ℝ) := by
    exact_mod_cast hs2
  rw [hs1R, hs2R]; ring

/-- Normalized discrete Fourier transform on `ℤ/Nℤ`. -/
noncomputable def dft (N : ℕ) (f : ℕ → ℂ) (h : ℕ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ u ∈ range N, f u * e (-((h * u : ℕ) : ℝ) / (N : ℝ))

/-- Orthogonality of additive characters on `ℤ/Nℤ`. -/
lemma sum_e_div_eq_ite (N : ℕ) (hN : 0 < N) (k : ℤ) :
    ∑ u ∈ range N, e ((k * (u : ℤ) : ℝ) / (N : ℝ)) = if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  split_ifs with hdvd
  · rcases hdvd with ⟨m, hm⟩
    have hterm : ∀ u ∈ range N, e ((k * (u : ℤ) : ℝ) / (N : ℝ)) = 1 := by
      intro u _
      have hNne : (N : ℝ) ≠ 0 := by positivity
      have hval : (k * (u : ℤ) : ℝ) / (N : ℝ) = ((m * (u : ℤ) : ℤ) : ℝ) := by
        have hkR : (k : ℝ) = (N : ℝ) * (m : ℝ) := by exact_mod_cast hm
        rw [hkR]; push_cast; field_simp [hNne]
      rw [hval, e_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range]
  · set ζ : ℂ := e ((k : ℝ) / (N : ℝ))
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := (e_eq_one_iff _).1 h1
      apply hdvd
      refine ⟨m, ?_⟩
      have hNne : (N : ℝ) ≠ 0 := by positivity
      have hkR : (k : ℝ) = (N : ℝ) * (m : ℝ) := by
        have := (div_eq_iff hNne).1 hm; linarith
      exact_mod_cast hkR
    have hpow : ∀ u : ℕ, e ((k * (u : ℤ) : ℝ) / (N : ℝ)) = ζ ^ u := by
      intro u
      induction u with
      | zero => simp [e_zero]
      | succ u ih =>
        rw [pow_succ, ← ih, ← e_add]
        congr 1; push_cast; ring
    simp_rw [hpow]
    have hgeom : (ζ - 1) * ∑ u ∈ range N, ζ ^ u = ζ ^ N - 1 := by
      rw [mul_comm]; exact geom_sum_mul ζ N
    have hζN : ζ ^ N = 1 := by
      rw [← hpow N]
      have hNne : (N : ℝ) ≠ 0 := by positivity
      have hval : (k * (N : ℤ) : ℝ) / (N : ℝ) = (k : ℝ) := by push_cast; field_simp [hNne]
      rw [hval, e_int]
    rw [hζN, sub_self] at hgeom
    exact (mul_eq_zero.1 hgeom).resolve_left (sub_ne_zero.2 hζ_ne)

/-- Bijection `h ↦ (α * h) % N` on `range N` when `Nat.Coprime α N`. -/
lemma sum_range_mul_coprime {E : Type*} [AddCommMonoid E]
    (α N : ℕ) (hN : 0 < N) (hcop : Nat.Coprime α N) (g : ℕ → E) :
    ∑ h ∈ range N, g ((α * h) % N) = ∑ h ∈ range N, g h := by
  refine Finset.sum_bij (fun h _ => (α * h) % N) ?_ ?_ ?_ ?_
  · intro h _; exact mem_range.2 (Nat.mod_lt _ hN)
  · intro h₁ hh₁ h₂ hh₂ heq
    have h1 : α * h₁ ≡ α * h₂ [MOD N] := heq
    have h2 : h₁ ≡ h₂ [MOD N] := Nat.ModEq.cancel_left_of_coprime hcop.symm h1
    rw [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.1 hh₁), Nat.mod_eq_of_lt (mem_range.1 hh₂)] at h2
    exact h2
  · intro w hw
    have hex : ∃ u : ℕ, α * u ≡ 1 [MOD N] := by
      let eu := (ZMod.unitOfCoprime α hcop).inv
      refine ⟨(eu : ZMod N).val, ?_⟩
      rw [← ZMod.natCast_eq_natCast_iff]
      haveI : NeZero N := ⟨hN.ne'⟩
      push_cast; rw [ZMod.natCast_zmod_val]
      change ((ZMod.unitOfCoprime α hcop : (ZMod N)ˣ) : ZMod N) * (eu : ZMod N) = 1
      exact Units.mul_inv _
    rcases hex with ⟨u, hu⟩
    refine ⟨(u * w) % N, mem_range.2 (Nat.mod_lt _ hN), ?_⟩
    have h1 : α * ((u * w) % N) ≡ α * (u * w) [MOD N] := Nat.ModEq.mul_left α (Nat.mod_modEq _ N)
    have h2 : α * (u * w) ≡ 1 * w [MOD N] := by rw [← mul_assoc]; exact Nat.ModEq.mul_right w hu
    have h3 : α * ((u * w) % N) ≡ w [MOD N] := (h1.trans h2).trans (by rw [one_mul])
    rw [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.1 hw)] at h3; exact h3
  · intro _ _; rfl

/-- Fourier inversion on `ℤ/Nℤ`: `f u = ∑ h < N, dft N f h * e(h u / N)` for `u < N`. -/
lemma dft_inversion (N : ℕ) (hN : 0 < N) (f : ℕ → ℂ) (u : ℕ) (hu : u < N) :
    ∑ h ∈ range N, dft N f h * e (((h * u : ℕ) : ℝ) / (N : ℝ)) = f u := by
  unfold dft
  have hexp : ∀ h ∈ range N,
      ((N : ℂ)⁻¹ * ∑ v ∈ range N, f v * e (-((h * v : ℕ) : ℝ) / (N : ℝ))) *
        e (((h * u : ℕ) : ℝ) / (N : ℝ)) =
      ∑ v ∈ range N, (N : ℂ)⁻¹ * (f v * e (-((h * v : ℕ) : ℝ) / (N : ℝ)) * e (((h * u : ℕ) : ℝ) / (N : ℝ))) := by
    intro h _
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  have hinner : ∀ v ∈ range N,
      ∑ h ∈ range N, (N : ℂ)⁻¹ * (f v * e (-((h * v : ℕ) : ℝ) / (N : ℝ)) * e (((h * u : ℕ) : ℝ) / (N : ℝ))) =
      if v = u then f u else 0 := by
    intro v hv
    have hterm : ∀ h ∈ range N,
        (N : ℂ)⁻¹ * (f v * e (-((h * v : ℕ) : ℝ) / (N : ℝ)) * e (((h * u : ℕ) : ℝ) / (N : ℝ))) =
        ((N : ℂ)⁻¹ * f v) * e (((((u : ℤ) - (v : ℤ)) * (h : ℤ) : ℤ) : ℝ) / (N : ℝ)) := by
      intro h _
      rw [mul_assoc (f v), ← e_add]
      have harg : -((h * v : ℕ) : ℝ) / (N : ℝ) + ((h * u : ℕ) : ℝ) / (N : ℝ) =
          ((((u : ℤ) - (v : ℤ)) * (h : ℤ) : ℤ) : ℝ) / (N : ℝ) := by push_cast; ring
      rw [harg]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum' : ∑ h ∈ range N, e (((((u : ℤ) - (v : ℤ)) * (h : ℤ) : ℤ) : ℝ) / (N : ℝ)) =
        if (N : ℤ) ∣ ((u : ℤ) - (v : ℤ)) then (N : ℂ) else 0 := by
      simpa only [Int.cast_mul] using sum_e_div_eq_ite N hN ((u : ℤ) - (v : ℤ))
    rw [hsum']
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    have hvlt : v < N := mem_range.1 hv
    have hdvd_iff : (N : ℤ) ∣ ((u : ℤ) - (v : ℤ)) ↔ v = u := by
      constructor
      · rintro ⟨m, hm⟩
        have hlt1 : -((N : ℤ)) < (u : ℤ) - (v : ℤ) := by omega
        have hlt2 : (u : ℤ) - (v : ℤ) < (N : ℤ) := by omega
        have hm0 : m = 0 := by nlinarith
        rw [hm0, mul_zero] at hm; omega
      · rintro rfl; simp
    by_cases hvu : v = u
    · rw [if_pos (hdvd_iff.2 hvu), if_pos hvu, hvu]; field_simp [hNne]
    · rw [if_neg (fun hd => hvu (hdvd_iff.1 hd)), if_neg hvu, mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq', if_pos (mem_range.2 hu)]

/-- **Theorem 5 (`two_channel_cyclic_parseval`)**:
For EVERY `N ≥ 1`, EVERY `α` with `Nat.Coprime α N`, and EVERY `f : ℕ → ℂ`:
`N⁻¹ ∑_{u < N} f((α u) % N) conj(f(u)) = ∑_{h < N} dft N f h * conj(dft N f ((α h) % N))`. -/
theorem two_channel_cyclic_parseval (N α : ℕ) (hN : 0 < N) (_hcop : Nat.Coprime α N) (f : ℕ → ℂ) :
    (N : ℂ)⁻¹ * ∑ u ∈ range N, f ((α * u) % N) * starRingEnd ℂ (f u) =
      ∑ h ∈ range N, dft N f h * starRingEnd ℂ (dft N f ((α * h) % N)) := by
  have hexp : ∀ u ∈ range N,
      f ((α * u) % N) * starRingEnd ℂ (f u) =
      ∑ h ∈ range N, dft N f h * (starRingEnd ℂ (f u) * e (((h * ((α * u) % N) : ℕ) : ℝ) / (N : ℝ))) := by
    intro u _
    rw [← dft_inversion N hN f ((α * u) % N) (Nat.mod_lt _ hN), Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  have hinner : (N : ℂ)⁻¹ * ∑ u ∈ range N,
        starRingEnd ℂ (f u) * e (((h * ((α * u) % N) : ℕ) : ℝ) / (N : ℝ)) =
      starRingEnd ℂ (dft N f ((α * h) % N)) := by
    have hrhs : starRingEnd ℂ (dft N f ((α * h) % N)) =
        (N : ℂ)⁻¹ * ∑ u ∈ range N,
          starRingEnd ℂ (f u) * starRingEnd ℂ (e (-(((α * h) % N * u : ℕ) : ℝ) / (N : ℝ))) := by
      simp only [dft, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
    rw [hrhs]
    have hterm : ∀ u ∈ range N,
        starRingEnd ℂ (f u) * e (((h * ((α * u) % N) : ℕ) : ℝ) / (N : ℝ)) =
        starRingEnd ℂ (f u) * starRingEnd ℂ (e (-(((α * h) % N * u : ℕ) : ℝ) / (N : ℝ))) := by
      intro u _
      have heeq : e (((h * ((α * u) % N) : ℕ) : ℝ) / (N : ℝ)) =
          starRingEnd ℂ (e (-(((α * h) % N * u : ℕ) : ℝ) / (N : ℝ))) := by
        rw [← e_neg]
        have hmod1 : e (((h * ((α * u) % N) : ℕ) : ℝ) / (N : ℝ)) = e (((h * (α * u) : ℕ) : ℝ) / (N : ℝ)) := by
          rw [← e_mod_nat N hN (h * ((α * u) % N)), ← e_mod_nat N hN (h * (α * u))]
          have hm : (h * ((α * u) % N)) % N = (h * (α * u)) % N := Nat.ModEq.mul_left h (Nat.mod_modEq (α * u) N)
          rw [hm]
        have hmod2 : e (-(-(((α * h) % N * u : ℕ) : ℝ) / (N : ℝ))) = e (((α * h * u : ℕ) : ℝ) / (N : ℝ)) := by
          rw [neg_div, neg_neg, ← e_mod_nat N hN ((α * h) % N * u), ← e_mod_nat N hN (α * h * u)]
          have hm : ((α * h) % N * u) % N = (α * h * u) % N := Nat.ModEq.mul_right u (Nat.mod_modEq (α * h) N)
          rw [hm]
        rw [hmod1, hmod2]
        have hmul : h * (α * u) = α * h * u := by ring
        rw [hmul]
      rw [heeq]
    rw [Finset.sum_congr rfl hterm]
  rw [hinner]

/-- Corollary: the two-channel correlation is bounded by the Fourier overlap `∑_h |f̂(h)| |f̂(α h)|`. -/
theorem two_channel_fourier_overlap_le (N α : ℕ) (hN : 0 < N) (hcop : Nat.Coprime α N) (f : ℕ → ℂ) :
    ‖(N : ℂ)⁻¹ * ∑ u ∈ range N, f ((α * u) % N) * starRingEnd ℂ (f u)‖ ≤
      ∑ h ∈ range N, ‖dft N f h‖ * ‖dft N f ((α * h) % N)‖ := by
  rw [two_channel_cyclic_parseval N α hN hcop f]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun h _ => ?_
  rw [norm_mul, Complex.norm_conj]

/-! ### Block 5 (ONE MORE STEP): Exact `U^2` Fourier 4th-Moment Identity, `L^4`/`L^∞` Decay & Digit DFT Step -/

/-- Base-`b` digit-sum character on `ℤ/b^L ℤ`. -/
noncomputable def digitChar (b L : ℕ) (γ : ℝ) (u : ℕ) : ℂ :=
  e (γ * (sb b ((u % b ^ L : ℕ) : ℤ) : ℝ))

/-- **Theorem 6 (`gowers_u2_eq_sum_dft_pow_four`)**:
Exact identity linking the cyclic Gowers `U^2(ℤ/b^L ℤ)` norm to the 4th moment of the DFT:
`gowersPow b 2 L γ = ∑ h ∈ range (b ^ L), ((‖dft (b ^ L) (digitChar b L γ) h‖ ^ 4 : ℝ) : ℂ)`. -/
theorem gowers_u2_eq_sum_dft_pow_four (b L : ℕ) (hb : 2 ≤ b) (γ : ℝ) :
    gowersPow b 2 L γ =
      ∑ h ∈ range (b ^ L), ((‖dft (b ^ L) (digitChar b L γ) h‖ ^ 4 : ℝ) : ℂ) := by
  set N := b ^ L
  have hN : 0 < N := pow_pos (by omega) L
  set f : ℕ → ℂ := digitChar b L γ
  -- Step 1: Express `‖dft N f h‖^4` as `(dft N f h * conj(dft N f h))^2`.
  have hnorm4 : ∀ h : ℕ, ((‖dft N f h‖ ^ 4 : ℝ) : ℂ) =
      dft N f h * starRingEnd ℂ (dft N f h) * (dft N f h * starRingEnd ℂ (dft N f h)) := by
    intro h
    have h2 : ((‖dft N f h‖ ^ 2 : ℝ) : ℂ) = dft N f h * starRingEnd ℂ (dft N f h) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h4 : (‖dft N f h‖ ^ 4 : ℝ) = (‖dft N f h‖ ^ 2) * (‖dft N f h‖ ^ 2) := by ring
    rw [h4, Complex.ofReal_mul, h2]
  simp_rw [hnorm4]
  -- Step 2: Expand `dft N f h * conj(dft N f h)` via `u, v ∈ range N` and sum over `h ∈ range N`.
  have hprod_dft : ∀ h ∈ range N,
      dft N f h * starRingEnd ℂ (dft N f h) * (dft N f h * starRingEnd ℂ (dft N f h)) =
      ((N : ℂ) ^ 4)⁻¹ *
        ∑ x₁ ∈ range N, ∑ x₂ ∈ range N, ∑ x₃ ∈ range N, ∑ x₄ ∈ range N,
          f x₁ * starRingEnd ℂ (f x₂) * f x₃ * starRingEnd ℂ (f x₄) *
          e (((((x₂ : ℤ) + (x₄ : ℤ) - (x₁ : ℤ) - (x₃ : ℤ)) * (h : ℤ)) : ℝ) / (N : ℝ)) := by
    intro h _
    unfold dft
    simp only [map_mul, map_inv₀, Complex.conj_natCast, map_sum]
    have hconj_e : ∀ u : ℕ, starRingEnd ℂ (e (-((h * u : ℕ) : ℝ) / (N : ℝ))) =
        e (((h * u : ℕ) : ℝ) / (N : ℝ)) := by
      intro u; rw [← e_neg, neg_div, neg_neg]
    simp_rw [hconj_e]
    -- Pull out `((N : ℂ)⁻¹)^4 = ((N : ℂ)^4)⁻¹` and expand the 4-fold sum.
    have hinv4 : ((N : ℂ)⁻¹ * ∑ u ∈ range N, f u * e (-((h * u : ℕ) : ℝ) / (N : ℝ))) *
        ((N : ℂ)⁻¹ * ∑ u ∈ range N, starRingEnd ℂ (f u) * e (((h * u : ℕ) : ℝ) / (N : ℝ))) *
        (((N : ℂ)⁻¹ * ∑ u ∈ range N, f u * e (-((h * u : ℕ) : ℝ) / (N : ℝ))) *
        ((N : ℂ)⁻¹ * ∑ u ∈ range N, starRingEnd ℂ (f u) * e (((h * u : ℕ) : ℝ) / (N : ℝ)))) =
        ((N : ℂ) ^ 4)⁻¹ *
        ((∑ x₁ ∈ range N, f x₁ * e (-((h * x₁ : ℕ) : ℝ) / (N : ℝ))) *
         ((∑ x₂ ∈ range N, starRingEnd ℂ (f x₂) * e (((h * x₂ : ℕ) : ℝ) / (N : ℝ))) *
          ((∑ x₃ ∈ range N, f x₃ * e (-((h * x₃ : ℕ) : ℝ) / (N : ℝ))) *
           (∑ x₄ ∈ range N, starRingEnd ℂ (f x₄) * e (((h * x₄ : ℕ) : ℝ) / (N : ℝ)))))) := by
      have : ((N : ℂ) ^ 4)⁻¹ = (N : ℂ)⁻¹ * (N : ℂ)⁻¹ * ((N : ℂ)⁻¹ * (N : ℂ)⁻¹) := by
        rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, pow_two]; ring
      rw [this]; ring
    rw [hinv4]; congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₃ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₄ _ => ?_
    have he4 : e (-((h * x₁ : ℕ) : ℝ) / (N : ℝ)) * e (((h * x₂ : ℕ) : ℝ) / (N : ℝ)) *
        e (-((h * x₃ : ℕ) : ℝ) / (N : ℝ)) * e (((h * x₄ : ℕ) : ℝ) / (N : ℝ)) =
        e (((((x₂ : ℤ) + (x₄ : ℤ) - (x₁ : ℤ) - (x₃ : ℤ)) * (h : ℤ)) : ℝ) / (N : ℝ)) := by
      rw [← e_add, ← e_add, ← e_add]; congr 1; push_cast; ring
    rw [← he4]; ring
  rw [Finset.sum_congr rfl hprod_dft, ← Finset.mul_sum]
  -- Swap `∑ h` inside the 4-fold sum over `x₁, x₂, x₃, x₄`.
  rw [Finset.sum_comm]
  have hswap :
      ∑ x₁ ∈ range N, ∑ h ∈ range N, ∑ x₂ ∈ range N, ∑ x₃ ∈ range N, ∑ x₄ ∈ range N,
        f x₁ * starRingEnd ℂ (f x₂) * f x₃ * starRingEnd ℂ (f x₄) *
          e (((((x₂ : ℤ) + (x₄ : ℤ) - (x₁ : ℤ) - (x₃ : ℤ)) * (h : ℤ)) : ℝ) / (N : ℝ)) =
      ∑ x₁ ∈ range N, ∑ x₂ ∈ range N, ∑ x₃ ∈ range N, ∑ x₄ ∈ range N,
        f x₁ * starRingEnd ℂ (f x₂) * f x₃ * starRingEnd ℂ (f x₄) *
          (if (N : ℤ) ∣ ((x₂ : ℤ) + (x₄ : ℤ) - (x₁ : ℤ) - (x₃ : ℤ)) then (N : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₃ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₄ _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    simpa only [Int.cast_add, Int.cast_sub, Int.cast_natCast] using
      sum_e_div_eq_ite N hN ((x₂ : ℤ) + (x₄ : ℤ) - (x₁ : ℤ) - (x₃ : ℤ))
  rw [hswap]
  -- For each `(x₁, x₂, x₃) ∈ (range N)^3`, there is a UNIQUE `x₄ = (x₁ + x₃ + N - x₂) % N`
  -- satisfying `N ∣ (x₂ + x₄ - x₁ - x₃)`.
  have hcollapse :
      ∑ x₁ ∈ range N, ∑ x₂ ∈ range N, ∑ x₃ ∈ range N, ∑ x₄ ∈ range N,
        f x₁ * starRingEnd ℂ (f x₂) * f x₃ * starRingEnd ℂ (f x₄) *
          (if (N : ℤ) ∣ ((x₂ : ℤ) + (x₄ : ℤ) - (x₁ : ℤ) - (x₃ : ℤ)) then (N : ℂ) else 0) =
      (N : ℂ) * ∑ x₁ ∈ range N, ∑ x₂ ∈ range N, ∑ x₃ ∈ range N,
        f x₁ * starRingEnd ℂ (f x₂) * f x₃ * starRingEnd ℂ (f ((x₁ + x₃ + (N - x₂)) % N)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₁ hx₁ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₂ hx₂ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₃ hx₃ => ?_
    set x4star := (x₁ + x₃ + (N - x₂)) % N
    have hx4_mem : x4star ∈ range N := mem_range.2 (Nat.mod_lt _ hN)
    have hx2_lt : x₂ < N := mem_range.1 hx₂
    have hiff : ∀ x₄ ∈ range N,
        ((N : ℤ) ∣ ((x₂ : ℤ) + (x₄ : ℤ) - (x₁ : ℤ) - (x₃ : ℤ))) ↔ x₄ = x4star := by
      intro x₄ hx₄
      have hx4_lt : x₄ < N := mem_range.1 hx₄
      constructor
      · intro hdvd
        have hmodZ : (x₄ : ℤ) ≡ (x₁ : ℤ) + (x₃ : ℤ) + ((N - x₂ : ℕ) : ℤ) [ZMOD (N : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          rcases hdvd with ⟨m, hm⟩
          refine ⟨1 - m, ?_⟩
          have hsub : ((N - x₂ : ℕ) : ℤ) = (N : ℤ) - (x₂ : ℤ) := by exact_mod_cast Nat.cast_sub hx2_lt.le
          linarith
        have hmodN : x₄ ≡ x₁ + x₃ + (N - x₂) [MOD N] := Int.natCast_modEq_iff.1 (by simpa [Nat.cast_add] using hmodZ)
        rw [Nat.ModEq, Nat.mod_eq_of_lt hx4_lt] at hmodN
        exact hmodN
      · rintro rfl
        have hmodN : x4star ≡ x₁ + x₃ + (N - x₂) [MOD N] := Nat.mod_modEq _ N
        have hmodZ : (x4star : ℤ) ≡ (x₁ : ℤ) + (x₃ : ℤ) + ((N - x₂ : ℕ) : ℤ) [ZMOD (N : ℤ)] := by
          simpa [Nat.cast_add] using Int.natCast_modEq_iff.2 hmodN
        rcases Int.modEq_iff_dvd.1 hmodZ with ⟨m, hm⟩
        refine ⟨1 - m, ?_⟩
        have hsub : ((N - x₂ : ℕ) : ℤ) = (N : ℤ) - (x₂ : ℤ) := by exact_mod_cast Nat.cast_sub hx2_lt.le
        linarith
    have hcongr : ∑ x₄ ∈ range N,
        f x₁ * starRingEnd ℂ (f x₂) * f x₃ * starRingEnd ℂ (f x₄) *
          (if (N : ℤ) ∣ ((x₂ : ℤ) + (x₄ : ℤ) - (x₁ : ℤ) - (x₃ : ℤ)) then (N : ℂ) else 0) =
        ∑ x₄ ∈ range N,
          if x₄ = x4star then (N : ℂ) * (f x₁ * starRingEnd ℂ (f x₂) * f x₃ * starRingEnd ℂ (f x₄)) else 0 := by
      refine Finset.sum_congr rfl fun x₄ hx₄ => ?_
      by_cases h2 : x₄ = x4star
      · rw [if_pos ((hiff x₄ hx₄).2 h2), if_pos h2]; ring
      · rw [if_neg (fun h1 => h2 ((hiff x₄ hx₄).1 h1)), if_neg h2, mul_zero]
    rw [hcongr, Finset.sum_ite_eq', if_pos hx4_mem]
  rw [hcollapse]
  -- Now match `gowersPow b 2 L γ` via the bijection `(y, s₀, s₁) ↦ (y, (y + s₀) % N, (y + s₀ + s₁) % N)`!
  unfold gowersPow
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hinv_cancel : ((N : ℂ) ^ 4)⁻¹ * ((N : ℂ) * ∑ x₁ ∈ range N, ∑ x₂ ∈ range N, ∑ x₃ ∈ range N,
      f x₁ * starRingEnd ℂ (f x₂) * f x₃ * starRingEnd ℂ (f ((x₁ + x₃ + (N - x₂)) % N))) =
      (((b : ℂ) ^ L) ^ (2 + 1))⁻¹ * ∑ x₁ ∈ range N, ∑ x₂ ∈ range N, ∑ x₃ ∈ range N,
      f x₁ * starRingEnd ℂ (f x₂) * f x₃ * starRingEnd ℂ (f ((x₁ + x₃ + (N - x₂)) % N)) := by
    rw [← mul_assoc]
    congr 1
    have h4 : (N : ℂ) ^ 4 = ((b : ℂ) ^ L) ^ (2 + 1) * (N : ℂ) := by
      dsimp only [N]; push_cast; ring
    rw [h4, mul_inv, mul_assoc, inv_mul_cancel₀ hNne, mul_one]
  rw [hinv_cancel]; congr 1
  -- Expand `cycCubeProd b 2 L γ y s` explicitly into the 4 corners `ω ∈ {00, 01, 10, 11}`.
  have hcyc2 : ∀ (y : ℕ) (s : Fin 2 → ℕ),
      cycCubeProd b 2 L γ y s =
        f (y % N) * starRingEnd ℂ (f ((y + s 0) % N)) *
        f ((y + s 0 + s 1) % N) * starRingEnd ℂ (f ((y + s 1) % N)) := by
    intro y s
    unfold cycCubeProd
    let w00 : Fin 2 → Bool := fun _ => false
    let w10 : Fin 2 → Bool := fun i => decide (i = 0)
    let w01 : Fin 2 → Bool := fun i => decide (i = 1)
    let w11 : Fin 2 → Bool := fun _ => true
    have huniv : (Finset.univ : Finset (Fin 2 → Bool)) = {w00, w10, w01, w11} := by
      ext ω; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      cases h0 : ω 0 <;> cases h1 : ω 1
      · left; funext i; fin_cases i <;> simp [w00, h0, h1]
      · right; right; left; funext i; fin_cases i <;> simp [w01, h0, h1]
      · right; left; funext i; fin_cases i <;> simp [w10, h0, h1]
      · right; right; right; funext i; fin_cases i <;> simp [w11, h0, h1]
    have hne1 : w00 ∉ ({w10, w01, w11} : Finset (Fin 2 → Bool)) := by
      simp only [mem_insert, mem_singleton, not_or]
      refine ⟨fun h => by simpa [w00, w10] using congr_fun h 0,
        fun h => by simpa [w00, w01] using congr_fun h 1,
        fun h => by simpa [w00, w11] using congr_fun h 0⟩
    have hne2 : w10 ∉ ({w01, w11} : Finset (Fin 2 → Bool)) := by
      simp only [mem_insert, mem_singleton, not_or]
      refine ⟨fun h => by simpa [w10, w01] using congr_fun h 0,
        fun h => by simpa [w10, w11] using congr_fun h 1⟩
    have hne3 : w01 ∉ ({w11} : Finset (Fin 2 → Bool)) := by
      simp only [mem_singleton]
      exact fun h => by simpa [w01, w11] using congr_fun h 0
    rw [huniv, Finset.prod_insert hne1, Finset.prod_insert hne2, Finset.prod_insert hne3, Finset.prod_singleton]
    have hw00 : cubeWeight w00 = 0 := by decide
    have hw10 : cubeWeight w10 = 1 := by decide
    have hw01 : cubeWeight w01 = 1 := by decide
    have hw11 : cubeWeight w11 = 2 := by decide
    have hs00 : (∑ j : Fin 2, if w00 j then s j else 0) = 0 := by simp [w00]
    have hs10 : (∑ j : Fin 2, if w10 j then s j else 0) = s 0 := by simp [w10]
    have hs01 : (∑ j : Fin 2, if w01 j then s j else 0) = s 1 := by simp [w01]
    have hs11 : (∑ j : Fin 2, if w11 j then s j else 0) = s 0 + s 1 := by simp [Fin.sum_univ_two, w11]
    rw [hw00, hw10, hw01, hw11, hs00, hs10, hs01, hs11]
    simp only [conjPow, show Even 0 by decide, show ¬ Even 1 by decide, show Even 2 by decide, ↓reduceIte, add_zero]
    have hfmod : ∀ m : ℕ, e (γ * (sb b ((m % N : ℕ) : ℤ) : ℝ)) = f (m % N) := by
      intro m; dsimp only [f, digitChar]; rw [Nat.mod_mod]
    rw [hfmod y, hfmod (y + s 0), hfmod (y + s 1), hfmod (y + (s 0 + s 1)), ← add_assoc]
    ring
  simp_rw [hcyc2]
  -- Biject `(s, y) ∈ piFinset (range N) × range N` with `(x₁, x₂, x₃) ∈ (range N)^3` via
  -- `x₁ = y`, `x₂ = (y + s 0) % N`, `x₃ = (y + s 0 + s 1) % N`.
  rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => ((p.2, (p.2 + p.1 0) % N), (p.2 + p.1 0 + p.1 1) % N)) ?_ ?_ ?_ ?_
  · intro ⟨s, y⟩ hp
    rw [Finset.mem_product, Fintype.mem_piFinset, mem_range] at hp
    simp only [Finset.mem_product, mem_range]
    exact ⟨⟨hp.2, Nat.mod_lt _ hN⟩, Nat.mod_lt _ hN⟩
  · intro ⟨s₁, y₁⟩ hp₁ ⟨s₂, y₂⟩ hp₂ heq
    rw [Finset.mem_product, Fintype.mem_piFinset, mem_range] at hp₁ hp₂
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨⟨hy, hs0⟩, hs1⟩
    subst hy
    have h0 : s₁ 0 = s₂ 0 := by
      have h1 : y₁ + s₁ 0 ≡ y₁ + s₂ 0 [MOD N] := hs0
      have h2 : s₁ 0 ≡ s₂ 0 [MOD N] := Nat.ModEq.add_left_cancel' y₁ h1
      rw [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.1 (hp₁.1 0)), Nat.mod_eq_of_lt (mem_range.1 (hp₂.1 0))] at h2
      exact h2
    have h1 : s₁ 1 = s₂ 1 := by
      rw [h0] at hs1
      have h2 : s₁ 1 ≡ s₂ 1 [MOD N] := Nat.ModEq.add_left_cancel' (y₁ + s₂ 0) hs1
      rw [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.1 (hp₁.1 1)), Nat.mod_eq_of_lt (mem_range.1 (hp₂.1 1))] at h2
      exact h2
    exact Prod.ext (by funext i; fin_cases i; exact h0; exact h1) rfl
  · intro ⟨⟨x₁, x₂⟩, x₃⟩ hx
    simp only [Finset.mem_product, mem_range] at hx
    rcases hx with ⟨⟨hx1, hx2⟩, hx3⟩
    let s : Fin 2 → ℕ := fun i => if i = 0 then (x₂ + (N - x₁)) % N else (x₃ + (N - x₂)) % N
    refine ⟨(s, x₁), ?_, ?_⟩
    · rw [Finset.mem_product, Fintype.mem_piFinset, mem_range]
      exact ⟨fun i => mem_range.2 (by dsimp only [s]; split_ifs <;> exact Nat.mod_lt _ hN), hx1⟩
    · simp only [Prod.mk.injEq]
      have h2 : (x₁ + s 0) % N = x₂ := by
        dsimp only [s]; simp only [↓reduceIte]
        have hmod : x₁ + (x₂ + (N - x₁)) % N ≡ x₁ + (x₂ + (N - x₁)) [MOD N] :=
          Nat.ModEq.add_left x₁ (Nat.mod_modEq _ N)
        have heq : x₁ + (x₂ + (N - x₁)) = x₂ + N := by omega
        rw [heq] at hmod
        have hmod2 : x₁ + (x₂ + (N - x₁)) % N ≡ x₂ [MOD N] := hmod.trans (by simp [Nat.ModEq])
        rw [Nat.ModEq, Nat.mod_eq_of_lt hx2] at hmod2; exact hmod2
      have h3 : (x₁ + s 0 + s 1) % N = x₃ := by
        have hmod1 : x₁ + s 0 + s 1 ≡ x₂ + s 1 [MOD N] :=
          Nat.ModEq.add_right (s 1) (by rw [Nat.ModEq, h2, Nat.mod_eq_of_lt hx2])
        have hmod2 : x₂ + s 1 ≡ x₂ + (x₃ + (N - x₂)) [MOD N] := by
          dsimp only [s]; simp only [Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte]
          exact Nat.ModEq.add_left x₂ (Nat.mod_modEq _ N)
        have heq : x₂ + (x₃ + (N - x₂)) = x₃ + N := by omega
        rw [heq] at hmod2
        have hmod3 : x₁ + s 0 + s 1 ≡ x₃ [MOD N] := (hmod1.trans hmod2).trans (by simp [Nat.ModEq])
        rw [Nat.ModEq, Nat.mod_eq_of_lt hx3] at hmod3; exact hmod3
      exact ⟨⟨trivial, h2⟩, h3⟩
  · intro ⟨s, y⟩ hp
    rw [Finset.mem_product, Fintype.mem_piFinset, mem_range] at hp
    have hy_mod : y % N = y := Nat.mod_eq_of_lt hp.2
    rw [hy_mod]
    -- Show `(y + (y + s 0 + s 1) % N + (N - (y + s 0) % N)) % N = (y + s 1) % N`.
    have h4 : (y + (y + s 0 + s 1) % N + (N - (y + s 0) % N)) % N = (y + s 1) % N := by
      have hlt : (y + s 0) % N < N := Nat.mod_lt _ hN
      have hmodZ : ((y + (y + s 0 + s 1) % N + (N - (y + s 0) % N) : ℕ) : ℤ) ≡
          ((y + s 1 : ℕ) : ℤ) [ZMOD (N : ℤ)] := by
        have h1 : (((y + s 0 + s 1) % N : ℕ) : ℤ) ≡ ((y + s 0 + s 1 : ℕ) : ℤ) [ZMOD (N : ℤ)] :=
          Int.natCast_modEq_iff.2 (Nat.mod_modEq _ N)
        have h2 : (((y + s 0) % N : ℕ) : ℤ) ≡ ((y + s 0 : ℕ) : ℤ) [ZMOD (N : ℤ)] :=
          Int.natCast_modEq_iff.2 (Nat.mod_modEq _ N)
        have hsub : ((N - (y + s 0) % N : ℕ) : ℤ) = (N : ℤ) - (((y + s 0) % N : ℕ) : ℤ) := by
          exact_mod_cast Nat.cast_sub hlt.le
        rw [Nat.cast_add, Nat.cast_add, hsub]
        rcases Int.modEq_iff_dvd.1 h1 with ⟨m1, hm1⟩
        rcases Int.modEq_iff_dvd.1 h2 with ⟨m2, hm2⟩
        rw [Int.modEq_iff_dvd]
        exact ⟨m1 - m2 - 1, by push_cast at hm1 hm2 ⊢; linarith⟩
      exact Int.natCast_modEq_iff.1 hmodZ
    rw [h4]

/-- **Corollary (`dft_digit_l4_decay` & `dft_digit_linf_decay`)**:
Unconditional power-saving `L^4` AND `L^∞` Fourier decay for `g_L(u) = e(γ s_b(u % b^L))` on
`ℤ/b^L ℤ`, for ALL `b ≥ 2`, `(b - 1)γ ∉ ℤ`, and ALL `L : ℕ`, with explicit `L`-independent
constants! -/
theorem dft_digit_l4_decay (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ L : ℕ, ∑ h ∈ range (b ^ L), ‖dft (b ^ L) (digitChar b L γ) h‖ ^ 4 ≤
        C * ((b ^ L : ℕ) : ℝ) ^ (-c) := by
  rcases cyclic_gowers_ut_decay b 2 hb (by omega) γ hγ with ⟨C, c, hC, hc, hdec⟩
  refine ⟨C, c, hC, hc, fun L => ?_⟩
  have h1 := hdec L
  rw [gowers_u2_eq_sum_dft_pow_four b L hb γ, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)] at h1
  exact h1

theorem dft_digit_linf_decay (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (L h : ℕ), h < b ^ L → ‖dft (b ^ L) (digitChar b L γ) h‖ ≤
        C * ((b ^ L : ℕ) : ℝ) ^ (-c) := by
  rcases dft_digit_l4_decay b hb γ hγ with ⟨C₄, c₄, hC₄, hc₄, hl4⟩
  refine ⟨C₄ ^ (1 / 4 : ℝ), c₄ / 4, Real.rpow_pos_of_pos hC₄ _, by linarith, fun L h hh => ?_⟩
  have hterm : ‖dft (b ^ L) (digitChar b L γ) h‖ ^ 4 ≤ C₄ * ((b ^ L : ℕ) : ℝ) ^ (-c₄) :=
    (Finset.single_le_sum (fun x _ => by positivity : ∀ x ∈ range (b ^ L), (0 : ℝ) ≤ ‖dft (b ^ L) (digitChar b L γ) x‖ ^ 4)
      (mem_range.2 hh)).trans (hl4 L)
  have hpow4 := Real.rpow_le_rpow (by positivity) hterm (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hlhs : (‖dft (b ^ L) (digitChar b L γ) h‖ ^ 4) ^ (1 / 4 : ℝ) =
      ‖dft (b ^ L) (digitChar b L γ) h‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  have hrhs : (C₄ * ((b ^ L : ℕ) : ℝ) ^ (-c₄)) ^ (1 / 4 : ℝ) =
      C₄ ^ (1 / 4 : ℝ) * ((b ^ L : ℕ) : ℝ) ^ (-(c₄ / 4)) := by
    rw [Real.mul_rpow hC₄.le (by positivity), ← Real.rpow_mul (by positivity)]
    congr 2; ring
  rwa [hlhs, hrhs] at hpow4

/-- **Exact Mauduit-Rivat Digit-Product Step (`dft_digit_step`)**:
`dft (b^(L+1)) (digitChar b (L+1) γ) h = (b⁻¹ ∑_{d < b} e(d * (γ - h / b^(L+1)))) * dft (b^L) (digitChar b L γ) h`. -/
theorem dft_digit_step (b L h : ℕ) (hb : 2 ≤ b) (γ : ℝ) :
    dft (b ^ (L + 1)) (digitChar b (L + 1) γ) h =
      ((b : ℂ)⁻¹ * ∑ d ∈ range b, e ((d : ℝ) * (γ - (h : ℝ) / ((b ^ (L + 1) : ℕ) : ℝ)))) *
        dft (b ^ L) (digitChar b L γ) h := by
  unfold dft
  have hsplit :
      ∑ u ∈ range (b ^ (L + 1)), digitChar b (L + 1) γ u * e (-((h * u : ℕ) : ℝ) / ((b ^ (L + 1) : ℕ) : ℝ)) =
      ∑ d ∈ range b, ∑ m ∈ range (b ^ L),
        digitChar b (L + 1) γ (b * m + d) * e (-((h * (b * m + d) : ℕ) : ℝ) / ((b ^ (L + 1) : ℕ) : ℝ)) := by
    rw [← Finset.sum_product']
    refine (Finset.sum_bij (fun p _ => b * p.2 + p.1) ?_ ?_ ?_ ?_).symm
    · intro ⟨d, m⟩ hp; rw [Finset.mem_product, mem_range, mem_range] at hp
      rw [mem_range, pow_succ']
      calc b * m + d < b * m + b := Nat.add_lt_add_left hp.1 _
        _ = b * (m + 1) := by ring
        _ ≤ b * b ^ L := Nat.mul_le_mul_left b hp.2
    · intro ⟨d1, m1⟩ hp1 ⟨d2, m2⟩ hp2 heq
      rw [Finset.mem_product, mem_range, mem_range] at hp1 hp2
      have hbpos : 0 < b := by omega
      have hm : m1 = m2 := by
        have := congr_arg (· / b) heq
        simpa [Nat.mul_add_div hbpos, Nat.div_eq_of_lt hp1.1, Nat.div_eq_of_lt hp2.1] using this
      have hd : d1 = d2 := by
        have := congr_arg (· % b) heq
        simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hp1.1, Nat.mod_eq_of_lt hp2.1] using this
      exact Prod.ext hd hm
    · intro u hu; rw [mem_range] at hu
      have hbpos : 0 < b := by omega
      refine ⟨(u % b, u / b), ?_, Nat.div_add_mod u b⟩
      rw [Finset.mem_product, mem_range, mem_range]
      exact ⟨Nat.mod_lt u hbpos, (Nat.div_lt_iff_lt_mul hbpos).2 (by rw [mul_comm, ← pow_succ']; exact hu)⟩
    · intro _ _; rfl
  rw [hsplit]
  have hterm : ∀ d ∈ range b, ∀ m ∈ range (b ^ L),
      digitChar b (L + 1) γ (b * m + d) * e (-((h * (b * m + d) : ℕ) : ℝ) / ((b ^ (L + 1) : ℕ) : ℝ)) =
      e ((d : ℝ) * (γ - (h : ℝ) / ((b ^ (L + 1) : ℕ) : ℝ))) *
        (digitChar b L γ m * e (-((h * m : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ))) := by
    intro d hd m hm
    have hdlt : d < b := mem_range.1 hd
    have hmlt : m < b ^ L := mem_range.1 hm
    have hlt : b * m + d < b ^ (L + 1) := by
      rw [pow_succ']
      calc b * m + d < b * m + b := Nat.add_lt_add_left hdlt _
        _ = b * (m + 1) := by ring
        _ ≤ b * b ^ L := Nat.mul_le_mul_left b hmlt
    have hsb : sb b ((b * m + d : ℕ) : ℤ) = d + sb b (m : ℤ) := by
      have h1 := sb_div_mod b (b * m + d) hb
      have hbpos : 0 < b := by omega
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hdlt, Nat.mul_add_div hbpos, Nat.div_eq_of_lt hdlt, add_zero] at h1
      exact h1
    dsimp only [digitChar]
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hmlt, hsb, ← e_add, ← e_add, ← e_add]
    congr 1
    have hbne : (b : ℝ) ≠ 0 := by positivity
    have hbLne : ((b ^ L : ℕ) : ℝ) ≠ 0 := by positivity
    have hpowR : ((b ^ (L + 1) : ℕ) : ℝ) = (b : ℝ) * ((b ^ L : ℕ) : ℝ) := by
      exact_mod_cast pow_succ' b L
    rw [hpowR]; push_cast; field_simp [hbne, hbLne]; ring
  have h1 := Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun m hm => hterm d hd m hm
  rw [h1]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hinv_pow : (((b ^ (L + 1) : ℕ) : ℂ))⁻¹ = (b : ℂ)⁻¹ * (((b ^ L : ℕ) : ℂ))⁻¹ := by
    rw [pow_succ', Nat.cast_mul, mul_inv]
  rw [hinv_pow]; ring

end Intake.Q11894
