import Mathlib

/-!
# PureDigitCube — Unconditional Multi-Block Carry-Absorption Engine & Linear `CubeSingle` Closure

Task Q11843 (`P4-LEAN-CUBEBOX`), Paper 4 v7.6.

Proves unconditionally (zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`):
1. **Explicit Contraction Tuple (`aStar_strict_contraction`)**: for every `b ≥ 2`, `q ≥ 1`, and
   `γ : ℝ` with `(b - 1)γ ∉ ℤ`, the explicit tuple `a* = (1, b-1, (b-1)b, ..., (b-1)b^(q-2))`
   induces an exact alternating jump `(-1)^(q+1) * (b - 1)` between `d = 0` and `d = (b-1)b^(q-1)`,
   yielding strict `b^q`-average contraction `‖aStarAvg b q γ‖ < 1`.
2. **Exact 3q-Digit Block Carry Absorption (`sb_block_isolation`)**: inside any good `3q`-digit
   block `0^q | a* | 0^q` of `s` where `y` has zero bottom and top guard bands `u_t = v_t = 0`,
   all carries from below are absorbed in `u_t` and all carries out of `d_t + ∑ ω_j a*_j` are
   absorbed in `v_t`, so `cubeProdZ` factors exactly over active blocks with zero boundary error.
3. **Multi-Block Exponential Decay (`multi_block_cube_decay`, `avg_multi_block_cube_decay`)**:
   averaging over `y ∈ [0, b^(3qT))` gives `≤ (1 - b^(-2q)(1 - ρ))^(goodBlockCount b q T s)`, and
   averaging over `s ∈ [0, b^(3qT))^q` gives `≤ (1 - b^(-3q^2 - 2q)(1 - ρ))^T` via `Finset.prod_univ_sum`.
-/

open Finset BigOperators Polynomial

namespace H4P.HL.UR.DC.PureDigitCube

/-! ### Verbatim Duet A Core Definitions -/

noncomputable def e (t : ℝ) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * (t : ℂ))

def sb (b : ℕ) (n : ℤ) : ℕ :=
  (Nat.digits b n.natAbs).sum

noncomputable def conjPow (k : ℕ) (z : ℂ) : ℂ :=
  if Even k then z else starRingEnd ℂ z

def cubeWeight {r : ℕ} (ω : Fin r → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin r => ω i = true)).card

noncomputable def fejerWeight (J : ℕ) (s : ℤ) : ℝ :=
  if |s| < (J : ℤ) then ((J : ℝ) - (|s| : ℝ)) / (J : ℝ) ^ 2 else 0

noncomputable def cubeProdZ {r : ℕ} (A : ℤ → ℂ) (y : ℤ) (s : Fin r → ℤ) : ℂ :=
  ∏ ω : Fin r → Bool, conjPow (cubeWeight ω) (A (y + ∑ j : Fin r, if ω j then s j else 0))

noncomputable def win (F : ℕ → ℂ) (a Y : ℕ) (y : ℤ) : ℂ :=
  if 0 ≤ y ∧ y < (Y : ℤ) then F (a + y.toNat) else 0

noncomputable def locCube (r : ℕ) (A : ℤ → ℂ) (Y J : ℕ) : ℝ :=
  ∑ s ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
    (∏ j : Fin r, fejerWeight J (s j)) *
      ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖

noncomputable def psi1 (b : ℕ) (P : ℤ[X]) (γ : ℝ) (k : ℕ) (R : ℝ[X]) (x : ℕ) : ℂ :=
  e (γ * (sb b (P.eval ((k * x : ℕ) : ℤ)) : ℝ) + R.eval (x : ℝ))

def PureSingleCube (b : ℕ) (P : ℤ[X]) (γ : ℝ) (q : ℕ) (u₀ c₁ : ℝ) : Prop :=
  ∃ C₁ : ℝ, ∃ X₁ : ℕ, ∀ X : ℕ, X₁ ≤ X → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (X : ℝ) ^ u₀ →
    ∀ a a' : ℕ, X ≤ a → a < a' → a' ≤ 2 * X → (X : ℝ) ^ (1 - c₁) < ((a' - a : ℕ) : ℝ) →
      ∃ J : ℕ, 1 ≤ J ∧ J ≤ a' - a ∧
        locCube q (win (fun x => e (γ * (sb b (P.eval ((k * x : ℕ) : ℤ)) : ℝ))) a (a' - a))
          (a' - a) J ≤ C₁ * (X : ℝ) ^ (-c₁)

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
  · rw [Nat.not_even_iff_odd.1 hk |>.neg_one_pow, neg_one_mul]
    have := e_sub 0 t; rw [zero_sub, e_zero, one_mul] at this; exact this.symm

lemma norm_cubeProdZ_e (r : ℕ) (g : ℤ → ℝ) (y : ℤ) (s : Fin r → ℤ) :
    ‖cubeProdZ (fun u => e (g u)) y s‖ = 1 := by
  unfold cubeProdZ
  rw [norm_prod]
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

/-! ### Block 1: Explicit Contraction Tuple `aStar` & Strict Contraction `‖aStarAvg‖ < 1` -/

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

/-- Alternating sum of `(-1)^|ω|` over all `ω : Fin q → Bool` vanishes for `q ≥ 1`. -/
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
      have h0 : true = false := congr_fun h2 0
      exact Bool.noConfusion h0
    rw [huniv, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ω' _ => ?_
    have hf0_zero : f0 ω' 0 = false := rfl
    have hf0_succ : ∀ j : Fin q', f0 ω' j.succ = ω' j := fun _ => rfl
    have hf1_zero : f1 ω' 0 = true := rfl
    have hf1_succ : ∀ j : Fin q', f1 ω' j.succ = ω' j := fun _ => rfl
    have hw0 : cubeWeight (f0 ω') = cubeWeight ω' := by
      unfold cubeWeight
      have h : Finset.univ.filter (fun i : Fin (q' + 1) => f0 ω' i = true) =
          (Finset.univ.filter (fun j : Fin q' => ω' j = true)).map (Fin.succEmb q') := by
        ext i; refine Fin.cases (by simp [hf0_zero]) (fun j => by simp [hf0_succ, Fin.succEmb]) i
      rw [h, Finset.card_map]
    have hw1 : cubeWeight (f1 ω') = cubeWeight ω' + 1 := by
      unfold cubeWeight
      have h : Finset.univ.filter (fun i : Fin (q' + 1) => f1 ω' i = true) =
          insert 0 ((Finset.univ.filter (fun j : Fin q' => ω' j = true)).map (Fin.succEmb q')) := by
        ext i; refine Fin.cases (by simp [hf1_zero]) (fun j => by simp [hf1_succ, Fin.succEmb]) i
      rw [h, Finset.card_insert_of_notMem (by simp [Fin.succEmb]), Finset.card_map, add_comm]
    rw [hw0, hw1, pow_succ]; ring

/-- Exact ratio between `d = (b-1)*b^(q-1)` and `d = 0` for the explicit tuple `aStar`. -/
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
    · subst hω
      simp only [↓reduceIte, one_mul]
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
        rw [hmod, hdiv, sb_of_lt b (b - 1) hb (by omega)] at h
        omega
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
        ∏ ω ∈ Finset.univ.erase top, e (((-1 : ℝ) ^ cubeWeight ω) * (((b : ℝ) - 1) * γ)) := by
      refine Finset.prod_congr rfl fun ω hω => if_neg (Finset.ne_of_mem_erase hω)
    rw [hcongr]
    have hprod_exp : ∀ (S : Finset (Fin q → Bool)) (g : (Fin q → Bool) → ℝ),
        ∏ ω ∈ S, e (g ω) = e (∑ ω ∈ S, g ω) := by
      intro S g
      induction S using Finset.induction_on with
      | empty => simp [e_zero]
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, e_add]
    rw [hprod_exp, Finset.sum_mul]
  rw [hprod_e]
  have hsum_erase : ∑ ω ∈ Finset.univ.erase top, (-1 : ℝ) ^ cubeWeight ω = (-1 : ℝ) ^ (q + 1) := by
    have h0 := sum_neg_one_pow_cubeWeight q hq
    rw [← Finset.add_sum_erase Finset.univ _ (mem_univ top), htop_wt] at h0
    rw [pow_succ]; linarith
  rw [hsum_erase]

/-- Average of `cubeProdZ` over `d ∈ [0, b^q)` for the explicit shift tuple `aStar`. -/
noncomputable def aStarAvg (b q : ℕ) (γ : ℝ) : ℂ :=
  ((b : ℂ) ^ q)⁻¹ * ∑ d ∈ range (b ^ q),
    cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) (d : ℤ) (fun j => (aStar b q j : ℤ))

/-- **Theorem 1 (`aStar_strict_contraction`)**:
For every `b ≥ 2`, `q ≥ 1`, and `γ` with `(b - 1)γ ∉ ℤ`, `‖aStarAvg b q γ‖ < 1`. -/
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
  have hrest : ‖∑ d ∈ R, F d‖ ≤ (R.card : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp [hFnorm]
  have hcardR : (2 : ℝ) + (R.card : ℝ) = ((b ^ q : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 + R.card = b ^ q)
  calc ‖(F 0 + F d1) + ∑ d ∈ R, F d‖
      ≤ ‖F 0 + F d1‖ + ‖∑ d ∈ R, F d‖ := norm_add_le _ _
    _ < 2 + (R.card : ℝ) := by linarith
    _ = ((b ^ q : ℕ) : ℝ) := hcardR

/-! ### Block 2: Exact `3q`-Digit Block Carry Absorption & Multi-Block Exponential Decay -/

/-- Value of the `t`-th base-`b` block of width `B` of `n`. -/
def blockVal (b B t n : ℕ) : ℕ :=
  (n / b ^ (t * B)) % b ^ B

/-- A `3q`-digit block `t` of `s : Fin q → ℕ` is *good* if every `s j` has block value
`aStar b q j * b^q` (i.e. `0^q | aStar_j | 0^q` in base `b`). -/
def isGoodBlock (b q t : ℕ) (s : Fin q → ℕ) : Prop :=
  ∀ j : Fin q, blockVal b (3 * q) t (s j) = aStar b q j * b ^ q

instance (b q t : ℕ) (s : Fin q → ℕ) : Decidable (isGoodBlock b q t s) := by
  unfold isGoodBlock; infer_instance

/-- Number of good `3q`-digit blocks among `t ∈ {0, ..., T - 1}`. -/
def goodBlockCount (b q T : ℕ) (s : Fin q → ℕ) : ℕ :=
  ((range T).filter (fun t => isGoodBlock b q t s)).card

lemma nat_lt_pow_self (b q : ℕ) (hb : 2 ≤ b) : q < b ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ]
    have h1 : 1 ≤ b ^ q := Nat.one_le_pow q b (by omega)
    nlinarith

/-- **Key Carry-Absorption Lemma (`sb_block_isolation`)**:
If block `t` of `s` is good (`0^q | a* | 0^q`) and block `t` of `y₀` is `0` (`0^q | 0^q | 0^q`),
then for ANY `d < b^q` and ANY `ω : Fin q → Bool`, adding `d * b^(t*3q + q)` to `y₀` changes
`s_b(y₀ + ∑ ω_j s_j)` by **exactly** `s_b(d + ∑ ω_j a*_j) - s_b(∑ ω_j a*_j)`, with zero
carry interaction below or above block `t`. -/
lemma sb_block_isolation (b q t : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q)
    (s : Fin q → ℕ) (hgood : isGoodBlock b q t s)
    (y₀ : ℕ) (hy₀ : blockVal b (3 * q) t y₀ = 0)
    (d : ℕ) (hd : d < b ^ q) (ω : Fin q → Bool) :
    sb b ((y₀ + d * b ^ (t * (3 * q) + q) + ∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) +
      sb b ((∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) =
    sb b ((y₀ + ∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) +
      sb b ((d + ∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) := by
  set B := 3 * q with hB
  set P := b ^ (t * B) with hP
  set M := b ^ B with hM
  have hPpos : 0 < P := pow_pos (by omega) _
  have hMpos : 0 < M := pow_pos (by omega) _
  have hbqpos : 0 < b ^ q := pow_pos (by omega) _
  set Aω : ℕ := ∑ j : Fin q, if ω j then aStar b q j else 0 with hAω
  set S_lo : ℕ := y₀ % P + ∑ j : Fin q, if ω j then s j % P else 0
  set S_hi : ℕ := y₀ / (P * M) + ∑ j : Fin q, if ω j then s j / (P * M) else 0
  set c_in : ℕ := S_lo / P
  -- Bound `c_in < b ^ q`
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
      dsimp only [c_in]
      have : S_lo / P < q + 1 := (Nat.div_lt_iff_lt_mul hPpos).2 hSlo_lt
      omega
    exact lt_of_le_of_lt hdiv_le (nat_lt_pow_self b q hb)
  -- Helper: decompose any `n` at `P` and `P * M`
  have hdecomp : ∀ n : ℕ, n = (n / (P * M)) * (P * M) + blockVal b B t n * P + n % P := by
    intro n
    have h1 := Nat.div_add_mod n P
    have h2 := Nat.div_add_mod (n / P) M
    have h3 : (n / P) / M = n / (P * M) := Nat.div_div_eq_div_mul n P M
    unfold blockVal
    rw [← hP, ← hM]
    calc n = P * (n / P) + n % P := h1.symm
      _ = P * (M * (n / P / M) + n / P % M) + n % P := by rw [h2]
      _ = (n / (P * M)) * (P * M) + n / P % M * P + n % P := by rw [h3]; ring
  -- Compute `y₀ + x * b^(t*B + q) + ∑ ω_j s_j` for any `x < b^q`
  have hval : ∀ x : ℕ, x < b ^ q →
      sb b ((y₀ + x * b ^ (t * B + q) + ∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) =
        sb b (S_hi : ℤ) + sb b ((x + Aω : ℕ) : ℤ) + sb b (c_in : ℤ) + sb b ((S_lo % P : ℕ) : ℤ) := by
    intro x hx
    -- Show `y₀ + x * b^(t*B + q) + ∑ ω_j s_j = S_hi * (P * M) + ((x + Aω) * b^q + c_in) * P + S_lo % P`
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
            have hj := hdecomp (s j)
            rw [hgood j] at hj
            linarith
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
        rfl
      have hpow : b ^ (t * B + q) = b ^ q * P := by rw [pow_add, mul_comm]
      have hSlo_dm : c_in * P + S_lo % P = S_lo := by
        dsimp only [c_in]; rw [mul_comm]; exact Nat.div_add_mod S_lo P
      dsimp only [S_hi, S_lo] at hSlo_dm ⊢
      rw [hpow, hs_eq]
      nlinarith
    -- Bound `(x + Aω) * b^q + c_in < M = b^(3q)`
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
    rw [hsum_eq]
    have hsplit1 := sb_split_pow b hb (t * B) ((S_hi * M + ((x + Aω) * b ^ q + c_in)) * P + S_lo % P)
    rw [← hP, mul_comm _ P, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt S_lo hPpos),
      Nat.mul_add_div hPpos, Nat.div_eq_of_lt (Nat.mod_lt S_lo hPpos), add_zero] at hsplit1
    have hsplit2 := sb_split_pow b hb B (S_hi * M + ((x + Aω) * b ^ q + c_in))
    rw [← hM, mul_comm S_hi M, Nat.mul_add_mod, Nat.mod_eq_of_lt hmid_lt,
      Nat.mul_add_div hMpos, Nat.div_eq_of_lt hmid_lt, add_zero] at hsplit2
    have hsplit3 := sb_split_pow b hb q ((x + Aω) * b ^ q + c_in)
    rw [mul_comm (x + Aω), Nat.mul_add_mod, Nat.mod_eq_of_lt hcin_lt,
      Nat.mul_add_div hbqpos, Nat.div_eq_of_lt hcin_lt, add_zero] at hsplit3
    rw [mul_comm _ P, hsplit1, mul_comm S_hi M, hsplit2, mul_comm (x + Aω), hsplit3]; ring
  have h1 := hval d hd
  have h2 := hval 0 hbqpos
  simp only [zero_mul, add_zero, zero_add] at h2
  omega

/-- Single-block multiplicative factorization of `cubeProdZ` when `y₀` has zero block `t` and
`s` has good block `t`. -/
lemma cubeProdZ_block_step (b q t : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q) (γ : ℝ)
    (s : Fin q → ℕ) (hgood : isGoodBlock b q t s)
    (y₀ : ℕ) (hy₀ : blockVal b (3 * q) t y₀ = 0)
    (d : ℕ) (hd : d < b ^ q) :
    cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) ((y₀ + d * b ^ (t * (3 * q) + q) : ℕ) : ℤ)
        (fun j => (s j : ℤ)) =
      cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) (y₀ : ℤ) (fun j => (s j : ℤ)) *
        starRingEnd ℂ (cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) 0 (fun j => (aStar b q j : ℤ))) *
        cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) (d : ℤ) (fun j => (aStar b q j : ℤ)) := by
  unfold cubeProdZ
  rw [map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω _ => ?_
  have hiso := sb_block_isolation b q t hb hq s hgood y₀ hy₀ d hd ω
  have hcast_s : (∑ j : Fin q, if ω j then (s j : ℤ) else 0) =
      ((∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) := by
    push_cast; refine Finset.sum_congr rfl fun j _ => by cases ω j <;> simp
  have hcast_a : (∑ j : Fin q, if ω j then (aStar b q j : ℤ) else 0) =
      ((∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) := by
    push_cast; refine Finset.sum_congr rfl fun j _ => by cases ω j <;> simp
  rw [hcast_s, hcast_a, zero_add]
  have hadd1 : ((y₀ + d * b ^ (t * (3 * q) + q) : ℕ) : ℤ) +
      ((∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) =
      ((y₀ + d * b ^ (t * (3 * q) + q) + ∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) := by
    push_cast; rfl
  have hadd2 : (y₀ : ℤ) + ((∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) =
      ((y₀ + ∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) := by push_cast; rfl
  have hadd3 : (d : ℤ) + ((∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) =
      ((d + ∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) := by push_cast; rfl
  rw [hadd1, hadd2, hadd3]
  simp only [conjPow_e]
  have hconj : starRingEnd ℂ (e (((-1 : ℝ) ^ cubeWeight ω) *
      (γ * (sb b ((∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) : ℝ)))) =
      e (-(((-1 : ℝ) ^ cubeWeight ω) *
      (γ * (sb b ((∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) : ℝ)))) := by
    have := e_sub 0 (((-1 : ℝ) ^ cubeWeight ω) *
      (γ * (sb b ((∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) : ℝ)))
    rw [zero_sub, e_zero, one_mul] at this; exact this.symm
  rw [hconj, ← e_add, ← e_add]
  congr 1
  have hisoR : (sb b ((y₀ + d * b ^ (t * (3 * q) + q) + ∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) : ℝ) +
      (sb b ((∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) : ℝ) =
    (sb b ((y₀ + ∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) : ℝ) +
      (sb b ((d + ∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) : ℝ) := by
    exact_mod_cast hiso
  have hdiff : (sb b ((y₀ + d * b ^ (t * (3 * q) + q) + ∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) : ℝ) =
      (sb b ((y₀ + ∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) : ℝ) -
      (sb b ((∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) : ℝ) +
      (sb b ((d + ∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) : ℝ) := by linarith
  rw [hdiff]; ring

/-! ### Stage 2: Block Decomposition Bijection & Multi-Block Exponential Decay -/

/-- Reconstruct an integer `< b^(T * B)` from its `T` base-`b^B` blocks. -/
def fromBlocks (b B T : ℕ) (blk : Fin T → ℕ) : ℕ :=
  ∑ t : Fin T, blk t * b ^ (t.val * B)

lemma blockVal_add_mul_pow_ne (b B t t₀ y₀ v₀ : ℕ) (hb : 2 ≤ b)
    (hy₀ : blockVal b B t₀ y₀ = 0) (hv₀ : v₀ < b ^ B) (hne : t ≠ t₀) :
    blockVal b B t (y₀ + v₀ * b ^ (t₀ * B)) = blockVal b B t y₀ := by
  have hPpos : 0 < b ^ (t * B) := pow_pos (by omega) _
  have hMpos : 0 < b ^ B := pow_pos (by omega) _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `t < t₀`: `t * B + B ≤ t₀ * B`, so `v₀ * b^(t₀ * B)` is a multiple of `b^(t * B) * b^B`.
    have hle : (t + 1) * B ≤ t₀ * B := Nat.mul_le_mul_right B hlt
    have hpow : b ^ (t₀ * B) = b ^ (t * B) * (b ^ B * b ^ (t₀ * B - (t + 1) * B)) := by
      rw [← pow_add, ← pow_add]; congr 1
      have : t * B + (B + (t₀ * B - (t + 1) * B)) = (t + 1) * B + (t₀ * B - (t + 1) * B) := by
        rw [Nat.add_mul, one_mul]; omega
      omega
    unfold blockVal
    rw [hpow, show v₀ * (b ^ (t * B) * (b ^ B * b ^ (t₀ * B - (t + 1) * B))) =
      b ^ (t * B) * (b ^ B * (v₀ * b ^ (t₀ * B - (t + 1) * B))) by ring,
      Nat.add_mul_div_left _ _ hPpos, Nat.add_mul_mod_self_left]
  · -- `t₀ < t`: `(t₀ + 1) * B ≤ t * B`, and block `t₀` of `y₀` is `0`, so no carry past `(t₀ + 1) * B`.
    have hP0pos : 0 < b ^ (t₀ * B) := pow_pos (by omega) _
    have hQpos : 0 < b ^ ((t₀ + 1) * B) := pow_pos (by omega) _
    have hQeq : b ^ ((t₀ + 1) * B) = b ^ (t₀ * B) * b ^ B := by
      rw [Nat.add_mul, one_mul, pow_add]
    have hy0_decomp : y₀ = b ^ ((t₀ + 1) * B) * (y₀ / b ^ ((t₀ + 1) * B)) + y₀ % b ^ (t₀ * B) := by
      have h1 := Nat.div_add_mod y₀ (b ^ (t₀ * B))
      have h2 := Nat.div_add_mod (y₀ / b ^ (t₀ * B)) (b ^ B)
      have h3 : (y₀ / b ^ (t₀ * B)) / b ^ B = y₀ / b ^ ((t₀ + 1) * B) := by
        rw [Nat.div_div_eq_div_mul, ← hQeq]
      unfold blockVal at hy₀
      rw [hy₀, add_zero, h3] at h2
      calc y₀ = b ^ (t₀ * B) * (y₀ / b ^ (t₀ * B)) + y₀ % b ^ (t₀ * B) := h1.symm
        _ = b ^ (t₀ * B) * (b ^ B * (y₀ / b ^ ((t₀ + 1) * B))) + y₀ % b ^ (t₀ * B) := by rw [← h2]
        _ = b ^ ((t₀ + 1) * B) * (y₀ / b ^ ((t₀ + 1) * B)) + y₀ % b ^ (t₀ * B) := by rw [hQeq]; ring
    have hrem_lt : v₀ * b ^ (t₀ * B) + y₀ % b ^ (t₀ * B) < b ^ ((t₀ + 1) * B) := by
      have hmod_lt : y₀ % b ^ (t₀ * B) < b ^ (t₀ * B) := Nat.mod_lt y₀ hP0pos
      rw [hQeq]
      calc v₀ * b ^ (t₀ * B) + y₀ % b ^ (t₀ * B)
          < v₀ * b ^ (t₀ * B) + b ^ (t₀ * B) := Nat.add_lt_add_left hmod_lt _
        _ = (v₀ + 1) * b ^ (t₀ * B) := by ring
        _ ≤ b ^ B * b ^ (t₀ * B) := Nat.mul_le_mul_right _ hv₀
        _ = b ^ (t₀ * B) * b ^ B := mul_comm _ _
    have hdiv_eq : (y₀ + v₀ * b ^ (t₀ * B)) / b ^ ((t₀ + 1) * B) = y₀ / b ^ ((t₀ + 1) * B) := by
      conv_lhs => rw [hy0_decomp]
      rw [add_assoc, add_comm (y₀ % b ^ (t₀ * B)),
        Nat.mul_add_div hQpos, Nat.div_eq_of_lt hrem_lt, add_zero]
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
    unfold fromBlocks
    rw [Fin.sum_univ_castSucc]
    have hih : (∑ i : Fin T, blk i.castSucc * b ^ (i.val * B)) < b ^ (T * B) :=
      fromBlocks_lt b B hb T (fun i => blk i.castSucc) (fun i => hblk i.castSucc)
    have hlast : blk (Fin.last T) < b ^ B := hblk (Fin.last T)
    simp only [Fin.val_castSucc, Fin.val_last]
    have hpow : b ^ ((T + 1) * B) = b ^ B * b ^ (T * B) := by
      rw [Nat.add_mul, one_mul, pow_add, mul_comm]
    rw [hpow]
    calc (∑ i : Fin T, blk i.castSucc * b ^ (i.val * B)) + blk (Fin.last T) * b ^ (T * B)
        < b ^ (T * B) + blk (Fin.last T) * b ^ (T * B) := Nat.add_lt_add_right hih _
      _ = (blk (Fin.last T) + 1) * b ^ (T * B) := by ring
      _ ≤ b ^ B * b ^ (T * B) := Nat.mul_le_mul_right _ hlast

lemma blockVal_fromBlocks (b B T : ℕ) (hb : 2 ≤ b) (blk : Fin T → ℕ)
    (hblk : ∀ t, blk t < b ^ B) (t₀ : Fin T) :
    blockVal b B t₀.val (fromBlocks b B T blk) = blk t₀ := by
  unfold fromBlocks
  rw [← Finset.add_sum_erase Finset.univ _ (mem_univ t₀), add_comm]
  set rest := ∑ t ∈ Finset.univ.erase t₀, blk t * b ^ (t.val * B)
  have hrest_zero : blockVal b B t₀.val rest = 0 := by
    have := blockVal_fromBlocks_zero_of_not_mem b B T hb (Finset.univ.erase t₀) blk
      (fun t _ => hblk t) 0 (fun t _ => by simp [blockVal]) t₀ (notMem_erase t₀ _)
      (by simp [blockVal])
    simpa [rest] using this
  have hPpos : 0 < b ^ (t₀.val * B) := pow_pos (by omega) _
  have hQpos : 0 < b ^ ((t₀.val + 1) * B) := pow_pos (by omega) _
  have hQeq : b ^ ((t₀.val + 1) * B) = b ^ (t₀.val * B) * b ^ B := by
    rw [Nat.add_mul, one_mul, pow_add]
  have hrest_decomp : rest = b ^ ((t₀.val + 1) * B) * (rest / b ^ ((t₀.val + 1) * B)) +
      rest % b ^ (t₀.val * B) := by
    have h1 := Nat.div_add_mod rest (b ^ (t₀.val * B))
    have h2 := Nat.div_add_mod (rest / b ^ (t₀.val * B)) (b ^ B)
    have h3 : (rest / b ^ (t₀.val * B)) / b ^ B = rest / b ^ ((t₀.val + 1) * B) := by
      rw [Nat.div_div_eq_div_mul, ← hQeq]
    unfold blockVal at hrest_zero
    rw [hrest_zero, add_zero, h3] at h2
    calc rest = b ^ (t₀.val * B) * (rest / b ^ (t₀.val * B)) + rest % b ^ (t₀.val * B) := h1.symm
      _ = b ^ (t₀.val * B) * (b ^ B * (rest / b ^ ((t₀.val + 1) * B))) +
          rest % b ^ (t₀.val * B) := by rw [← h2]
      _ = b ^ ((t₀.val + 1) * B) * (rest / b ^ ((t₀.val + 1) * B)) +
          rest % b ^ (t₀.val * B) := by rw [hQeq]; ring
  unfold blockVal
  conv_lhs => rw [hrest_decomp]
  rw [show b ^ ((t₀.val + 1) * B) * (rest / b ^ ((t₀.val + 1) * B)) + rest % b ^ (t₀.val * B) +
      blk t₀ * b ^ (t₀.val * B) =
      b ^ (t₀.val * B) * (b ^ B * (rest / b ^ ((t₀.val + 1) * B)) + blk t₀) +
      rest % b ^ (t₀.val * B) by rw [hQeq]; ring,
    Nat.mul_add_div hPpos, Nat.div_eq_of_lt (Nat.mod_lt rest hPpos), add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (hblk t₀)]

lemma fromBlocks_toBlocks (b B : ℕ) (hb : 2 ≤ b) :
    ∀ (T n : ℕ), n < b ^ (T * B) → fromBlocks b B T (fun t => blockVal b B t.val n) = n
  | 0, n, hn => by
    simp only [zero_mul, pow_zero, Nat.lt_one_iff] at hn
    simp [fromBlocks, hn]
  | T + 1, n, hn => by
    unfold fromBlocks
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hPpos : 0 < b ^ (T * B) := pow_pos (by omega) _
    have hmod_lt : n % b ^ (T * B) < b ^ (T * B) := Nat.mod_lt n hPpos
    have hih := fromBlocks_toBlocks b B hb T (n % b ^ (T * B)) hmod_lt
    have hcongr : (∑ i : Fin T, blockVal b B i.val n * b ^ (i.val * B)) =
        ∑ i : Fin T, blockVal b B i.val (n % b ^ (T * B)) * b ^ (i.val * B) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      unfold blockVal
      have hle : (i.val + 1) * B ≤ T * B := Nat.mul_le_mul_right B i.isLt
      have hpow : b ^ (T * B) = b ^ (i.val * B) * (b ^ B * b ^ (T * B - (i.val + 1) * B)) := by
        rw [← pow_add, ← pow_add]; congr 1
        have : i.val * B + (B + (T * B - (i.val + 1) * B)) =
            (i.val + 1) * B + (T * B - (i.val + 1) * B) := by rw [Nat.add_mul, one_mul]; omega
        omega
      have hdiv_mod : (n % b ^ (T * B)) / b ^ (i.val * B) =
          (n / b ^ (i.val * B)) % (b ^ B * b ^ (T * B - (i.val + 1) * B)) := by
        rw [hpow, Nat.mod_mul_right_div_self]
      rw [hdiv_mod, Nat.mod_mul_right_mod]
    unfold fromBlocks at hih
    rw [hcongr, hih]
    have hdiv_lt : n / b ^ (T * B) < b ^ B := by
      rw [Nat.div_lt_iff_lt_mul hPpos, ← pow_add]
      simpa [Nat.add_mul, one_mul, add_comm] using hn
    unfold blockVal
    rw [Nat.mod_eq_of_lt hdiv_lt, mul_comm _ (b ^ (T * B)), add_comm]
    exact Nat.div_add_mod n (b ^ (T * B))

/-- Bijection between `range (b^(T * B))` and `T`-tuples of blocks in `range (b^B)`. -/
lemma sum_range_pow_mul_eq_sum_piFinset {M : Type*} [AddCommMonoid M]
    (b B T : ℕ) (hb : 2 ≤ b) (f : ℕ → M) :
    ∑ n ∈ range (b ^ (T * B)), f n =
      ∑ blk ∈ Fintype.piFinset (fun _ : Fin T => range (b ^ B)), f (fromBlocks b B T blk) := by
  refine Finset.sum_bij (fun n _ => fun t : Fin T => blockVal b B t.val n) ?_ ?_ ?_ ?_
  · intro n _
    rw [Fintype.mem_piFinset]
    intro t
    exact mem_range.2 (Nat.mod_lt _ (pow_pos (by omega) B))
  · intro n₁ hn₁ n₂ hn₂ heq
    have h1 := fromBlocks_toBlocks b B hb T n₁ (mem_range.1 hn₁)
    have h2 := fromBlocks_toBlocks b B hb T n₂ (mem_range.1 hn₂)
    rw [← h1, ← h2, heq]
  · intro blk hblk
    rw [Fintype.mem_piFinset] at hblk
    refine ⟨fromBlocks b B T blk, mem_range.2 (fromBlocks_lt b B hb T blk (fun t => mem_range.1 (hblk t))), ?_⟩
    funext t
    exact blockVal_fromBlocks b B T hb blk (fun t' => mem_range.1 (hblk t')) t
  · intro n hn
    rw [fromBlocks_toBlocks b B hb T n (mem_range.1 hn)]

/-- Updating one coordinate of `Fintype.piFinset` from `{0}` to `A` splits the sum into an
outer sum over `v ∈ A` and an inner sum over the remaining coordinates. -/
lemma sum_piFinset_update {α : Type*} [Fintype α] [DecidableEq α] {M : Type*} [AddCommMonoid M]
    (s : α → Finset ℕ) (t₀ : α) (A : Finset ℕ) (ht₀ : s t₀ = {0})
    (f : (α → ℕ) → M) :
    ∑ g ∈ Fintype.piFinset (Function.update s t₀ A), f g =
      ∑ v ∈ A, ∑ g ∈ Fintype.piFinset s, f (Function.update g t₀ v) := by
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ => Function.update p.2 t₀ p.1) ?_ ?_ ?_ ?_).symm
  · intro ⟨v, g⟩ hp
    rw [Finset.mem_product, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    intro t
    by_cases ht : t = t₀
    · subst ht; simp [hp.1]
    · simp [ht, hp.2 t]
  · intro ⟨v₁, g₁⟩ hp₁ ⟨v₂, g₂⟩ hp₂ heq
    rw [Finset.mem_product, Fintype.mem_piFinset] at hp₁ hp₂
    have hv : v₁ = v₂ := by simpa using congr_fun heq t₀
    have hg : g₁ = g₂ := by
      funext t
      by_cases ht : t = t₀
      · subst ht
        have h1 : g₁ t ∈ ({0} : Finset ℕ) := ht₀ ▸ hp₁.2 t
        have h2 : g₂ t ∈ ({0} : Finset ℕ) := ht₀ ▸ hp₂.2 t
        simp only [mem_singleton] at h1 h2; rw [h1, h2]
      · simpa [ht] using congr_fun heq t
    exact Prod.ext hv hg
  · intro h hh
    rw [Fintype.mem_piFinset] at hh
    refine ⟨(h t₀, Function.update h t₀ 0), ?_, ?_⟩
    · rw [Finset.mem_product, Fintype.mem_piFinset]
      refine ⟨by simpa using hh t₀, fun t => ?_⟩
      by_cases ht : t = t₀
      · subst ht; simp [ht₀]
      · simpa [ht] using hh t
    · funext t; by_cases ht : t = t₀ <;> simp [ht]
  · intro _ _; rfl

/-- Single-block contraction factor `θ = 1 - b^(-2q) * (1 - ‖aStarAvg b q γ‖)`. -/
noncomputable def blockTheta (b q : ℕ) (γ : ℝ) : ℝ :=
  1 - ((b ^ (2 * q) : ℕ) : ℝ)⁻¹ * (1 - ‖aStarAvg b q γ‖)

lemma blockTheta_nonneg (b q : ℕ) (hb : 2 ≤ b) (γ : ℝ) : 0 ≤ blockTheta b q γ := by
  unfold blockTheta
  have h1 : (1 : ℝ) ≤ ((b ^ (2 * q) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow (2 * q) b (by omega)
  have hinv : ((b ^ (2 * q) : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have h2 : 1 - ‖aStarAvg b q γ‖ ≤ 1 := by linarith [norm_nonneg (aStarAvg b q γ)]
  have hinv0 : (0 : ℝ) ≤ ((b ^ (2 * q) : ℕ) : ℝ)⁻¹ := by positivity
  nlinarith

lemma blockTheta_lt_one (b q : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) :
    blockTheta b q γ < 1 := by
  unfold blockTheta
  have hrho : ‖aStarAvg b q γ‖ < 1 := aStar_strict_contraction b q hb hq γ hγ
  have hinv : (0 : ℝ) < ((b ^ (2 * q) : ℕ) : ℝ)⁻¹ := by positivity
  nlinarith

lemma multi_block_cube_decay_aux (b q T : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q) (γ : ℝ)
    (s : Fin q → ℕ) (S : Finset (Fin T)) :
    ∀ (y₀ : ℕ), (∀ t ∈ S, blockVal b (3 * q) t.val y₀ = 0) →
      ‖∑ blk ∈ Fintype.piFinset (fun t : Fin T => if t ∈ S then range (b ^ (3 * q)) else {0}),
          cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
            ((y₀ + ∑ t ∈ S, blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
            (fun j => (s j : ℤ))‖ ≤
        ∏ t ∈ S, (((b ^ (3 * q) : ℕ) : ℝ) *
          (if isGoodBlock b q t.val s then blockTheta b q γ else 1)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro y₀ _
    have hsing : Fintype.piFinset (fun _ : Fin T => ({0} : Finset ℕ)) = {fun _ => 0} := by
      ext g; simp [Fintype.mem_piFinset, funext_iff]
    simp only [notMem_empty, ↓reduceIte, hsing, sum_singleton, sum_empty, add_zero, prod_empty]
    rw [norm_cubeProdZ_e]
  | @insert t₀ S' ht₀ ih =>
    intro y₀ hy₀
    set fS : Fin T → Finset ℕ := fun t => if t ∈ S' then range (b ^ (3 * q)) else {0}
    have hfS_upd : (fun t : Fin T => if t ∈ insert t₀ S' then range (b ^ (3 * q)) else {0}) =
        Function.update fS t₀ (range (b ^ (3 * q))) := by
      funext t
      by_cases ht : t = t₀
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
          ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have hne : t ≠ t₀ := fun h => ht₀ (h ▸ ht)
        rw [Function.update_of_ne hne]
      rw [hcongr]; ring
    have hrewrite :
        ∑ v ∈ range (b ^ (3 * q)), ∑ blk ∈ Fintype.piFinset fS,
          cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
            ((y₀ + ∑ t ∈ insert t₀ S', Function.update blk t₀ v t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
            (fun j => (s j : ℤ)) =
        ∑ v ∈ range (b ^ (3 * q)), ∑ blk ∈ Fintype.piFinset fS,
          cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
            (((y₀ + v * b ^ (t₀.val * (3 * q))) + ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
            (fun j => (s j : ℤ)) := by
      refine Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun blk hblk => ?_
      rw [hsum_rew v hv blk hblk]
    rw [hrewrite, Finset.prod_insert ht₀]
    set P_S : ℝ := ∏ t ∈ S', (((b ^ (3 * q) : ℕ) : ℝ) *
      (if isGoodBlock b q t.val s then blockTheta b q γ else 1))
    have hinner_bound : ∀ v ∈ range (b ^ (3 * q)),
        ‖∑ blk ∈ Fintype.piFinset fS,
          cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
            (((y₀ + v * b ^ (t₀.val * (3 * q))) + ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
            (fun j => (s j : ℤ))‖ ≤ P_S := by
      intro v hv
      apply ih (y₀ + v * b ^ (t₀.val * (3 * q)))
      intro t ht
      have hne : t.val ≠ t₀.val := fun h => ht₀ (Fin.ext h ▸ ht)
      rw [blockVal_add_mul_pow_ne b (3 * q) t.val t₀.val y₀ v hb
        (hy₀ t₀ (mem_insert_self t₀ S')) (mem_range.1 hv) hne]
      exact hy₀ t (mem_insert_of_mem ht)
    by_cases hgood : isGoodBlock b q t₀.val s
    · rw [if_pos hgood]
      -- Split `range (b^(3q))` into active multiples `d * b^q` (`d < b^q`) and the rest.
      set A : Finset ℕ := (range (b ^ q)).image (fun d => d * b ^ q)
      have hinj : ∀ d₁ ∈ range (b ^ q), ∀ d₂ ∈ range (b ^ q), d₁ * b ^ q = d₂ * b ^ q → d₁ = d₂ :=
        fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) q) h
      have hA_sub : A ⊆ range (b ^ (3 * q)) := by
        intro v hv
        simp only [A, mem_image, mem_range] at hv ⊢
        rcases hv with ⟨d, hd, rfl⟩
        have h1 : b ^ q * b ^ q ≤ b ^ (3 * q) := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        calc d * b ^ q < b ^ q * b ^ q := Nat.mul_lt_mul_of_pos_right hd (pow_pos (by omega) q)
          _ ≤ b ^ (3 * q) := h1
      rw [← Finset.sum_sdiff hA_sub]
      -- Active part factors via `cubeProdZ_block_step`!
      have hact_eq :
          ∑ v ∈ A, ∑ blk ∈ Fintype.piFinset fS,
            cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
              (((y₀ + v * b ^ (t₀.val * (3 * q))) + ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
              (fun j => (s j : ℤ)) =
          (starRingEnd ℂ (cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) 0 (fun j => (aStar b q j : ℤ))) *
            (((b : ℂ) ^ q) * aStarAvg b q γ)) *
          (∑ blk ∈ Fintype.piFinset fS,
            cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
              ((y₀ + ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
              (fun j => (s j : ℤ))) := by
        rw [Finset.sum_image hinj]
        have hterm : ∀ d ∈ range (b ^ q), ∀ blk ∈ Fintype.piFinset fS,
            cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
              (((y₀ + d * b ^ q * b ^ (t₀.val * (3 * q))) +
                ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
              (fun j => (s j : ℤ)) =
            (starRingEnd ℂ (cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) 0 (fun j => (aStar b q j : ℤ))) *
              cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) (d : ℤ) (fun j => (aStar b q j : ℤ))) *
            cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
              ((y₀ + ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
              (fun j => (s j : ℤ)) := by
          intro d hd blk hblk
          rw [Fintype.mem_piFinset] at hblk
          have hblk_lt : ∀ t ∈ S', blk t < b ^ (3 * q) := fun t ht => by
            simpa [fS, ht] using hblk t
          have hzero : blockVal b (3 * q) t₀.val (y₀ + ∑ t ∈ S', blk t * b ^ (t.val * (3 * q))) = 0 :=
            blockVal_fromBlocks_zero_of_not_mem b (3 * q) T hb S' blk hblk_lt y₀
              (fun t ht => hy₀ t (mem_insert_of_mem ht)) t₀ ht₀ (hy₀ t₀ (mem_insert_self t₀ S'))
          have harg : (y₀ + d * b ^ q * b ^ (t₀.val * (3 * q))) +
              ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) =
              (y₀ + ∑ t ∈ S', blk t * b ^ (t.val * (3 * q))) + d * b ^ (t₀.val * (3 * q) + q) := by
            rw [pow_add]; ring
          rw [harg, cubeProdZ_block_step b q t₀.val hb hq γ s hgood _ hzero d (mem_range.1 hd)]
          ring
        have h1 :
            ∑ d ∈ range (b ^ q), ∑ blk ∈ Fintype.piFinset fS,
              cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
                (((y₀ + d * b ^ q * b ^ (t₀.val * (3 * q))) +
                  ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
                (fun j => (s j : ℤ)) =
            ∑ d ∈ range (b ^ q), ∑ blk ∈ Fintype.piFinset fS,
              (starRingEnd ℂ (cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) 0 (fun j => (aStar b q j : ℤ))) *
                cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) (d : ℤ) (fun j => (aStar b q j : ℤ))) *
              cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
                ((y₀ + ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
                (fun j => (s j : ℤ)) :=
          Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun blk hblk => hterm d hd blk hblk
        rw [h1]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        congr 1
        rw [← Finset.mul_sum]
        congr 1
        unfold aStarAvg
        have hbq_ne : ((b : ℂ) ^ q) ≠ 0 := pow_ne_zero q (Nat.cast_ne_zero.2 (by omega))
        rw [mul_inv_cancel_left₀ hbq_ne]
      have hact_norm :
          ‖∑ v ∈ A, ∑ blk ∈ Fintype.piFinset fS,
            cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
              (((y₀ + v * b ^ (t₀.val * (3 * q))) + ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
              (fun j => (s j : ℤ))‖ ≤
          ((b ^ q : ℕ) : ℝ) * ‖aStarAvg b q γ‖ * P_S := by
        rw [hact_eq, norm_mul, norm_mul, Complex.norm_conj, norm_cubeProdZ_e, one_mul,
          norm_mul, norm_pow, Complex.norm_natCast, ← Nat.cast_pow]
        have hih0 := ih y₀ (fun t ht => hy₀ t (mem_insert_of_mem ht))
        exact mul_le_mul_of_nonneg_left hih0 (by positivity)
      have hrest_norm :
          ‖∑ v ∈ range (b ^ (3 * q)) \ A, ∑ blk ∈ Fintype.piFinset fS,
            cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
              (((y₀ + v * b ^ (t₀.val * (3 * q))) + ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
              (fun j => (s j : ℤ))‖ ≤
          (((b ^ (3 * q) : ℕ) : ℝ) - ((b ^ q : ℕ) : ℝ)) * P_S := by
        refine (norm_sum_le _ _).trans ?_
        have hle : ∑ v ∈ range (b ^ (3 * q)) \ A,
            ‖∑ blk ∈ Fintype.piFinset fS,
              cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
                (((y₀ + v * b ^ (t₀.val * (3 * q))) + ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
                (fun j => (s j : ℤ))‖ ≤
            ∑ _v ∈ range (b ^ (3 * q)) \ A, P_S :=
          Finset.sum_le_sum fun v hv => hinner_bound v (Finset.mem_sdiff.1 hv).1
        refine hle.trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hA_sub, Finset.card_range]
        have hAcard : A.card = b ^ q := by
          rw [Finset.card_image_of_injOn (fun d₁ h₁ d₂ h₂ h => hinj d₁ h₁ d₂ h₂ h), Finset.card_range]
        rw [hAcard]
        have hle_pow : b ^ q ≤ b ^ (3 * q) := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.cast_sub hle_pow]
      have htheta_eq : (((b ^ (3 * q) : ℕ) : ℝ) - ((b ^ q : ℕ) : ℝ)) +
          ((b ^ q : ℕ) : ℝ) * ‖aStarAvg b q γ‖ =
          ((b ^ (3 * q) : ℕ) : ℝ) * blockTheta b q γ := by
        unfold blockTheta
        have h3q : ((b ^ (3 * q) : ℕ) : ℝ) = ((b ^ (2 * q) : ℕ) : ℝ) * ((b ^ q : ℕ) : ℝ) := by
          exact_mod_cast (show b ^ (3 * q) = b ^ (2 * q) * b ^ q by rw [← pow_add]; congr 1; omega)
        have h2q_ne : ((b ^ (2 * q) : ℕ) : ℝ) ≠ 0 := by positivity
        rw [mul_sub, mul_one, h3q]
        field_simp [h2q_ne]
        ring
      calc ‖(∑ v ∈ range (b ^ (3 * q)) \ A, _) + (∑ v ∈ A, _)‖
          ≤ ‖∑ v ∈ range (b ^ (3 * q)) \ A, _‖ + ‖∑ v ∈ A, _‖ := norm_add_le _ _
        _ ≤ (((b ^ (3 * q) : ℕ) : ℝ) - ((b ^ q : ℕ) : ℝ)) * P_S +
            ((b ^ q : ℕ) : ℝ) * ‖aStarAvg b q γ‖ * P_S := add_le_add hrest_norm hact_norm
        _ = ((((b ^ (3 * q) : ℕ) : ℝ) - ((b ^ q : ℕ) : ℝ)) +
            ((b ^ q : ℕ) : ℝ) * ‖aStarAvg b q γ‖) * P_S := by ring
        _ = ((b ^ (3 * q) : ℕ) : ℝ) * blockTheta b q γ * P_S := by rw [htheta_eq]
    · rw [if_neg hgood, mul_one]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ v ∈ range (b ^ (3 * q)),
            ‖∑ blk ∈ Fintype.piFinset fS,
              cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
                (((y₀ + v * b ^ (t₀.val * (3 * q))) + ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
                (fun j => (s j : ℤ))‖
          ≤ ∑ _v ∈ range (b ^ (3 * q)), P_S := Finset.sum_le_sum fun v hv => hinner_bound v hv
        _ = ((b ^ (3 * q) : ℕ) : ℝ) * P_S := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]

/-- **Theorem 2 (`multi_block_cube_decay`)**:
For any `b ≥ 2`, `q ≥ 1`, `T : ℕ`, `γ : ℝ`, and any shift tuple `s : Fin q → ℕ`, the full
`b^(3qT)`-period cube sum decays exponentially in `goodBlockCount b q T s`. -/
theorem multi_block_cube_decay (b q T : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q) (γ : ℝ)
    (s : Fin q → ℕ) :
    ‖((b : ℂ) ^ (3 * q * T))⁻¹ *
      ∑ y ∈ range (b ^ (3 * q * T)),
        cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) (y : ℤ) (fun j => (s j : ℤ))‖ ≤
      (blockTheta b q γ) ^ (goodBlockCount b q T s) := by
  have hmul : 3 * q * T = T * (3 * q) := by ring
  rw [hmul, sum_range_pow_mul_eq_sum_piFinset b (3 * q) T hb]
  have haux := multi_block_cube_decay_aux b q T hb hq γ s Finset.univ 0 (fun _ _ => by simp [blockVal])
  simp only [mem_univ, ↓reduceIte, zero_add] at haux
  have hprod_eq : ∏ t : Fin T, (((b ^ (3 * q) : ℕ) : ℝ) *
      (if isGoodBlock b q t.val s then blockTheta b q γ else 1)) =
      ((b ^ (T * (3 * q)) : ℕ) : ℝ) * (blockTheta b q γ) ^ (goodBlockCount b q T s) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    · exact_mod_cast (show (b ^ (3 * q)) ^ T = b ^ (T * (3 * q)) by rw [← pow_mul, mul_comm])
    · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 1
      unfold goodBlockCount
      refine Finset.card_bij (fun (t : Fin T) _ => t.val) ?_ ?_ ?_
      · intro t ht
        simp only [mem_filter, mem_univ, true_and, mem_range] at ht ⊢
        exact ⟨t.isLt, ht⟩
      · intro t₁ _ t₂ _ h; exact Fin.ext h
      · intro k hk
        simp only [mem_filter, mem_range] at hk
        exact ⟨⟨k, hk.1⟩, by simp [hk.2], rfl⟩
  rw [hprod_eq] at haux
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, ← Nat.cast_pow]
  have hpos : (0 : ℝ) < ((b ^ (T * (3 * q)) : ℕ) : ℝ) := by positivity
  rw [inv_mul_le_iff₀ hpos]
  exact haux

/-- Averaged per-block contraction constant `η = 1 - b^(-3q^2 - 2q) * (1 - ‖aStarAvg b q γ‖)`. -/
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

/-- **Theorem 3 (`avg_multi_block_cube_decay`)**:
Averaging the `b^(3qT)`-period cube sum over all shift tuples `s ∈ [0, b^(3qT))^q` yields
unconditional exponential decay `(avgBlockEta b q γ) ^ T` with `avgBlockEta b q γ < 1`. -/
theorem avg_multi_block_cube_decay (b q T : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q) (γ : ℝ) :
    (((b ^ (3 * q * T) : ℕ) : ℝ) ^ q)⁻¹ *
      ∑ s ∈ Fintype.piFinset (fun _ : Fin q => range (b ^ (3 * q * T))),
        ‖((b : ℂ) ^ (3 * q * T))⁻¹ *
          ∑ y ∈ range (b ^ (3 * q * T)),
            cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) (y : ℤ) (fun j => (s j : ℤ))‖ ≤
      (avgBlockEta b q γ) ^ T := by
  have hpos : (0 : ℝ) < ((b ^ (3 * q * T) : ℕ) : ℝ) ^ q := by positivity
  rw [inv_mul_le_iff₀ hpos]
  calc ∑ s ∈ Fintype.piFinset (fun _ : Fin q => range (b ^ (3 * q * T))),
        ‖((b : ℂ) ^ (3 * q * T))⁻¹ *
          ∑ y ∈ range (b ^ (3 * q * T)),
            cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) (y : ℤ) (fun j => (s j : ℤ))‖
      ≤ ∑ s ∈ Fintype.piFinset (fun _ : Fin q => range (b ^ (3 * q * T))),
          (blockTheta b q γ) ^ (goodBlockCount b q T s) :=
        Finset.sum_le_sum fun s _ => multi_block_cube_decay b q T hb hq γ s
    _ = ((b ^ (3 * q * T) : ℕ) : ℝ) ^ q * (avgBlockEta b q γ) ^ T := by
        -- Rewrite `goodBlockCount` as a product over `t : Fin T`, then apply the block bijection.
        have hterm : ∀ s : Fin q → ℕ,
            (blockTheta b q γ) ^ (goodBlockCount b q T s) =
              ∏ t : Fin T, (if isGoodBlock b q t.val s then blockTheta b q γ else 1) := by
          intro s
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          congr 1
          unfold goodBlockCount
          refine Finset.card_bij (fun (k : ℕ) _ => ⟨k, by
            rename_i hk; exact (mem_range.1 (mem_filter.1 hk).1)⟩) ?_ ?_ ?_
          · intro k hk
            simp only [mem_filter, mem_range, mem_univ, true_and] at hk ⊢
            exact hk.2
          · intro k₁ _ k₂ _ h; exact congr_arg Fin.val h
          · intro t ht
            simp only [mem_filter, mem_univ, true_and] at ht
            exact ⟨t.val, mem_filter.2 ⟨mem_range.2 t.isLt, ht⟩, Fin.eta t _⟩
        simp_rw [hterm]
        set B := 3 * q
        set V := Fintype.piFinset (fun _ : Fin q => range (b ^ B))
        let aStarBlk : Fin q → ℕ := fun j => aStar b q j * b ^ q
        have haStar_mem : aStarBlk ∈ V := by
          rw [Fintype.mem_piFinset]
          intro j
          rw [mem_range]
          have hj_le : aStar b q j ≤ b ^ (q - 1) := by
            have := aStar_subsum_le b q hb hq (fun i => decide (i = j))
            simpa using this
          have h1 : b ^ (q - 1) < b ^ q := Nat.pow_lt_pow_right (by omega) (by omega)
          have h2 : b ^ q * b ^ q ≤ b ^ (3 * q) := by
            rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
          calc aStar b q j * b ^ q ≤ b ^ (q - 1) * b ^ q := Nat.mul_le_mul_right _ hj_le
            _ < b ^ q * b ^ q := Nat.mul_lt_mul_of_pos_right h1 (pow_pos (by omega) q)
            _ ≤ b ^ B := h2
        -- Biject `s ∈ piFinset (range (b^(B*T)))` with `blk ∈ piFinset (fun _ : Fin T => V)`.
        have hbij :
            ∑ s ∈ Fintype.piFinset (fun _ : Fin q => range (b ^ (B * T))),
              ∏ t : Fin T, (if isGoodBlock b q t.val s then blockTheta b q γ else 1) =
            ∑ blk ∈ Fintype.piFinset (fun _ : Fin T => V),
              ∏ t : Fin T, (if blk t = aStarBlk then blockTheta b q γ else 1) := by
          refine Finset.sum_bij (fun s _ => fun t j => blockVal b B t.val (s j)) ?_ ?_ ?_ ?_
          · intro s _
            rw [Fintype.mem_piFinset]; intro t; rw [Fintype.mem_piFinset]; intro j
            exact mem_range.2 (Nat.mod_lt _ (pow_pos (by omega) B))
          · intro s₁ hs₁ s₂ hs₂ heq
            rw [Fintype.mem_piFinset] at hs₁ hs₂
            funext j
            have h1 := fromBlocks_toBlocks b B hb T (s₁ j) (by rw [mul_comm]; exact mem_range.1 (hs₁ j))
            have h2 := fromBlocks_toBlocks b B hb T (s₂ j) (by rw [mul_comm]; exact mem_range.1 (hs₂ j))
            rw [← h1, ← h2]
            congr 1; funext t; exact congr_fun (congr_fun heq t) j
          · intro blk hblk
            rw [Fintype.mem_piFinset] at hblk
            refine ⟨fun j => fromBlocks b B T (fun t => blk t j), ?_, ?_⟩
            · rw [Fintype.mem_piFinset]; intro j; rw [mem_range, mul_comm]
              exact fromBlocks_lt b B hb T (fun t => blk t j) fun t =>
                mem_range.1 ((Fintype.mem_piFinset.1 (hblk t)) j)
            · funext t j
              exact blockVal_fromBlocks b B T hb (fun t' => blk t' j)
                (fun t' => mem_range.1 ((Fintype.mem_piFinset.1 (hblk t')) j)) t
          · intro s _
            refine Finset.prod_congr rfl fun t _ => ?_
            have hiff : isGoodBlock b q t.val s ↔ (fun j => blockVal b B t.val (s j)) = aStarBlk := by
              unfold isGoodBlock; exact funext_iff.symm
            simp only [hiff]
        rw [hbij]
        -- Factor sum of products into product of sums via `Fintype.prod_sum` / `Finset.prod_univ_sum`!
        have hfactor :
            ∑ blk ∈ Fintype.piFinset (fun _ : Fin T => V),
              ∏ t : Fin T, (if blk t = aStarBlk then blockTheta b q γ else 1) =
            ∏ _t : Fin T, ∑ v ∈ V, (if v = aStarBlk then blockTheta b q γ else 1) := by
          exact (Finset.prod_univ_sum (t := fun _ : Fin T => V)
            (f := fun _ v => if v = aStarBlk then blockTheta b q γ else 1)).symm
        rw [hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hinner : ∑ v ∈ V, (if v = aStarBlk then blockTheta b q γ else 1) =
            ((b ^ (3 * q * q) : ℕ) : ℝ) * avgBlockEta b q γ := by
          rw [← Finset.add_sum_erase V _ haStar_mem, if_pos rfl]
          have hrest : ∑ v ∈ V.erase aStarBlk, (if v = aStarBlk then blockTheta b q γ else 1) =
              ((V.card - 1 : ℕ) : ℝ) := by
            have hcongr : ∑ v ∈ V.erase aStarBlk, (if v = aStarBlk then blockTheta b q γ else 1) =
                ∑ _v ∈ V.erase aStarBlk, (1 : ℝ) :=
              Finset.sum_congr rfl fun v hv => if_neg (Finset.ne_of_mem_erase hv)
            rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem haStar_mem]
          have hVcard : V.card = b ^ (3 * q * q) := by
            simp only [V, B, Fintype.card_piFinset, Finset.card_range, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin, ← pow_mul]
          rw [hrest, hVcard]
          have h1le : 1 ≤ b ^ (3 * q * q) := Nat.one_le_pow _ b (by omega)
          rw [Nat.cast_sub h1le, Nat.cast_one]
          unfold blockTheta avgBlockEta
          have hpow_add : ((b ^ (3 * q * q + 2 * q) : ℕ) : ℝ) =
              ((b ^ (3 * q * q) : ℕ) : ℝ) * ((b ^ (2 * q) : ℕ) : ℝ) := by
            exact_mod_cast pow_add b (3 * q * q) (2 * q)
          have hne1 : ((b ^ (3 * q * q) : ℕ) : ℝ) ≠ 0 := by positivity
          have hne2 : ((b ^ (2 * q) : ℕ) : ℝ) ≠ 0 := by positivity
          rw [hpow_add]
          field_simp [hne1, hne2]
          ring
        rw [hinner, mul_pow]
        congr 1
        have hpow_eq : (b ^ (3 * q * q)) ^ T = (b ^ (3 * q * T)) ^ q := by
          rw [← pow_mul, ← pow_mul]; congr 1; ring
        exact_mod_cast hpow_eq

/-! ### Stage 3A: Multiplier Factorization, Shifted-Block Decay, and Full-Period Linear Bound -/

/-- Factor any `m ≥ 1` relative to base `b ≥ 2` as `m = m₀ * m₁` with `gcd(m₁, b) = 1`,
`b^r = m₀ * q₀`, and `2^r ≤ m`. -/
lemma multiplier_decomp (b : ℕ) (hb : 2 ≤ b) :
    ∀ m : ℕ, 1 ≤ m →
      ∃ r m₀ q₀ m₁ : ℕ, 1 ≤ m₀ ∧ 1 ≤ q₀ ∧ 1 ≤ m₁ ∧
        m = m₀ * m₁ ∧ b ^ r = m₀ * q₀ ∧ Nat.Coprime m₁ b ∧ 2 ^ r ≤ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases hcop : Nat.Coprime m b
    · exact ⟨0, 1, 1, m, le_rfl, le_rfl, hm, (one_mul m).symm, by simp, hcop, by simpa using hm⟩
    · set d := Nat.gcd m b
      have hd_dvd_m : d ∣ m := Nat.gcd_dvd_left m b
      have hd_dvd_b : d ∣ b := Nat.gcd_dvd_right m b
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b (by omega)
      have hd_ne_one : d ≠ 1 := hcop
      have hd_ge_two : 2 ≤ d := by omega
      have hmd_pos : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_m) hd_pos
      have hmd_lt : m / d < m := Nat.div_lt_self (by omega) hd_ge_two
      rcases ih (m / d) hmd_lt hmd_pos with ⟨r', m₀', q₀', m₁, hm₀', hq₀', hm₁, hmul, hpow, hcop', h2r⟩
      refine ⟨r' + 1, d * m₀', (b / d) * q₀', m₁, Nat.mul_pos hd_pos hm₀',
        Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_b) hd_pos) hq₀', hm₁, ?_, ?_, hcop', ?_⟩
      · have h1 : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd_m
        calc m = d * (m / d) := h1.symm
          _ = d * (m₀' * m₁) := by rw [hmul]
          _ = d * m₀' * m₁ := by ring
      · have h2 : d * (b / d) = b := Nat.mul_div_cancel' hd_dvd_b
        calc b ^ (r' + 1) = b * b ^ r' := pow_succ' b r'
          _ = (d * (b / d)) * (m₀' * q₀') := by rw [h2, hpow]
          _ = d * m₀' * (b / d * q₀') := by ring
      · have h1 : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd_m
        calc 2 ^ (r' + 1) = 2 * 2 ^ r' := pow_succ' 2 r'
          _ ≤ d * (m / d) := Nat.mul_le_mul hd_ge_two h2r
          _ = m := h1

lemma pow_le_pow_of_two_pow_le (b r m : ℕ) (h : 2 ^ r ≤ m) : b ^ r ≤ m ^ b := by
  have hb2 : b ≤ 2 ^ b := (Nat.lt_two_pow_self (n := b)).le
  calc b ^ r ≤ (2 ^ b) ^ r := Nat.pow_le_pow_left hb2 r
    _ = (2 ^ r) ^ b := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ m ^ b := Nat.pow_le_pow_left h b

/-- Carry-free truncation: if `n % b^L + ∑ j, s j < b^L`, then `cubeProdZ` at `n` equals
`cubeProdZ` at `n % b^L` (the quotient `n / b^L` cancels identically). -/
lemma cubeProdZ_trunc_eq (b q L : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q) (γ : ℝ)
    (n : ℕ) (s : Fin q → ℕ) (hnc : n % b ^ L + ∑ j : Fin q, s j < b ^ L) :
    cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) (n : ℤ) (fun j => (s j : ℤ)) =
      cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) ((n % b ^ L : ℕ) : ℤ) (fun j => (s j : ℤ)) := by
  have hMpos : 0 < b ^ L := pow_pos (by omega) L
  unfold cubeProdZ
  have hterm : ∀ ω : Fin q → Bool,
      conjPow (cubeWeight ω)
        (e (γ * (sb b ((n : ℤ) + ∑ j : Fin q, if ω j then (s j : ℤ) else 0) : ℝ))) =
      e (((-1 : ℝ) ^ cubeWeight ω) * (γ * (sb b ((n / b ^ L : ℕ) : ℤ) : ℝ))) *
        conjPow (cubeWeight ω)
          (e (γ * (sb b (((n % b ^ L : ℕ) : ℤ) + ∑ j : Fin q, if ω j then (s j : ℤ) else 0) : ℝ))) := by
    intro ω
    have hsum_cast : (∑ j : Fin q, if ω j then (s j : ℤ) else 0) =
        ((∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) := by
      push_cast; refine Finset.sum_congr rfl fun j _ => by cases ω j <;> simp
    rw [hsum_cast]
    set Sω : ℕ := ∑ j : Fin q, if ω j then s j else 0
    have hSω_le : Sω ≤ ∑ j : Fin q, s j := Finset.sum_le_sum fun j _ => by cases ω j <;> simp
    have hrem_lt : n % b ^ L + Sω < b ^ L := lt_of_le_of_lt (Nat.add_le_add_left hSω_le _) hnc
    have hn_eq : n + Sω = b ^ L * (n / b ^ L) + (n % b ^ L + Sω) := by
      have := Nat.div_add_mod n (b ^ L); omega
    have hsb : sb b ((n + Sω : ℕ) : ℤ) = sb b ((n / b ^ L : ℕ) : ℤ) + sb b ((n % b ^ L + Sω : ℕ) : ℤ) := by
      have h := sb_split_pow b hb L (n + Sω)
      have hmod : (n + Sω) % b ^ L = n % b ^ L + Sω := by
        rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
      have hdiv : (n + Sω) / b ^ L = n / b ^ L := by
        rw [hn_eq, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hrem_lt, add_zero]
      rw [hmod, hdiv] at h; omega
    have hc1 : (n : ℤ) + (Sω : ℤ) = ((n + Sω : ℕ) : ℤ) := by push_cast; rfl
    have hc2 : ((n % b ^ L : ℕ) : ℤ) + (Sω : ℤ) = ((n % b ^ L + Sω : ℕ) : ℤ) := by push_cast; rfl
    rw [hc1, hc2, hsb, conjPow_e, conjPow_e, ← e_add]
    congr 1; push_cast; ring
  simp_rw [hterm, Finset.prod_mul_distrib]
  have hprod_one : ∏ ω : Fin q → Bool,
      e (((-1 : ℝ) ^ cubeWeight ω) * (γ * (sb b ((n / b ^ L : ℕ) : ℤ) : ℝ))) = 1 := by
    have hprod_exp : ∀ (S : Finset (Fin q → Bool)) (g : (Fin q → Bool) → ℝ),
        ∏ ω ∈ S, e (g ω) = e (∑ ω ∈ S, g ω) := by
      intro S g
      induction S using Finset.induction_on with
      | empty => simp [e_zero]
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, e_add]
    rw [hprod_exp, ← Finset.sum_mul, sum_neg_one_pow_cubeWeight q hq, zero_mul, e_zero]
  rw [hprod_one, one_mul]

/-- Shifted-position version of `sb_block_isolation` for blocks starting at digit position `r`. -/
lemma sb_block_isolation_shift (b q r t : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q)
    (s : Fin q → ℕ) (hgood : isGoodBlock b q t (fun j => s j / b ^ r))
    (y₀ : ℕ) (hy₀ : blockVal b (3 * q) t (y₀ / b ^ r) = 0)
    (d : ℕ) (hd : d < b ^ q) (ω : Fin q → Bool) :
    sb b ((y₀ + d * b ^ (r + t * (3 * q) + q) + ∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) +
      sb b ((∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) =
    sb b ((y₀ + ∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) +
      sb b ((d + ∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) := by
  set B := 3 * q with hB
  set P := b ^ (r + t * B) with hP
  set M := b ^ B with hM
  have hPpos : 0 < P := pow_pos (by omega) _
  have hMpos : 0 < M := pow_pos (by omega) _
  have hbqpos : 0 < b ^ q := pow_pos (by omega) _
  set Aω : ℕ := ∑ j : Fin q, if ω j then aStar b q j else 0 with hAω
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
      dsimp only [c_in]
      have : S_lo / P < q + 1 := (Nat.div_lt_iff_lt_mul hPpos).2 hSlo_lt
      omega
    exact lt_of_le_of_lt hdiv_le (nat_lt_pow_self b q hb)
  have hblk_shift : ∀ n : ℕ, (n / P) % M = blockVal b B t (n / b ^ r) := by
    intro n; unfold blockVal
    rw [hP, hM, pow_add, ← Nat.div_div_eq_div_mul]
  have hdecomp : ∀ n : ℕ, n = (n / (P * M)) * (P * M) + blockVal b B t (n / b ^ r) * P + n % P := by
    intro n
    have h1 := Nat.div_add_mod n P
    have h2 := Nat.div_add_mod (n / P) M
    have h3 : (n / P) / M = n / (P * M) := Nat.div_div_eq_div_mul n P M
    rw [← hblk_shift n]
    calc n = P * (n / P) + n % P := h1.symm
      _ = P * (M * (n / P / M) + n / P % M) + n % P := by rw [h2]
      _ = (n / (P * M)) * (P * M) + n / P % M * P + n % P := by rw [h3]; ring
  have hval : ∀ x : ℕ, x < b ^ q →
      sb b ((y₀ + x * b ^ (r + t * B + q) + ∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) =
        sb b (S_hi : ℤ) + sb b ((x + Aω : ℕ) : ℤ) + sb b (c_in : ℤ) + sb b ((S_lo % P : ℕ) : ℤ) := by
    intro x hx
    have hsum_eq : y₀ + x * b ^ (r + t * B + q) + (∑ j : Fin q, if ω j then s j else 0) =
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
            have hj := hdecomp (s j)
            rw [hgood j] at hj
            linarith
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
        rfl
      have hpow : b ^ (r + t * B + q) = b ^ q * P := by rw [pow_add, mul_comm]
      have hSlo_dm : c_in * P + S_lo % P = S_lo := by
        dsimp only [c_in]; rw [mul_comm]; exact Nat.div_add_mod S_lo P
      dsimp only [S_hi, S_lo] at hSlo_dm ⊢
      rw [hpow, hs_eq]
      nlinarith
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
    rw [hsum_eq]
    have hsplit1 := sb_split_pow b hb (r + t * B) ((S_hi * M + ((x + Aω) * b ^ q + c_in)) * P + S_lo % P)
    rw [← hP, mul_comm _ P, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt S_lo hPpos),
      Nat.mul_add_div hPpos, Nat.div_eq_of_lt (Nat.mod_lt S_lo hPpos), add_zero] at hsplit1
    have hsplit2 := sb_split_pow b hb B (S_hi * M + ((x + Aω) * b ^ q + c_in))
    rw [← hM, mul_comm S_hi M, Nat.mul_add_mod, Nat.mod_eq_of_lt hmid_lt,
      Nat.mul_add_div hMpos, Nat.div_eq_of_lt hmid_lt, add_zero] at hsplit2
    have hsplit3 := sb_split_pow b hb q ((x + Aω) * b ^ q + c_in)
    rw [mul_comm (x + Aω), Nat.mul_add_mod, Nat.mod_eq_of_lt hcin_lt,
      Nat.mul_add_div hbqpos, Nat.div_eq_of_lt hcin_lt, add_zero] at hsplit3
    rw [mul_comm _ P, hsplit1, mul_comm S_hi M, hsplit2, mul_comm (x + Aω), hsplit3]; ring
  have h1 := hval d hd
  have h2 := hval 0 hbqpos
  simp only [zero_mul, add_zero, zero_add] at h2
  omega

lemma cubeProdZ_block_step_shift (b q r t : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q) (γ : ℝ)
    (s : Fin q → ℕ) (hgood : isGoodBlock b q t (fun j => s j / b ^ r))
    (y₀ : ℕ) (hy₀ : blockVal b (3 * q) t (y₀ / b ^ r) = 0)
    (d : ℕ) (hd : d < b ^ q) :
    cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) ((y₀ + d * b ^ (r + t * (3 * q) + q) : ℕ) : ℤ)
        (fun j => (s j : ℤ)) =
      cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) (y₀ : ℤ) (fun j => (s j : ℤ)) *
        starRingEnd ℂ (cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) 0 (fun j => (aStar b q j : ℤ))) *
        cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) (d : ℤ) (fun j => (aStar b q j : ℤ)) := by
  unfold cubeProdZ
  rw [map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ω _ => ?_
  have hiso := sb_block_isolation_shift b q r t hb hq s hgood y₀ hy₀ d hd ω
  have hcast_s : (∑ j : Fin q, if ω j then (s j : ℤ) else 0) =
      ((∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) := by
    push_cast; refine Finset.sum_congr rfl fun j _ => by cases ω j <;> simp
  have hcast_a : (∑ j : Fin q, if ω j then (aStar b q j : ℤ) else 0) =
      ((∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) := by
    push_cast; refine Finset.sum_congr rfl fun j _ => by cases ω j <;> simp
  rw [hcast_s, hcast_a, zero_add]
  have hadd1 : ((y₀ + d * b ^ (r + t * (3 * q) + q) : ℕ) : ℤ) +
      ((∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) =
      ((y₀ + d * b ^ (r + t * (3 * q) + q) + ∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) := by
    push_cast; rfl
  have hadd2 : (y₀ : ℤ) + ((∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) =
      ((y₀ + ∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) := by push_cast; rfl
  have hadd3 : (d : ℤ) + ((∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) =
      ((d + ∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) := by push_cast; rfl
  rw [hadd1, hadd2, hadd3]
  simp only [conjPow_e]
  have hconj : starRingEnd ℂ (e (((-1 : ℝ) ^ cubeWeight ω) *
      (γ * (sb b ((∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) : ℝ)))) =
      e (-(((-1 : ℝ) ^ cubeWeight ω) *
      (γ * (sb b ((∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) : ℝ)))) := by
    have := e_sub 0 (((-1 : ℝ) ^ cubeWeight ω) *
      (γ * (sb b ((∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) : ℝ)))
    rw [zero_sub, e_zero, one_mul] at this; exact this.symm
  rw [hconj, ← e_add, ← e_add]
  congr 1
  have hisoR : (sb b ((y₀ + d * b ^ (r + t * (3 * q) + q) + ∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) : ℝ) +
      (sb b ((∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) : ℝ) =
    (sb b ((y₀ + ∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) : ℝ) +
      (sb b ((d + ∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) : ℝ) := by
    exact_mod_cast hiso
  have hdiff : (sb b ((y₀ + d * b ^ (r + t * (3 * q) + q) + ∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) : ℝ) =
      (sb b ((y₀ + ∑ j : Fin q, if ω j then s j else 0 : ℕ) : ℤ) : ℝ) -
      (sb b ((∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) : ℝ) +
      (sb b ((d + ∑ j : Fin q, if ω j then aStar b q j else 0 : ℕ) : ℤ) : ℝ) := by linarith
  rw [hdiff]; ring

lemma multi_block_cube_decay_shift_aux (b q r T : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q) (γ : ℝ)
    (s : Fin q → ℕ) (S : Finset (Fin T)) :
    ∀ (y₀ : ℕ), (∀ t ∈ S, blockVal b (3 * q) t.val (y₀ / b ^ r) = 0) →
      ‖∑ blk ∈ Fintype.piFinset (fun t : Fin T => if t ∈ S then range (b ^ (3 * q)) else {0}),
          cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
            ((y₀ + b ^ r * ∑ t ∈ S, blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
            (fun j => (s j : ℤ))‖ ≤
        ∏ t ∈ S, (((b ^ (3 * q) : ℕ) : ℝ) *
          (if isGoodBlock b q t.val (fun j => s j / b ^ r) then blockTheta b q γ else 1)) := by
  have hbrpos : 0 < b ^ r := pow_pos (by omega) r
  induction S using Finset.induction_on with
  | empty =>
    intro y₀ _
    have hsing : Fintype.piFinset (fun _ : Fin T => ({0} : Finset ℕ)) = {fun _ => 0} := by
      ext g; simp [funext_iff]
    simp only [notMem_empty, ↓reduceIte, hsing, sum_singleton, sum_empty, mul_zero, add_zero, prod_empty]
    rw [norm_cubeProdZ_e]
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
        y₀ + b ^ r * ∑ t ∈ insert t₀ S', Function.update blk t₀ v t * b ^ (t.val * (3 * q)) =
          (y₀ + b ^ r * (v * b ^ (t₀.val * (3 * q)))) + b ^ r * ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) := by
      intro v _ blk _
      rw [Finset.sum_insert ht₀, Function.update_self]
      have hcongr : ∑ t ∈ S', Function.update blk t₀ v t * b ^ (t.val * (3 * q)) =
          ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have hne : t ≠ t₀ := fun h => ht₀ (h ▸ ht)
        rw [Function.update_of_ne hne]
      rw [hcongr]; ring
    have hrewrite :
        ∑ v ∈ range (b ^ (3 * q)), ∑ blk ∈ Fintype.piFinset fS,
          cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
            ((y₀ + b ^ r * ∑ t ∈ insert t₀ S', Function.update blk t₀ v t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
            (fun j => (s j : ℤ)) =
        ∑ v ∈ range (b ^ (3 * q)), ∑ blk ∈ Fintype.piFinset fS,
          cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
            (((y₀ + b ^ r * (v * b ^ (t₀.val * (3 * q)))) +
              b ^ r * ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
            (fun j => (s j : ℤ)) :=
      Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun blk hblk => by rw [hsum_rew v hv blk hblk]
    rw [hrewrite, Finset.prod_insert ht₀]
    set P_S : ℝ := ∏ t ∈ S', (((b ^ (3 * q) : ℕ) : ℝ) *
      (if isGoodBlock b q t.val (fun j => s j / b ^ r) then blockTheta b q γ else 1))
    have hinner_bound : ∀ v ∈ range (b ^ (3 * q)),
        ‖∑ blk ∈ Fintype.piFinset fS,
          cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
            (((y₀ + b ^ r * (v * b ^ (t₀.val * (3 * q)))) +
              b ^ r * ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
            (fun j => (s j : ℤ))‖ ≤ P_S := by
      intro v hv
      apply ih (y₀ + b ^ r * (v * b ^ (t₀.val * (3 * q))))
      intro t ht
      rw [Nat.add_mul_div_left _ _ hbrpos]
      have hne : t.val ≠ t₀.val := fun h => ht₀ (Fin.ext h ▸ ht)
      rw [blockVal_add_mul_pow_ne b (3 * q) t.val t₀.val (y₀ / b ^ r) v hb
        (hy₀ t₀ (mem_insert_self t₀ S')) (mem_range.1 hv) hne]
      exact hy₀ t (mem_insert_of_mem ht)
    by_cases hgood : isGoodBlock b q t₀.val (fun j => s j / b ^ r)
    · rw [if_pos hgood]
      set A : Finset ℕ := (range (b ^ q)).image (fun d => d * b ^ q)
      have hinj : ∀ d₁ ∈ range (b ^ q), ∀ d₂ ∈ range (b ^ q), d₁ * b ^ q = d₂ * b ^ q → d₁ = d₂ :=
        fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right (pow_pos (by omega) q) h
      have hA_sub : A ⊆ range (b ^ (3 * q)) := by
        intro v hv
        simp only [A, mem_image, mem_range] at hv ⊢
        rcases hv with ⟨d, hd, rfl⟩
        have h1 : b ^ q * b ^ q ≤ b ^ (3 * q) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
        calc d * b ^ q < b ^ q * b ^ q := Nat.mul_lt_mul_of_pos_right hd (pow_pos (by omega) q)
          _ ≤ b ^ (3 * q) := h1
      rw [← Finset.sum_sdiff hA_sub]
      have hact_eq :
          ∑ v ∈ A, ∑ blk ∈ Fintype.piFinset fS,
            cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
              (((y₀ + b ^ r * (v * b ^ (t₀.val * (3 * q)))) +
                b ^ r * ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
              (fun j => (s j : ℤ)) =
          (starRingEnd ℂ (cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) 0 (fun j => (aStar b q j : ℤ))) *
            (((b : ℂ) ^ q) * aStarAvg b q γ)) *
          (∑ blk ∈ Fintype.piFinset fS,
            cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
              ((y₀ + b ^ r * ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
              (fun j => (s j : ℤ))) := by
        rw [Finset.sum_image hinj]
        have hterm : ∀ d ∈ range (b ^ q), ∀ blk ∈ Fintype.piFinset fS,
            cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
              (((y₀ + b ^ r * (d * b ^ q * b ^ (t₀.val * (3 * q)))) +
                b ^ r * ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
              (fun j => (s j : ℤ)) =
            (starRingEnd ℂ (cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) 0 (fun j => (aStar b q j : ℤ))) *
              cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) (d : ℤ) (fun j => (aStar b q j : ℤ))) *
            cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
              ((y₀ + b ^ r * ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
              (fun j => (s j : ℤ)) := by
          intro d hd blk hblk
          rw [Fintype.mem_piFinset] at hblk
          have hblk_lt : ∀ t ∈ S', blk t < b ^ (3 * q) := fun t ht => by
            simpa [fS, ht] using hblk t
          have hzero : blockVal b (3 * q) t₀.val
              ((y₀ + b ^ r * ∑ t ∈ S', blk t * b ^ (t.val * (3 * q))) / b ^ r) = 0 := by
            rw [Nat.add_mul_div_left _ _ hbrpos]
            exact blockVal_fromBlocks_zero_of_not_mem b (3 * q) T hb S' blk hblk_lt (y₀ / b ^ r)
              (fun t ht => hy₀ t (mem_insert_of_mem ht)) t₀ ht₀ (hy₀ t₀ (mem_insert_self t₀ S'))
          have harg : (y₀ + b ^ r * (d * b ^ q * b ^ (t₀.val * (3 * q)))) +
              b ^ r * ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) =
              (y₀ + b ^ r * ∑ t ∈ S', blk t * b ^ (t.val * (3 * q))) + d * b ^ (r + t₀.val * (3 * q) + q) := by
            rw [pow_add, pow_add]; ring
          rw [harg, cubeProdZ_block_step_shift b q r t₀.val hb hq γ s hgood _ hzero d (mem_range.1 hd)]
          ring
        have h1 :
            ∑ d ∈ range (b ^ q), ∑ blk ∈ Fintype.piFinset fS,
              cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
                (((y₀ + b ^ r * (d * b ^ q * b ^ (t₀.val * (3 * q)))) +
                  b ^ r * ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
                (fun j => (s j : ℤ)) =
            ∑ d ∈ range (b ^ q), ∑ blk ∈ Fintype.piFinset fS,
              (starRingEnd ℂ (cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) 0 (fun j => (aStar b q j : ℤ))) *
                cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) (d : ℤ) (fun j => (aStar b q j : ℤ))) *
              cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
                ((y₀ + b ^ r * ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
                (fun j => (s j : ℤ)) :=
          Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun blk hblk => hterm d hd blk hblk
        rw [h1]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        congr 1; rw [← Finset.mul_sum]; congr 1
        unfold aStarAvg
        have hbq_ne : ((b : ℂ) ^ q) ≠ 0 := pow_ne_zero q (Nat.cast_ne_zero.2 (by omega))
        rw [mul_inv_cancel_left₀ hbq_ne]
      have hact_norm :
          ‖∑ v ∈ A, ∑ blk ∈ Fintype.piFinset fS,
            cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
              (((y₀ + b ^ r * (v * b ^ (t₀.val * (3 * q)))) +
                b ^ r * ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
              (fun j => (s j : ℤ))‖ ≤
          ((b ^ q : ℕ) : ℝ) * ‖aStarAvg b q γ‖ * P_S := by
        rw [hact_eq, norm_mul, norm_mul, Complex.norm_conj, norm_cubeProdZ_e, one_mul,
          norm_mul, norm_pow, Complex.norm_natCast, ← Nat.cast_pow]
        exact mul_le_mul_of_nonneg_left (ih y₀ (fun t ht => hy₀ t (mem_insert_of_mem ht))) (by positivity)
      have hrest_norm :
          ‖∑ v ∈ range (b ^ (3 * q)) \ A, ∑ blk ∈ Fintype.piFinset fS,
            cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
              (((y₀ + b ^ r * (v * b ^ (t₀.val * (3 * q)))) +
                b ^ r * ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
              (fun j => (s j : ℤ))‖ ≤
          (((b ^ (3 * q) : ℕ) : ℝ) - ((b ^ q : ℕ) : ℝ)) * P_S := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun v hv => hinner_bound v (Finset.mem_sdiff.1 hv).1).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hA_sub, Finset.card_range,
          Finset.card_image_of_injOn (fun d₁ h₁ d₂ h₂ h => hinj d₁ h₁ d₂ h₂ h), Finset.card_range]
        rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by omega))]
      have htheta_eq : (((b ^ (3 * q) : ℕ) : ℝ) - ((b ^ q : ℕ) : ℝ)) +
          ((b ^ q : ℕ) : ℝ) * ‖aStarAvg b q γ‖ =
          ((b ^ (3 * q) : ℕ) : ℝ) * blockTheta b q γ := by
        unfold blockTheta
        have h3q : ((b ^ (3 * q) : ℕ) : ℝ) = ((b ^ (2 * q) : ℕ) : ℝ) * ((b ^ q : ℕ) : ℝ) := by
          exact_mod_cast (show b ^ (3 * q) = b ^ (2 * q) * b ^ q by rw [← pow_add]; congr 1; omega)
        have h2q_ne : ((b ^ (2 * q) : ℕ) : ℝ) ≠ 0 := by positivity
        rw [mul_sub, mul_one, h3q]; field_simp [h2q_ne]; ring
      calc ‖(∑ v ∈ range (b ^ (3 * q)) \ A, _) + (∑ v ∈ A, _)‖
          ≤ ‖∑ v ∈ range (b ^ (3 * q)) \ A, _‖ + ‖∑ v ∈ A, _‖ := norm_add_le _ _
        _ ≤ (((b ^ (3 * q) : ℕ) : ℝ) - ((b ^ q : ℕ) : ℝ)) * P_S +
            ((b ^ q : ℕ) : ℝ) * ‖aStarAvg b q γ‖ * P_S := add_le_add hrest_norm hact_norm
        _ = ((((b ^ (3 * q) : ℕ) : ℝ) - ((b ^ q : ℕ) : ℝ)) +
            ((b ^ q : ℕ) : ℝ) * ‖aStarAvg b q γ‖) * P_S := by ring
        _ = ((b ^ (3 * q) : ℕ) : ℝ) * blockTheta b q γ * P_S := by rw [htheta_eq]
    · rw [if_neg hgood, mul_one]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ v ∈ range (b ^ (3 * q)),
            ‖∑ blk ∈ Fintype.piFinset fS,
              cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
                (((y₀ + b ^ r * (v * b ^ (t₀.val * (3 * q)))) +
                  b ^ r * ∑ t ∈ S', blk t * b ^ (t.val * (3 * q)) : ℕ) : ℤ)
                (fun j => (s j : ℤ))‖
          ≤ ∑ _v ∈ range (b ^ (3 * q)), P_S := Finset.sum_le_sum fun v hv => hinner_bound v hv
        _ = ((b ^ (3 * q) : ℕ) : ℝ) * P_S := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]

/-- Shifted multi-block decay: averaging `cubeProdZ` over `w ∈ [0, b^(3*q*(T₁+T₂)))` at
base `b^r * w + R_u` (`R_u < b^r`) gives `≤ (blockTheta b q γ)^(goodBlockCount b q T₁ (s' / b^r))`. -/
theorem multi_block_cube_decay_shift (b q r T₁ T₂ : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q) (γ : ℝ)
    (R_u : ℕ) (hRu : R_u < b ^ r) (s' : Fin q → ℕ) :
    ‖((b : ℂ) ^ (3 * q * (T₁ + T₂)))⁻¹ *
      ∑ w ∈ range (b ^ (3 * q * (T₁ + T₂))),
        cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) ((b ^ r * w + R_u : ℕ) : ℤ)
          (fun j => (s' j : ℤ))‖ ≤
      (blockTheta b q γ) ^ (goodBlockCount b q T₁ (fun j => s' j / b ^ r)) := by
  set L₁ := 3 * q * T₁
  set L₂ := 3 * q * T₂
  have hL : 3 * q * (T₁ + T₂) = L₁ + L₂ := by dsimp only [L₁, L₂]; ring
  rw [hL]
  have hpos : (0 : ℝ) < ((b ^ (L₁ + L₂) : ℕ) : ℝ) := by positivity
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, ← Nat.cast_pow, inv_mul_le_iff₀ hpos]
  have hsplit_w :
      ∑ w ∈ range (b ^ (L₁ + L₂)),
        cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ))) ((b ^ r * w + R_u : ℕ) : ℤ) (fun j => (s' j : ℤ)) =
      ∑ w_hi ∈ range (b ^ L₂), ∑ w_lo ∈ range (b ^ L₁),
        cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
          ((b ^ r * (w_hi * b ^ L₁ + w_lo) + R_u : ℕ) : ℤ) (fun j => (s' j : ℤ)) := by
    rw [← Finset.sum_product']
    refine (Finset.sum_bij (fun p _ => p.1 * b ^ L₁ + p.2) ?_ ?_ ?_ ?_).symm
    · intro ⟨wh, wl⟩ hp
      rw [Finset.mem_product, mem_range, mem_range] at hp
      rw [mem_range, pow_add, mul_comm (b ^ L₁)]
      calc wh * b ^ L₁ + wl < wh * b ^ L₁ + b ^ L₁ := Nat.add_lt_add_left hp.2 _
        _ = (wh + 1) * b ^ L₁ := by ring
        _ ≤ b ^ L₂ * b ^ L₁ := Nat.mul_le_mul_right _ hp.1
    · intro ⟨wh1, wl1⟩ hp1 ⟨wh2, wl2⟩ hp2 heq
      rw [Finset.mem_product, mem_range, mem_range] at hp1 hp2
      have hL1pos : 0 < b ^ L₁ := pow_pos (by omega) L₁
      have hq_eq : wh1 = wh2 := by
        have := congr_arg (· / b ^ L₁) heq
        simpa [mul_comm _ (b ^ L₁), Nat.mul_add_div hL1pos, Nat.div_eq_of_lt hp1.2, Nat.div_eq_of_lt hp2.2] using this
      have hr_eq : wl1 = wl2 := by
        have := congr_arg (· % b ^ L₁) heq
        simpa [mul_comm _ (b ^ L₁), Nat.mul_add_mod, Nat.mod_eq_of_lt hp1.2, Nat.mod_eq_of_lt hp2.2] using this
      exact Prod.ext hq_eq hr_eq
    · intro w hw
      rw [mem_range] at hw
      have hL1pos : 0 < b ^ L₁ := pow_pos (by omega) L₁
      refine ⟨(w / b ^ L₁, w % b ^ L₁), ?_, by rw [mul_comm, Nat.div_add_mod]⟩
      rw [Finset.mem_product, mem_range, mem_range]
      refine ⟨(Nat.div_lt_iff_lt_mul hL1pos).2 (by rw [← pow_add, add_comm]; exact hw), Nat.mod_lt w hL1pos⟩
    · intro _ _; rfl
  rw [hsplit_w]
  refine (norm_sum_le _ _).trans ?_
  have hhi_bound : ∀ w_hi ∈ range (b ^ L₂),
      ‖∑ w_lo ∈ range (b ^ L₁),
        cubeProdZ (fun u : ℤ => e (γ * (sb b u : ℝ)))
          ((b ^ r * (w_hi * b ^ L₁ + w_lo) + R_u : ℕ) : ℤ) (fun j => (s' j : ℤ))‖ ≤
        ((b ^ L₁ : ℕ) : ℝ) * (blockTheta b q γ) ^ (goodBlockCount b q T₁ (fun j => s' j / b ^ r)) := by
    intro w_hi _
    have hL1mul : L₁ = T₁ * (3 * q) := by dsimp only [L₁]; ring
    rw [hL1mul, sum_range_pow_mul_eq_sum_piFinset b (3 * q) T₁ hb]
    set y₀ := b ^ r * (w_hi * b ^ L₁) + R_u
    have hy0_zero : ∀ t : Fin T₁, blockVal b (3 * q) t.val (y₀ / b ^ r) = 0 := by
      intro t
      have hbrpos : 0 < b ^ r := pow_pos (by omega) r
      have hy0_div : y₀ / b ^ r = w_hi * b ^ L₁ := by
        dsimp only [y₀]; rw [Nat.mul_add_div hbrpos, Nat.div_eq_of_lt hRu, add_zero]
      rw [hy0_div]; unfold blockVal
      have hle : (t.val + 1) * (3 * q) ≤ L₁ := by
        rw [hL1mul]; exact Nat.mul_le_mul_right (3 * q) t.isLt
      have hpow : b ^ L₁ = b ^ (t.val * (3 * q)) * (b ^ (3 * q) * b ^ (L₁ - (t.val + 1) * (3 * q))) := by
        rw [← pow_add, ← pow_add]; congr 1
        have : t.val * (3 * q) + (3 * q + (L₁ - (t.val + 1) * (3 * q))) =
            (t.val + 1) * (3 * q) + (L₁ - (t.val + 1) * (3 * q)) := by rw [Nat.add_mul, one_mul]; omega
        omega
      have hPpos : 0 < b ^ (t.val * (3 * q)) := pow_pos (by omega) _
      rw [hpow, show w_hi * (b ^ (t.val * (3 * q)) * (b ^ (3 * q) * b ^ (L₁ - (t.val + 1) * (3 * q)))) =
        b ^ (t.val * (3 * q)) * (b ^ (3 * q) * (w_hi * b ^ (L₁ - (t.val + 1) * (3 * q)))) by ring,
        Nat.mul_div_cancel_left _ hPpos, Nat.mul_mod_right]
    have haux := multi_block_cube_decay_shift_aux b q r T₁ hb hq γ s' Finset.univ y₀ (fun t _ => hy0_zero t)
    simp only [mem_univ, ↓reduceIte] at haux
    have harg : ∀ blk : Fin T₁ → ℕ,
        b ^ r * (w_hi * b ^ (T₁ * (3 * q)) + fromBlocks b (3 * q) T₁ blk) + R_u =
        y₀ + b ^ r * ∑ t : Fin T₁, blk t * b ^ (t.val * (3 * q)) := by
      intro blk; dsimp only [y₀, fromBlocks]; rw [hL1mul]; ring
    simp_rw [harg]
    refine haux.trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    · exact_mod_cast (show (b ^ (3 * q)) ^ T₁ = b ^ (T₁ * (3 * q)) by rw [← pow_mul, mul_comm])
    · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 1; unfold goodBlockCount
      refine Finset.card_bij (fun (t : Fin T₁) _ => t.val) ?_ ?_ ?_
      · intro t ht; simp only [mem_filter, mem_univ, true_and, mem_range] at ht ⊢; exact ⟨t.isLt, ht⟩
      · intro t₁ _ t₂ _ h; exact Fin.ext h
      · intro k hk; simp only [mem_filter, mem_range] at hk; exact ⟨⟨k, hk.1⟩, by simp [hk.2], rfl⟩
  refine (Finset.sum_le_sum hhi_bound).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, ← mul_assoc]
  congr 1
  exact_mod_cast (show b ^ L₂ * b ^ L₁ = b ^ (L₁ + L₂) by rw [← pow_add, add_comm])

/-- Bijection `z ↦ (m₁ * z + Q) % M` on `range M` when `Nat.Coprime m₁ M`. -/
lemma sum_range_affine_coprime {E : Type*} [AddCommMonoid E]
    (m₁ Q M : ℕ) (hM : 0 < M) (hcop : Nat.Coprime m₁ M) (f : ℕ → E) :
    ∑ z ∈ range M, f ((m₁ * z + Q) % M) = ∑ w ∈ range M, f w := by
  refine Finset.sum_bij (fun z _ => (m₁ * z + Q) % M) ?_ ?_ ?_ ?_
  · intro z _; exact mem_range.2 (Nat.mod_lt _ hM)
  · intro z₁ hz₁ z₂ hz₂ heq
    have h1 : m₁ * z₁ + Q ≡ m₁ * z₂ + Q [MOD M] := heq
    have h2 : m₁ * z₁ ≡ m₁ * z₂ [MOD M] := Nat.ModEq.add_right_cancel' Q h1
    have h3 : z₁ ≡ z₂ [MOD M] := Nat.ModEq.cancel_left_of_coprime hcop.symm h2
    rw [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.1 hz₁), Nat.mod_eq_of_lt (mem_range.1 hz₂)] at h3
    exact h3
  · intro w hw
    have hwlt : w < M := mem_range.1 hw
    have hex : ∃ u : ℕ, m₁ * u ≡ 1 [MOD M] := by
      let e := (ZMod.unitOfCoprime m₁ hcop).inv
      refine ⟨(e : ZMod M).val, ?_⟩
      rw [← ZMod.natCast_eq_natCast_iff]
      haveI : NeZero M := ⟨hM.ne'⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      have hmul : (m₁ : ZMod M) * (e : ZMod M) = 1 := by
        change ((ZMod.unitOfCoprime m₁ hcop : (ZMod M)ˣ) : ZMod M) * (e : ZMod M) = 1
        exact Units.mul_inv _
      exact hmul
    rcases hex with ⟨u, hu⟩
    let z := (u * (w + (M - Q % M))) % M
    refine ⟨z, mem_range.2 (Nat.mod_lt _ hM), ?_⟩
    have hmod1 : m₁ * z ≡ m₁ * (u * (w + (M - Q % M))) [MOD M] :=
      Nat.ModEq.mul_left m₁ (Nat.mod_modEq _ M)
    have hmod2 : m₁ * (u * (w + (M - Q % M))) ≡ 1 * (w + (M - Q % M)) [MOD M] := by
      rw [← mul_assoc]; exact Nat.ModEq.mul_right _ hu
    have hmod3 : m₁ * z + Q ≡ (w + (M - Q % M)) + Q % M [MOD M] := by
      have h12 := (hmod1.trans hmod2).trans (by rw [one_mul])
      exact h12.add (Nat.mod_modEq Q M).symm
    have hQlt : Q % M < M := Nat.mod_lt Q hM
    have hmod4 : (w + (M - Q % M)) + Q % M = w + M := by omega
    rw [hmod4] at hmod3
    have hmod5 : m₁ * z + Q ≡ w [MOD M] := hmod3.trans (by simp [Nat.ModEq])
    rw [Nat.ModEq, Nat.mod_eq_of_lt hwlt] at hmod5
    exact hmod5
  · intro _ _; rfl

/-- Full-period linear cube sum bound: for `m = m₀ * m₁`, `b^r = m₀ * q₀`, `gcd(m₁, b) = 1`,
`L₁ = 3*q*T₁`, `L = 3*q*(T₁+T₂)`, `J = q₀ * b^L₁`, `P_Y = q₀ * b^L`, and any `s : Fin q → ℕ`
with `∀ j, s j < J`, the average over `y ∈ [0, P_Y)` is bounded by
`(blockTheta b q γ)^(goodBlockCount b q T₁ (m * s / b^r)) + 2 * (q * m₁ * b^L₁ + 1) / b^L`. -/
theorem linear_period_cube_bound (b q r m₀ q₀ m₁ T₁ T₂ N₀ : ℕ)
    (hb : 2 ≤ b) (hq : 1 ≤ q) (hq0 : 1 ≤ q₀) (hpow : b ^ r = m₀ * q₀)
    (hcop : Nat.Coprime m₁ b) (γ : ℝ)
    (s : Fin q → ℕ) (hs : ∀ j : Fin q, s j < q₀ * b ^ (3 * q * T₁)) :
    ‖((q₀ * b ^ (3 * q * (T₁ + T₂)) : ℕ) : ℂ)⁻¹ *
      ∑ y ∈ range (q₀ * b ^ (3 * q * (T₁ + T₂))),
        cubeProdZ (fun u : ℤ => e (γ * (sb b (((m₀ * m₁ : ℕ) : ℤ) * u + (N₀ : ℤ)) : ℝ)))
          (y : ℤ) (fun j => (s j : ℤ))‖ ≤
      (blockTheta b q γ) ^ (goodBlockCount b q T₁ (fun j => (m₀ * m₁ * s j) / b ^ r)) +
        2 * ((q * m₁ * b ^ (3 * q * T₁) + 1 : ℕ) : ℝ) / ((b ^ (3 * q * (T₁ + T₂)) : ℕ) : ℝ) := by
  set m := m₀ * m₁
  set L₁ := 3 * q * T₁
  set L := 3 * q * (T₁ + T₂)
  set P_Y := q₀ * b ^ L
  have hPY_pos : (0 : ℝ) < (P_Y : ℝ) := by positivity
  have hbL_pos : 0 < b ^ L := pow_pos (by omega) L
  have hbr_pos : 0 < b ^ r := pow_pos (by omega) r
  have hcopL : Nat.Coprime m₁ (b ^ L) := hcop.pow_right L
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hPY_pos]
  have hsplit_y :
      ∑ y ∈ range P_Y,
        cubeProdZ (fun u : ℤ => e (γ * (sb b ((m : ℤ) * u + (N₀ : ℤ)) : ℝ))) (y : ℤ) (fun j => (s j : ℤ)) =
      ∑ u ∈ range q₀, ∑ z ∈ range (b ^ L),
        cubeProdZ (fun x : ℤ => e (γ * (sb b ((m : ℤ) * x + (N₀ : ℤ)) : ℝ)))
          ((q₀ * z + u : ℕ) : ℤ) (fun j => (s j : ℤ)) := by
    rw [← Finset.sum_product']
    refine (Finset.sum_bij (fun p _ => q₀ * p.2 + p.1) ?_ ?_ ?_ ?_).symm
    · intro ⟨u, z⟩ hp
      rw [Finset.mem_product, mem_range, mem_range] at hp
      rw [mem_range]
      calc q₀ * z + u < q₀ * z + q₀ := Nat.add_lt_add_left hp.1 _
        _ = q₀ * (z + 1) := by ring
        _ ≤ q₀ * b ^ L := Nat.mul_le_mul_left q₀ hp.2
    · intro ⟨u1, z1⟩ hp1 ⟨u2, z2⟩ hp2 heq
      rw [Finset.mem_product, mem_range, mem_range] at hp1 hp2
      have hq0pos : 0 < q₀ := by omega
      have hz_eq : z1 = z2 := by
        have := congr_arg (· / q₀) heq
        simpa [Nat.mul_add_div hq0pos, Nat.div_eq_of_lt hp1.1, Nat.div_eq_of_lt hp2.1] using this
      have hu_eq : u1 = u2 := by
        have := congr_arg (· % q₀) heq
        simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hp1.1, Nat.mod_eq_of_lt hp2.1] using this
      exact Prod.ext hu_eq hz_eq
    · intro y hy
      rw [mem_range] at hy
      have hq0pos : 0 < q₀ := by omega
      refine ⟨(y % q₀, y / q₀), ?_, by rw [Nat.div_add_mod]⟩
      rw [Finset.mem_product, mem_range, mem_range]
      exact ⟨Nat.mod_lt y hq0pos, (Nat.div_lt_iff_lt_mul hq0pos).2 (by rw [mul_comm]; exact hy)⟩
    · intro _ _; rfl
  rw [hsplit_y]
  refine (norm_sum_le _ _).trans ?_
  have hu_bound : ∀ u ∈ range q₀,
      ‖∑ z ∈ range (b ^ L),
        cubeProdZ (fun x : ℤ => e (γ * (sb b ((m : ℤ) * x + (N₀ : ℤ)) : ℝ)))
          ((q₀ * z + u : ℕ) : ℤ) (fun j => (s j : ℤ))‖ ≤
        ((b ^ L : ℕ) : ℝ) *
          ((blockTheta b q γ) ^ (goodBlockCount b q T₁ (fun j => (m * s j) / b ^ r)) +
            2 * ((q * m₁ * b ^ L₁ + 1 : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) := by
    intro u _
    set Q_u := (m * u + N₀) / b ^ r
    set R_u := (m * u + N₀) % b ^ r
    have hRu_lt : R_u < b ^ r := Nat.mod_lt _ hbr_pos
    set s' : Fin q → ℕ := fun j => m * s j
    have hre : ∀ z : ℕ,
        cubeProdZ (fun x : ℤ => e (γ * (sb b ((m : ℤ) * x + (N₀ : ℤ)) : ℝ)))
          ((q₀ * z + u : ℕ) : ℤ) (fun j => (s j : ℤ)) =
        cubeProdZ (fun v : ℤ => e (γ * (sb b v : ℝ)))
          ((m * (q₀ * z + u) + N₀ : ℕ) : ℤ) (fun j => (s' j : ℤ)) := by
      intro z; unfold cubeProdZ
      refine Finset.prod_congr rfl fun ω _ => ?_
      have harg : (m : ℤ) * (((q₀ * z + u : ℕ) : ℤ) + ∑ j : Fin q, if ω j then (s j : ℤ) else 0) + (N₀ : ℤ) =
          ((m * (q₀ * z + u) + N₀ : ℕ) : ℤ) + ∑ j : Fin q, if ω j then (s' j : ℤ) else 0 := by
        have h1 : (∑ j : Fin q, if ω j then (s' j : ℤ) else 0) =
            (m : ℤ) * ∑ j : Fin q, if ω j then (s j : ℤ) else 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by cases ω j <;> simp [s']
        rw [h1]; push_cast; ring
      dsimp only; rw [harg]
    simp_rw [hre]
    let F_orig : ℕ → ℂ := fun z =>
      cubeProdZ (fun v : ℤ => e (γ * (sb b v : ℝ))) ((m * (q₀ * z + u) + N₀ : ℕ) : ℤ) (fun j => (s' j : ℤ))
    let F_trunc : ℕ → ℂ := fun w =>
      cubeProdZ (fun v : ℤ => e (γ * (sb b v : ℝ))) ((b ^ r * w + R_u : ℕ) : ℤ) (fun j => (s' j : ℤ))
    have hdiff_tri : ‖∑ z ∈ range (b ^ L), F_orig z‖ ≤
        ‖∑ z ∈ range (b ^ L), F_trunc ((m₁ * z + Q_u) % b ^ L)‖ +
        ‖∑ z ∈ range (b ^ L), (F_orig z - F_trunc ((m₁ * z + Q_u) % b ^ L))‖ := by
      have hadd : (∑ z ∈ range (b ^ L), F_orig z) =
          (∑ z ∈ range (b ^ L), F_trunc ((m₁ * z + Q_u) % b ^ L)) +
          (∑ z ∈ range (b ^ L), (F_orig z - F_trunc ((m₁ * z + Q_u) % b ^ L))) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hadd]; exact norm_add_le _ _
    have hmain : ‖∑ z ∈ range (b ^ L), F_trunc ((m₁ * z + Q_u) % b ^ L)‖ ≤
        ((b ^ L : ℕ) : ℝ) * (blockTheta b q γ) ^ (goodBlockCount b q T₁ (fun j => s' j / b ^ r)) := by
      rw [sum_range_affine_coprime m₁ Q_u (b ^ L) hbL_pos hcopL F_trunc]
      have hdec := multi_block_cube_decay_shift b q r T₁ T₂ hb hq γ R_u hRu_lt s'
      have hLposR : (0 : ℝ) < ((b ^ (3 * q * (T₁ + T₂)) : ℕ) : ℝ) := by positivity
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, ← Nat.cast_pow,
        inv_mul_le_iff₀ hLposR] at hdec
      simpa only [F_trunc, L] using hdec
    have herr : ‖∑ z ∈ range (b ^ L), (F_orig z - F_trunc ((m₁ * z + Q_u) % b ^ L))‖ ≤
        2 * ((q * m₁ * b ^ L₁ + 1 : ℕ) : ℝ) := by
      have hmod_eq : ∀ z : ℕ,
          (m * (q₀ * z + u) + N₀) % b ^ (r + L) = b ^ r * ((m₁ * z + Q_u) % b ^ L) + R_u := by
        intro z
        have hdm : b ^ r * Q_u + R_u = m * u + N₀ := Nat.div_add_mod (m * u + N₀) (b ^ r)
        have hm_eq : m * (q₀ * z + u) + N₀ = b ^ r * (m₁ * z + Q_u) + R_u := by
          have : m * (q₀ * z) = b ^ r * (m₁ * z) := by dsimp only [m]; rw [hpow]; ring
          linarith
        rw [hm_eq, pow_add]
        have h1 := Nat.div_add_mod (m₁ * z + Q_u) (b ^ L)
        have hlt : b ^ r * ((m₁ * z + Q_u) % b ^ L) + R_u < b ^ r * b ^ L := by
          calc b ^ r * ((m₁ * z + Q_u) % b ^ L) + R_u
              < b ^ r * ((m₁ * z + Q_u) % b ^ L) + b ^ r := Nat.add_lt_add_left hRu_lt _
            _ = b ^ r * ((m₁ * z + Q_u) % b ^ L + 1) := by ring
            _ ≤ b ^ r * b ^ L := Nat.mul_le_mul_left _ (Nat.mod_lt _ hbL_pos)
        have heq2 : b ^ r * (m₁ * z + Q_u) + R_u =
            (b ^ r * b ^ L) * ((m₁ * z + Q_u) / b ^ L) + (b ^ r * ((m₁ * z + Q_u) % b ^ L) + R_u) := by
          calc b ^ r * (m₁ * z + Q_u) + R_u
              = b ^ r * (b ^ L * ((m₁ * z + Q_u) / b ^ L) + (m₁ * z + Q_u) % b ^ L) + R_u := by rw [h1]
            _ = (b ^ r * b ^ L) * ((m₁ * z + Q_u) / b ^ L) + (b ^ r * ((m₁ * z + Q_u) % b ^ L) + R_u) := by ring
        rw [heq2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have hs'_sum : ∑ j : Fin q, s' j ≤ q * m₁ * b ^ L₁ * b ^ r := by
        calc ∑ j : Fin q, m * s j
            ≤ ∑ _j : Fin q, m * (q₀ * b ^ L₁) := Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left m (hs j).le
          _ = q * (m * (q₀ * b ^ L₁)) := by simp
          _ = q * m₁ * b ^ L₁ * b ^ r := by dsimp only [m]; rw [hpow]; ring
      let bad : ℕ → ℝ := fun w => if w + (q * m₁ * b ^ L₁ + 1) ≤ b ^ L then 0 else 2
      have hpt : ∀ z ∈ range (b ^ L),
          ‖F_orig z - F_trunc ((m₁ * z + Q_u) % b ^ L)‖ ≤ bad ((m₁ * z + Q_u) % b ^ L) := by
        intro z _
        dsimp only [bad]
        split_ifs with hok
        · have hnc : (m * (q₀ * z + u) + N₀) % b ^ (r + L) + ∑ j : Fin q, s' j < b ^ (r + L) := by
            rw [hmod_eq z, pow_add]
            calc b ^ r * ((m₁ * z + Q_u) % b ^ L) + R_u + ∑ j : Fin q, s' j
                < b ^ r * ((m₁ * z + Q_u) % b ^ L) + b ^ r + q * m₁ * b ^ L₁ * b ^ r := by
                  have := Nat.add_lt_add_left hRu_lt (b ^ r * ((m₁ * z + Q_u) % b ^ L))
                  omega
              _ = b ^ r * ((m₁ * z + Q_u) % b ^ L + (q * m₁ * b ^ L₁ + 1)) := by ring
              _ ≤ b ^ r * b ^ L := Nat.mul_le_mul_left _ hok
          have heq := cubeProdZ_trunc_eq b q (r + L) hb hq γ (m * (q₀ * z + u) + N₀) s' hnc
          rw [hmod_eq z] at heq
          dsimp only [F_orig, F_trunc]
          rw [heq, sub_self, norm_zero]
        · calc ‖F_orig z - F_trunc ((m₁ * z + Q_u) % b ^ L)‖
              ≤ ‖F_orig z‖ + ‖F_trunc ((m₁ * z + Q_u) % b ^ L)‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_cubeProdZ_e, norm_cubeProdZ_e]; norm_num
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [sum_range_affine_coprime m₁ Q_u (b ^ L) hbL_pos hcopL bad]
      dsimp only [bad]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hcard_bad : ((range (b ^ L)).filter (fun w => ¬ w + (q * m₁ * b ^ L₁ + 1) ≤ b ^ L)).card ≤
          q * m₁ * b ^ L₁ + 1 := by
        set K := q * m₁ * b ^ L₁ + 1
        by_cases hK : K ≤ b ^ L
        · have hsub : (range (b ^ L)).filter (fun w => ¬ w + K ≤ b ^ L) ⊆ Ico (b ^ L - K) (b ^ L) := by
            intro w hw; simp only [mem_filter, mem_range, mem_Ico] at hw ⊢; omega
          exact (Finset.card_le_card hsub).trans (by simp; omega)
        · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp; omega)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_bad) (by norm_num)
    have hmul_div : ((b ^ L : ℕ) : ℝ) * (2 * ((q * m₁ * b ^ L₁ + 1 : ℕ) : ℝ) / ((b ^ L : ℕ) : ℝ)) =
        2 * ((q * m₁ * b ^ L₁ + 1 : ℕ) : ℝ) := by
      have hne : ((b ^ L : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    rw [mul_add, hmul_div]
    exact hdiff_tri.trans (add_le_add hmain herr)
  refine (Finset.sum_le_sum hu_bound).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, ← mul_assoc]
  have hcast : (q₀ : ℝ) * ((b ^ L : ℕ) : ℝ) = (P_Y : ℝ) := by dsimp only [P_Y]; push_cast; rfl
  rw [hcast]

/-! ### Stage 3B: Interval Tiling, Linear Shift Averaging, Quadrant Reduction, and `pureSingleCube_deg_one` -/

/-- Interval tiling: any interval `[0, Y)` splits into `Y / P_Y` full periods of length `P_Y`
plus a remainder `< P_Y`, giving the interval cube bound for linear arguments `m * u + N₀`. -/
theorem linear_interval_cube_bound (b q r m₀ q₀ m₁ T₁ T₂ N₀ Y : ℕ)
    (hb : 2 ≤ b) (hq : 1 ≤ q) (hq0 : 1 ≤ q₀) (hY : 1 ≤ Y) (hpow : b ^ r = m₀ * q₀)
    (hcop : Nat.Coprime m₁ b) (γ : ℝ)
    (s : Fin q → ℕ) (hs : ∀ j : Fin q, s j < q₀ * b ^ (3 * q * T₁)) :
    ‖((Y : ℂ)⁻¹) *
      ∑ y ∈ range Y,
        cubeProdZ (fun u : ℤ => e (γ * (sb b (((m₀ * m₁ : ℕ) : ℤ) * u + (N₀ : ℤ)) : ℝ)))
          (y : ℤ) (fun j => (s j : ℤ))‖ ≤
      (blockTheta b q γ) ^ (goodBlockCount b q T₁ (fun j => (m₀ * m₁ * s j) / b ^ r)) +
        2 * ((q * m₁ * b ^ (3 * q * T₁) + 1 : ℕ) : ℝ) / ((b ^ (3 * q * (T₁ + T₂)) : ℕ) : ℝ) +
        ((q₀ * b ^ (3 * q * (T₁ + T₂)) : ℕ) : ℝ) / (Y : ℝ) := by
  set m := m₀ * m₁
  set P_Y := q₀ * b ^ (3 * q * (T₁ + T₂))
  have hPY_pos : 0 < P_Y := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  set Q_Y := Y / P_Y
  set R_Y := Y % P_Y
  have hY_eq : Y = Q_Y * P_Y + R_Y := by
    have := Nat.div_add_mod Y P_Y; rw [mul_comm] at this; exact this.symm
  have hRY_lt : R_Y < P_Y := Nat.mod_lt Y hPY_pos
  have hYposR : (0 : ℝ) < (Y : ℝ) := by positivity
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hYposR]
  let F : ℕ → ℂ := fun y =>
    cubeProdZ (fun u : ℤ => e (γ * (sb b ((m : ℤ) * u + (N₀ : ℤ)) : ℝ))) (y : ℤ) (fun j => (s j : ℤ))
  have hFnorm : ∀ y, ‖F y‖ = 1 := fun y => norm_cubeProdZ_e q _ (y : ℤ) _
  -- Split `range Y` into `range (Q_Y * P_Y)` and `[Q_Y * P_Y, Y)`.
  have hsplit1 : ∑ y ∈ range Y, F y =
      (∑ y ∈ range (Q_Y * P_Y), F y) + ∑ y ∈ range R_Y, F (Q_Y * P_Y + y) := by
    rw [hY_eq, Finset.sum_range_add]
  -- Split `range (Q_Y * P_Y)` into `Q_Y` blocks of length `P_Y`.
  have hsplit2 : ∑ y ∈ range (Q_Y * P_Y), F y =
      ∑ p ∈ range Q_Y, ∑ u ∈ range P_Y, F (p * P_Y + u) := by
    rw [← Finset.sum_product']
    refine (Finset.sum_bij (fun x _ => x.1 * P_Y + x.2) ?_ ?_ ?_ ?_).symm
    · intro ⟨p, u⟩ hx
      rw [Finset.mem_product, mem_range, mem_range] at hx
      rw [mem_range]
      calc p * P_Y + u < p * P_Y + P_Y := Nat.add_lt_add_left hx.2 _
        _ = (p + 1) * P_Y := by ring
        _ ≤ Q_Y * P_Y := Nat.mul_le_mul_right P_Y hx.1
    · intro ⟨p1, u1⟩ hx1 ⟨p2, u2⟩ hx2 heq
      rw [Finset.mem_product, mem_range, mem_range] at hx1 hx2
      have hp : p1 = p2 := by
        have := congr_arg (· / P_Y) heq
        simpa [mul_comm _ P_Y, Nat.mul_add_div hPY_pos, Nat.div_eq_of_lt hx1.2, Nat.div_eq_of_lt hx2.2] using this
      have hu : u1 = u2 := by
        have := congr_arg (· % P_Y) heq
        simpa [mul_comm _ P_Y, Nat.mul_add_mod, Nat.mod_eq_of_lt hx1.2, Nat.mod_eq_of_lt hx2.2] using this
      exact Prod.ext hp hu
    · intro y hy
      rw [mem_range] at hy
      refine ⟨(y / P_Y, y % P_Y), ?_, by rw [mul_comm, Nat.div_add_mod]⟩
      rw [Finset.mem_product, mem_range, mem_range]
      exact ⟨(Nat.div_lt_iff_lt_mul hPY_pos).2 hy, Nat.mod_lt y hPY_pos⟩
    · intro _ _; rfl
  change ‖∑ y ∈ range Y, F y‖ ≤ _
  rw [hsplit1, hsplit2]
  set B_per : ℝ := (blockTheta b q γ) ^ (goodBlockCount b q T₁ (fun j => (m * s j) / b ^ r)) +
    2 * ((q * m₁ * b ^ (3 * q * T₁) + 1 : ℕ) : ℝ) / ((b ^ (3 * q * (T₁ + T₂)) : ℕ) : ℝ)
  have hB_nonneg : 0 ≤ B_per := by
    have h1 : 0 ≤ blockTheta b q γ := blockTheta_nonneg b q hb γ
    positivity
  have hper_bound : ∀ p ∈ range Q_Y, ‖∑ u ∈ range P_Y, F (p * P_Y + u)‖ ≤ (P_Y : ℝ) * B_per := by
    intro p _
    have hshift : ∀ u : ℕ, F (p * P_Y + u) =
        cubeProdZ (fun x : ℤ => e (γ * (sb b ((m : ℤ) * x + ((N₀ + m * (p * P_Y) : ℕ) : ℤ)) : ℝ)))
          (u : ℤ) (fun j => (s j : ℤ)) := by
      intro u; dsimp only [F]; unfold cubeProdZ
      refine Finset.prod_congr rfl fun ω _ => ?_
      have harg : (m : ℤ) * (((p * P_Y + u : ℕ) : ℤ) + ∑ j : Fin q, if ω j then (s j : ℤ) else 0) + (N₀ : ℤ) =
          (m : ℤ) * ((u : ℤ) + ∑ j : Fin q, if ω j then (s j : ℤ) else 0) + ((N₀ + m * (p * P_Y) : ℕ) : ℤ) := by
        push_cast; ring
      dsimp only; rw [harg]
    simp_rw [hshift]
    have hpb := linear_period_cube_bound b q r m₀ q₀ m₁ T₁ T₂ (N₀ + m * (p * P_Y)) hb hq hq0 hpow hcop γ s hs
    have hPYposR : (0 : ℝ) < (P_Y : ℝ) := by positivity
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hPYposR] at hpb
    exact hpb
  have hmain_bound : ‖∑ p ∈ range Q_Y, ∑ u ∈ range P_Y, F (p * P_Y + u)‖ ≤ (Y : ℝ) * B_per := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hper_bound).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, ← mul_assoc]
    have hQPY_le : ((Q_Y : ℝ) * (P_Y : ℝ)) ≤ (Y : ℝ) := by
      exact_mod_cast (show Q_Y * P_Y ≤ Y by omega)
    exact mul_le_mul_of_nonneg_right hQPY_le hB_nonneg
  have hrem_bound : ‖∑ y ∈ range R_Y, F (Q_Y * P_Y + y)‖ ≤ (P_Y : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [hFnorm, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range]
    exact_mod_cast hRY_lt.le
  have hYdiv : (Y : ℝ) * ((P_Y : ℝ) / (Y : ℝ)) = (P_Y : ℝ) := mul_div_cancel₀ _ hYposR.ne'
  calc ‖(∑ p ∈ range Q_Y, ∑ u ∈ range P_Y, F (p * P_Y + u)) + ∑ y ∈ range R_Y, F (Q_Y * P_Y + y)‖
      ≤ ‖∑ p ∈ range Q_Y, ∑ u ∈ range P_Y, F (p * P_Y + u)‖ +
        ‖∑ y ∈ range R_Y, F (Q_Y * P_Y + y)‖ := norm_add_le _ _
    _ ≤ (Y : ℝ) * B_per + (P_Y : ℝ) := add_le_add hmain_bound hrem_bound
    _ = (Y : ℝ) * (B_per + (P_Y : ℝ) / (Y : ℝ)) := by rw [mul_add (Y : ℝ) B_per, hYdiv]

/-- Exact average of `(blockTheta b q γ)^(goodBlockCount b q T s)` over `s ∈ [0, b^(3*q*T))^q`. -/
lemma sum_blockTheta_goodBlockCount_eq (b q T : ℕ) (hb : 2 ≤ b) (hq : 1 ≤ q) (γ : ℝ) :
    ∑ s ∈ Fintype.piFinset (fun _ : Fin q => range (b ^ (3 * q * T))),
      (blockTheta b q γ) ^ (goodBlockCount b q T s) =
    ((b ^ (3 * q * T) : ℕ) : ℝ) ^ q * (avgBlockEta b q γ) ^ T := by
  have hterm : ∀ s : Fin q → ℕ,
      (blockTheta b q γ) ^ (goodBlockCount b q T s) =
        ∏ t : Fin T, (if isGoodBlock b q t.val s then blockTheta b q γ else 1) := by
    intro s
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1; unfold goodBlockCount
    refine Finset.card_bij (fun (k : ℕ) _ => ⟨k, by
      rename_i hk; exact (mem_range.1 (mem_filter.1 hk).1)⟩) ?_ ?_ ?_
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
    have h2 : b ^ q * b ^ q ≤ b ^ (3 * q) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    calc aStar b q j * b ^ q ≤ b ^ (q - 1) * b ^ q := Nat.mul_le_mul_right _ hj_le
      _ < b ^ q * b ^ q := Nat.mul_lt_mul_of_pos_right h1 (pow_pos (by omega) q)
      _ ≤ b ^ B := h2
  have hbij :
      ∑ s ∈ Fintype.piFinset (fun _ : Fin q => range (b ^ (B * T))),
        ∏ t : Fin T, (if isGoodBlock b q t.val s then blockTheta b q γ else 1) =
      ∑ blk ∈ Fintype.piFinset (fun _ : Fin T => V),
        ∏ t : Fin T, (if blk t = aStarBlk then blockTheta b q γ else 1) := by
    refine Finset.sum_bij (fun s _ => fun t j => blockVal b B t.val (s j)) ?_ ?_ ?_ ?_
    · intro s _; rw [Fintype.mem_piFinset]; intro t; rw [Fintype.mem_piFinset]; intro j
      exact mem_range.2 (Nat.mod_lt _ (pow_pos (by omega) B))
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [Fintype.mem_piFinset] at hs₁ hs₂; funext j
      have h1 := fromBlocks_toBlocks b B hb T (s₁ j) (by rw [mul_comm]; exact mem_range.1 (hs₁ j))
      have h2 := fromBlocks_toBlocks b B hb T (s₂ j) (by rw [mul_comm]; exact mem_range.1 (hs₂ j))
      rw [← h1, ← h2]; congr 1; funext t; exact congr_fun (congr_fun heq t) j
    · intro blk hblk; rw [Fintype.mem_piFinset] at hblk
      refine ⟨fun j => fromBlocks b B T (fun t => blk t j), ?_, ?_⟩
      · rw [Fintype.mem_piFinset]; intro j; rw [mem_range, mul_comm]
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
  have hfactor :
      ∑ blk ∈ Fintype.piFinset (fun _ : Fin T => V),
        ∏ t : Fin T, (if blk t = aStarBlk then blockTheta b q γ else 1) =
      ∏ _t : Fin T, ∑ v ∈ V, (if v = aStarBlk then blockTheta b q γ else 1) :=
    (Finset.prod_univ_sum (t := fun _ : Fin T => V)
      (f := fun _ v => if v = aStarBlk then blockTheta b q γ else 1)).symm
  rw [hfactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hinner : ∑ v ∈ V, (if v = aStarBlk then blockTheta b q γ else 1) =
      ((b ^ (3 * q * q) : ℕ) : ℝ) * avgBlockEta b q γ := by
    rw [← Finset.add_sum_erase V _ haStar_mem, if_pos rfl]
    have hrest : ∑ v ∈ V.erase aStarBlk, (if v = aStarBlk then blockTheta b q γ else 1) =
        ((V.card - 1 : ℕ) : ℝ) := by
      have hcongr : ∑ v ∈ V.erase aStarBlk, (if v = aStarBlk then blockTheta b q γ else 1) =
          ∑ _v ∈ V.erase aStarBlk, (1 : ℝ) :=
        Finset.sum_congr rfl fun v hv => if_neg (Finset.ne_of_mem_erase hv)
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem haStar_mem]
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
  rw [hinner, mul_pow]
  congr 1
  exact_mod_cast (show (b ^ (3 * q * q)) ^ T = (b ^ (3 * q * T)) ^ q by
    rw [← pow_mul, ← pow_mul]; congr 1; ring)

lemma goodBlockCount_mod_eq (b q T : ℕ) (hb : 2 ≤ b) (s : Fin q → ℕ) :
    goodBlockCount b q T (fun j => s j % b ^ (3 * q * T)) = goodBlockCount b q T s := by
  unfold goodBlockCount
  congr 1
  refine Finset.filter_congr fun t ht => ?_
  have htlt : t < T := mem_range.1 ht
  unfold isGoodBlock
  refine forall_congr' fun j => ?_
  have hbv : blockVal b (3 * q) t (s j % b ^ (3 * q * T)) = blockVal b (3 * q) t (s j) := by
    unfold blockVal
    have hle : (t + 1) * (3 * q) ≤ 3 * q * T := by
      have : (t + 1) * (3 * q) ≤ T * (3 * q) := Nat.mul_le_mul_right (3 * q) htlt
      linarith
    have hpow : b ^ (3 * q * T) =
        b ^ (t * (3 * q)) * (b ^ (3 * q) * b ^ (3 * q * T - (t + 1) * (3 * q))) := by
      rw [← pow_add, ← pow_add]; congr 1
      have : t * (3 * q) + (3 * q + (3 * q * T - (t + 1) * (3 * q))) =
          (t + 1) * (3 * q) + (3 * q * T - (t + 1) * (3 * q)) := by rw [Nat.add_mul, one_mul]; omega
      omega
    rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  rw [hbv]

/-- Averaging `(blockTheta b q γ)^(goodBlockCount b q T₁ ((m₀*m₁*s)/b^r))` over
`s ∈ [0, q₀ * b^(3*q*T₁))^q` equals `(avgBlockEta b q γ) ^ T₁` identically. -/
lemma avg_goodBlockCount_linear (b q r m₀ q₀ m₁ T₁ : ℕ)
    (hb : 2 ≤ b) (hq : 1 ≤ q) (hq0 : 1 ≤ q₀) (hpow : b ^ r = m₀ * q₀)
    (hcop : Nat.Coprime m₁ b) (γ : ℝ) :
    (((q₀ * b ^ (3 * q * T₁) : ℕ) : ℝ) ^ q)⁻¹ *
      ∑ s ∈ Fintype.piFinset (fun _ : Fin q => range (q₀ * b ^ (3 * q * T₁))),
        (blockTheta b q γ) ^ (goodBlockCount b q T₁ (fun j => (m₀ * m₁ * s j) / b ^ r)) =
      (avgBlockEta b q γ) ^ T₁ := by
  set L₁ := 3 * q * T₁
  set M := b ^ L₁
  have hMpos : 0 < M := pow_pos (by omega) L₁
  have hq0pos : 0 < q₀ := by omega
  have hbrpos : 0 < b ^ r := pow_pos (by omega) r
  have hcopM : Nat.Coprime m₁ M := hcop.pow_right L₁
  have hpos : (0 : ℝ) < ((q₀ * M : ℕ) : ℝ) ^ q := by positivity
  rw [inv_mul_eq_iff_eq_mul₀ hpos.ne']
  -- Split `s ∈ piFinset (range (q₀ * M))` into `v ∈ piFinset (range q₀)` and `t ∈ piFinset (range M)`
  -- via `s j = q₀ * t j + v j`.
  have hsplit_s :
      ∑ s ∈ Fintype.piFinset (fun _ : Fin q => range (q₀ * M)),
        (blockTheta b q γ) ^ (goodBlockCount b q T₁ (fun j => (m₀ * m₁ * s j) / b ^ r)) =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin q => range q₀),
        ∑ t ∈ Fintype.piFinset (fun _ : Fin q => range M),
          (blockTheta b q γ) ^ (goodBlockCount b q T₁ (fun j => (m₀ * m₁ * (q₀ * t j + v j)) / b ^ r)) := by
    rw [← Finset.sum_product']
    refine (Finset.sum_bij (fun p _ => fun j => q₀ * p.2 j + p.1 j) ?_ ?_ ?_ ?_).symm
    · intro ⟨v, t⟩ hp
      rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
      rw [Fintype.mem_piFinset]; intro j; rw [mem_range]
      have hv := mem_range.1 (hp.1 j)
      have ht := mem_range.1 (hp.2 j)
      calc q₀ * t j + v j < q₀ * t j + q₀ := Nat.add_lt_add_left hv _
        _ = q₀ * (t j + 1) := by ring
        _ ≤ q₀ * M := Nat.mul_le_mul_left q₀ ht
    · intro ⟨v1, t1⟩ hp1 ⟨v2, t2⟩ hp2 heq
      rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp1 hp2
      have hv : v1 = v2 := by
        funext j
        have h := congr_arg (· % q₀) (congr_fun heq j)
        simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 (hp1.1 j)),
          Nat.mod_eq_of_lt (mem_range.1 (hp2.1 j))] using h
      have ht : t1 = t2 := by
        funext j
        have h := congr_arg (· / q₀) (congr_fun heq j)
        simpa [Nat.mul_add_div hq0pos, Nat.div_eq_of_lt (mem_range.1 (hp1.1 j)),
          Nat.div_eq_of_lt (mem_range.1 (hp2.1 j))] using h
      exact Prod.ext hv ht
    · intro s hs
      rw [Fintype.mem_piFinset] at hs
      refine ⟨(fun j => s j % q₀, fun j => s j / q₀), ?_, ?_⟩
      · rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
        refine ⟨fun j => mem_range.2 (Nat.mod_lt _ hq0pos), fun j => mem_range.2 ?_⟩
        exact (Nat.div_lt_iff_lt_mul hq0pos).2 (by rw [mul_comm]; exact mem_range.1 (hs j))
      · funext j; exact Nat.div_add_mod (s j) q₀
    · intro _ _; rfl
  rw [hsplit_s]
  have hv_eval : ∀ v ∈ Fintype.piFinset (fun _ : Fin q => range q₀),
      ∑ t ∈ Fintype.piFinset (fun _ : Fin q => range M),
        (blockTheta b q γ) ^ (goodBlockCount b q T₁ (fun j => (m₀ * m₁ * (q₀ * t j + v j)) / b ^ r)) =
      ((M : ℝ) ^ q) * (avgBlockEta b q γ) ^ T₁ := by
    intro v _
    -- For each `j`, `(m₀ * m₁ * (q₀ * t j + v j)) / b^r = m₁ * t j + (m₀ * m₁ * v j) / b^r`.
    have hdiv_eq : ∀ (t : Fin q → ℕ) (j : Fin q),
        (m₀ * m₁ * (q₀ * t j + v j)) / b ^ r = m₁ * t j + (m₀ * m₁ * v j) / b ^ r := by
      intro t j
      have h1 : m₀ * m₁ * (q₀ * t j + v j) = b ^ r * (m₁ * t j) + m₀ * m₁ * v j := by
        rw [hpow]; ring
      rw [h1, Nat.mul_add_div hbrpos]
    simp_rw [hdiv_eq]
    have hmod_rew : ∀ t : Fin q → ℕ,
        goodBlockCount b q T₁ (fun j => m₁ * t j + (m₀ * m₁ * v j) / b ^ r) =
        goodBlockCount b q T₁ (fun j => (m₁ * t j + (m₀ * m₁ * v j) / b ^ r) % M) :=
      fun t => (goodBlockCount_mod_eq b q T₁ hb _).symm
    simp_rw [hmod_rew]
    -- Coordinatewise affine bijection `t j ↦ (m₁ * t j + Q_j) % M` on `piFinset (range M)`.
    set Q : Fin q → ℕ := fun j => (m₀ * m₁ * v j) / b ^ r
    have hex_inv : ∃ u : ℕ, m₁ * u ≡ 1 [MOD M] := by
      let e := (ZMod.unitOfCoprime m₁ hcopM).inv
      refine ⟨(e : ZMod M).val, ?_⟩
      rw [← ZMod.natCast_eq_natCast_iff]
      have : NeZero M := ⟨hMpos.ne'⟩
      push_cast; rw [ZMod.natCast_zmod_val]
      change ((ZMod.unitOfCoprime m₁ hcopM : (ZMod M)ˣ) : ZMod M) * (e : ZMod M) = 1
      exact Units.mul_inv _
    rcases hex_inv with ⟨u, hu⟩
    have hbij_t :
        ∑ t ∈ Fintype.piFinset (fun _ : Fin q => range M),
          (blockTheta b q γ) ^ (goodBlockCount b q T₁ (fun j => (m₁ * t j + Q j) % M)) =
        ∑ w ∈ Fintype.piFinset (fun _ : Fin q => range M),
          (blockTheta b q γ) ^ (goodBlockCount b q T₁ w) := by
      refine Finset.sum_bij (fun t _ => fun j => (m₁ * t j + Q j) % M) ?_ ?_ ?_ ?_
      · intro t _; rw [Fintype.mem_piFinset]; intro j; exact mem_range.2 (Nat.mod_lt _ hMpos)
      · intro t₁ ht₁ t₂ ht₂ heq
        rw [Fintype.mem_piFinset] at ht₁ ht₂; funext j
        have h1 : m₁ * t₁ j + Q j ≡ m₁ * t₂ j + Q j [MOD M] := congr_fun heq j
        have h2 : m₁ * t₁ j ≡ m₁ * t₂ j [MOD M] := Nat.ModEq.add_right_cancel' (Q j) h1
        have h3 : t₁ j ≡ t₂ j [MOD M] := Nat.ModEq.cancel_left_of_coprime hcopM.symm h2
        rw [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.1 (ht₁ j)),
          Nat.mod_eq_of_lt (mem_range.1 (ht₂ j))] at h3
        exact h3
      · intro w hw
        rw [Fintype.mem_piFinset] at hw
        refine ⟨fun j => (u * (w j + (M - Q j % M))) % M, ?_, ?_⟩
        · rw [Fintype.mem_piFinset]; intro j; exact mem_range.2 (Nat.mod_lt _ hMpos)
        · funext j
          have hwj := mem_range.1 (hw j)
          have hQlt : Q j % M < M := Nat.mod_lt (Q j) hMpos
          have h1 : m₁ * ((u * (w j + (M - Q j % M))) % M) ≡ m₁ * (u * (w j + (M - Q j % M))) [MOD M] :=
            Nat.ModEq.mul_left m₁ (Nat.mod_modEq _ M)
          have h2 : m₁ * (u * (w j + (M - Q j % M))) ≡ 1 * (w j + (M - Q j % M)) [MOD M] := by
            rw [← mul_assoc]; exact Nat.ModEq.mul_right _ hu
          have h3 : m₁ * ((u * (w j + (M - Q j % M))) % M) + Q j ≡ (w j + (M - Q j % M)) + Q j % M [MOD M] :=
            ((h1.trans h2).trans (by rw [one_mul])).add (Nat.mod_modEq (Q j) M).symm
          have h4 : (w j + (M - Q j % M)) + Q j % M = w j + M := by omega
          rw [h4] at h3
          have h5 : m₁ * ((u * (w j + (M - Q j % M))) % M) + Q j ≡ w j [MOD M] :=
            h3.trans (by simp [Nat.ModEq])
          rw [Nat.ModEq, Nat.mod_eq_of_lt hwj] at h5; exact h5
      · intro _ _; rfl
    rw [hbij_t]
    exact sum_blockTheta_goodBlockCount_eq b q T₁ hb hq γ
  rw [Finset.sum_congr rfl hv_eval, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Fintype.piFinset (fun _ : Fin q => range q₀)).card = q₀ ^ q := by
    simp [Fintype.card_piFinset]
  rw [hcard, ← mul_assoc]
  congr 1
  push_cast; rw [mul_pow]

/-! #### Quadrant Sign-Flip & Window-Boundary Reduction for `locCube` -/

lemma conjPow_prod {α : Type*} (k : ℕ) (S : Finset α) (f : α → ℂ) :
    conjPow k (∏ a ∈ S, f a) = ∏ a ∈ S, conjPow k (f a) := by
  unfold conjPow; split_ifs; rfl; exact map_prod (starRingEnd ℂ) f S

lemma conjPow_conjPow (k m : ℕ) (z : ℂ) : conjPow k (conjPow m z) = conjPow (k + m) z := by
  unfold conjPow
  by_cases hk : Even k <;> by_cases hm : Even m
  · have hkm : Even (k + m) := hk.add hm
    simp [hk, hm, hkm]
  · have hkm : ¬ Even (k + m) := by
      rw [Nat.even_add]; exact fun h => hm (h.1 hk)
    simp [hk, hm, hkm]
  · have hkm : ¬ Even (k + m) := by
      rw [Nat.even_add]; exact fun h => hk (h.2 hm)
    simp [hk, hm, hkm]
  · have hkm : Even (k + m) := by
      rw [Nat.even_add]; exact ⟨fun h => (hk h).elim, fun h => (hm h).elim⟩
    simp [hk, hm, hkm]

lemma cubeWeight_xor_parity {r : ℕ} (p ω : Fin r → Bool) :
    Even (cubeWeight ω) ↔
      Even ((Finset.univ.filter (fun j : Fin r => p j = true)).card +
        cubeWeight (fun j => xor (p j) (ω j))) := by
  -- Use `Nat.even_iff` and show `cubeWeight ω + |p| + cubeWeight (xor p ω)` is even!
  have hsum : ∀ (S : Finset (Fin r)),
      Even ((S.filter (fun j => ω j = true)).card +
        (S.filter (fun j => p j = true)).card +
        (S.filter (fun j => xor (p j) (ω j) = true)).card) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S' ha ih =>
      have h1 : ((insert a S').filter (fun j => ω j = true)).card =
          (if ω a = true then 1 else 0) + (S'.filter (fun j => ω j = true)).card := by
        rw [Finset.filter_insert]; split_ifs with h
        · rw [Finset.card_insert_of_notMem (by simp [ha])]; omega
        · omega
      have h2 : ((insert a S').filter (fun j => p j = true)).card =
          (if p a = true then 1 else 0) + (S'.filter (fun j => p j = true)).card := by
        rw [Finset.filter_insert]; split_ifs with h
        · rw [Finset.card_insert_of_notMem (by simp [ha])]; omega
        · omega
      have h3 : ((insert a S').filter (fun j => xor (p j) (ω j) = true)).card =
          (if xor (p a) (ω a) = true then 1 else 0) +
            (S'.filter (fun j => xor (p j) (ω j) = true)).card := by
        rw [Finset.filter_insert]; split_ifs with h
        · rw [Finset.card_insert_of_notMem (by simp [ha])]; omega
        · omega
      rw [h1, h2, h3]
      have hloc : Even ((if ω a = true then 1 else 0) + (if p a = true then 1 else 0) +
          (if xor (p a) (ω a) = true then 1 else 0)) := by
        cases ω a <;> cases p a <;> decide
      have hrearr :
          ((if ω a = true then 1 else 0) + (S'.filter (fun j => ω j = true)).card) +
          ((if p a = true then 1 else 0) + (S'.filter (fun j => p j = true)).card) +
          ((if xor (p a) (ω a) = true then 1 else 0) +
            (S'.filter (fun j => xor (p j) (ω j) = true)).card) =
          ((if ω a = true then 1 else 0) + (if p a = true then 1 else 0) +
            (if xor (p a) (ω a) = true then 1 else 0)) +
          ((S'.filter (fun j => ω j = true)).card + (S'.filter (fun j => p j = true)).card +
            (S'.filter (fun j => xor (p j) (ω j) = true)).card) := by ring
      rw [hrearr]
      exact hloc.add ih
  have hall := hsum Finset.univ
  unfold cubeWeight
  rw [add_assoc, Nat.even_add] at hall
  exact hall

/-- Exact quadrant sign-flip identity for `cubeProdZ`: flipping every negative shift `s j < 0`
to `|s j|` conjugates `cubeProdZ` by the parity of negative coordinates and shifts `y` by
`offset(s) = ∑_{s j < 0} (-s j)`. -/
lemma cubeProdZ_sign_flip {r : ℕ} (G : ℤ → ℂ) (y : ℤ) (s : Fin r → ℤ) :
    cubeProdZ G y s =
      conjPow ((Finset.univ.filter (fun j : Fin r => s j < 0)).card)
        (cubeProdZ G (y - ∑ j : Fin r, if s j < 0 then -s j else 0) (fun j => |s j|)) := by
  let p : Fin r → Bool := fun j => decide (s j < 0)
  have hp_card : (Finset.univ.filter (fun j : Fin r => s j < 0)).card =
      (Finset.univ.filter (fun j : Fin r => p j = true)).card := by
    congr 1
  rw [hp_card]
  unfold cubeProdZ
  rw [conjPow_prod]
  refine Finset.prod_bij (fun ω _ => fun j => xor (p j) (ω j))
    (fun _ _ => mem_univ _)
    (fun ω₁ _ ω₂ _ h => by
      funext j; have hj := congr_fun h j
      cases hp : p j <;> cases h1 : ω₁ j <;> cases h2 : ω₂ j <;> simp_all)
    (fun ω' _ => ⟨fun j => xor (p j) (ω' j), mem_univ _, by
      funext j; dsimp only; cases p j <;> cases ω' j <;> rfl⟩) ?_
  intro ω _
  rw [conjPow_conjPow]
  have harg : y + ∑ j : Fin r, (if ω j then s j else 0) =
      (y - ∑ j : Fin r, if s j < 0 then -s j else 0) +
        ∑ j : Fin r, (if xor (p j) (ω j) then |s j| else 0) := by
    have hterm : ∀ j : Fin r,
        (if ω j then s j else 0) + (if s j < 0 then -s j else 0) =
          if xor (p j) (ω j) then |s j| else 0 := by
      intro j
      by_cases hs : s j < 0
      · have hpj : p j = true := decide_eq_true hs
        have habs : |s j| = -s j := abs_of_neg hs
        cases ω j <;> simp [hs, hpj, habs]
      · have hpj : p j = false := decide_eq_false hs
        have habs : |s j| = s j := abs_of_nonneg (not_lt.1 hs)
        cases ω j <;> simp [hs, hpj, habs]
    have hsum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hterm j
    rw [Finset.sum_add_distrib] at hsum
    linarith
  rw [harg]
  have hpar := cubeWeight_xor_parity p ω
  unfold conjPow
  by_cases he : Even (cubeWeight ω)
  · rw [if_pos he, if_pos (hpar.1 he)]
  · rw [if_neg he, if_neg (fun h => he (hpar.2 h))]

/-- Reduction of `locCube q (win ... a Y) Y J` to the unweighted nonnegative-shift average over
`s ∈ [0, J)^q`, with boundary + sign-flip error at most `2^q * 6 * q * J / Y`. -/
lemma locCube_win_le_nonneg_avg (q Y J a : ℕ) (hq : 1 ≤ q) (hY : 1 ≤ Y) (hJ : 1 ≤ J)
    (G : ℤ → ℂ) (hG : ∀ u : ℤ, ‖G u‖ = 1) :
    locCube q (win (fun x => G ((x : ℤ) - (a : ℤ))) a Y) Y J ≤
      ((2 : ℝ) ^ q) * ((((J : ℝ) ^ q)⁻¹) *
        ∑ s ∈ Fintype.piFinset (fun _ : Fin q => range J),
          ‖((Y : ℂ)⁻¹) * ∑ y ∈ range Y, cubeProdZ G (y : ℤ) (fun j => (s j : ℤ))‖) +
      ((2 : ℝ) ^ q) * (6 * (q : ℝ) * (J : ℝ) / (Y : ℝ)) := by
  set A : ℤ → ℂ := win (fun x => G ((x : ℤ) - (a : ℤ))) a Y
  have hprod_le_R : ∀ {α : Type} (S : Finset α) (f g : α → ℝ),
      (∀ x ∈ S, 0 ≤ f x) → (∀ x ∈ S, f x ≤ g x) → ∏ x ∈ S, f x ≤ ∏ x ∈ S, g x := by
    intro α S f g hf hfg
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S' ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      refine mul_le_mul (hfg a (mem_insert_self a S'))
        (ih (fun x hx => hf x (mem_insert_of_mem hx)) (fun x hx => hfg x (mem_insert_of_mem hx)))
        (Finset.prod_nonneg fun x hx => hf x (mem_insert_of_mem hx))
        (le_trans (hf a (mem_insert_self a S')) (hfg a (mem_insert_self a S')))
  have hAnorm : ∀ (y : ℤ) (s : Fin q → ℤ), ‖cubeProdZ A y s‖ ≤ 1 := by
    intro y s; unfold cubeProdZ; rw [norm_prod]
    calc ∏ ω : Fin q → Bool, ‖conjPow (cubeWeight ω) (A (y + ∑ j : Fin q, if ω j then s j else 0))‖
        ≤ ∏ _ω : Fin q → Bool, (1 : ℝ) := hprod_le_R Finset.univ _ _ (fun _ _ => norm_nonneg _) fun ω _ => by
          rw [norm_conjPow]; dsimp only [A, win]; split_ifs <;> simp [hG]
      _ = 1 := by simp
  have hGnorm : ∀ (y : ℤ) (s : Fin q → ℤ), ‖cubeProdZ G y s‖ = 1 := by
    intro y s; unfold cubeProdZ; rw [norm_prod]
    refine Finset.prod_eq_one fun ω _ => ?_
    rw [norm_conjPow, hG]
  have hYpos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hJpos : (0 : ℝ) < (J : ℝ) := by positivity
  -- Step 1: For every `s ∈ piFinset (Ioo (-J) J)`, compare the `A`-sum to the `G`-sum at `|s|`.
  have hpt : ∀ s ∈ Fintype.piFinset (fun _ : Fin q => Ioo (-(J : ℤ)) J),
      ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖ ≤
        ‖((Y : ℂ)⁻¹) * ∑ y ∈ range Y, cubeProdZ G (y : ℤ) (fun j => ((|s j|).toNat : ℤ))‖ +
          6 * (q : ℝ) * (J : ℝ) / (Y : ℝ) := by
    intro s hs
    rw [Fintype.mem_piFinset] at hs
    have hs_abs : ∀ j : Fin q, |s j| ≤ (J : ℤ) := fun j => by
      have hj := mem_Ioo.1 (hs j); exact (abs_lt.2 hj).le
    have hsum_abs_le : ∀ ω : Fin q → Bool, |∑ j : Fin q, if ω j then s j else 0| ≤ (q : ℤ) * (J : ℤ) := by
      intro ω
      calc |∑ j : Fin q, if ω j then s j else 0|
          ≤ ∑ j : Fin q, |if ω j then s j else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin q, (J : ℤ) := Finset.sum_le_sum fun j _ => by
            cases ω j; simp; exact hs_abs j
        _ = (q : ℤ) * (J : ℤ) := by simp
    -- (a) Replace `cubeProdZ A y s` by `cubeProdZ G y s` on `Ico 0 Y`: agrees for `q*J ≤ y < Y - q*J`.
    have hAG : ‖∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s - ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ G y s‖ ≤
        4 * (q : ℝ) * (J : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      set Bad := (Ico (0 : ℤ) Y).filter (fun y => ¬ ((q : ℤ) * (J : ℤ) ≤ y ∧ y + (q : ℤ) * (J : ℤ) < (Y : ℤ)))
      have hzero : ∀ y ∈ Ico (0 : ℤ) Y, y ∉ Bad → cubeProdZ A y s - cubeProdZ G y s = 0 := by
        intro y hy hnb
        have hok : (q : ℤ) * (J : ℤ) ≤ y ∧ y + (q : ℤ) * (J : ℤ) < (Y : ℤ) := by
          by_contra hc; exact hnb (mem_filter.2 ⟨hy, hc⟩)
        suffices h : cubeProdZ A y s = cubeProdZ G y s by rw [h, sub_self]
        unfold cubeProdZ
        refine Finset.prod_congr rfl fun ω _ => ?_
        congr 1
        set u := y + ∑ j : Fin q, if ω j then s j else 0
        have hu_lo : 0 ≤ u := by
          have := (abs_le.1 (hsum_abs_le ω)).1; linarith
        have hu_hi : u < (Y : ℤ) := by
          have := (abs_le.1 (hsum_abs_le ω)).2; linarith
        dsimp only [A, win]; rw [if_pos ⟨hu_lo, hu_hi⟩]
        congr 1; omega
      have hsum_bad : ∑ y ∈ Ico (0 : ℤ) Y, ‖cubeProdZ A y s - cubeProdZ G y s‖ ≤
          ∑ _y ∈ Bad, (2 : ℝ) := by
        rw [← Finset.sum_subset (Finset.filter_subset _ (Ico (0 : ℤ) Y))
          (fun y hy hnb => by rw [hzero y hy hnb, norm_zero])]
        refine Finset.sum_le_sum fun y _ => ?_
        calc ‖cubeProdZ A y s - cubeProdZ G y s‖
            ≤ ‖cubeProdZ A y s‖ + ‖cubeProdZ G y s‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (hAnorm y s) (hGnorm y s).le
          _ = 2 := by norm_num
      refine hsum_bad.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hBad_sub : Bad ⊆ Ico (0 : ℤ) ((q : ℤ) * (J : ℤ)) ∪
          Ico ((Y : ℤ) - (q : ℤ) * (J : ℤ)) (Y : ℤ) := by
        intro y hy
        simp only [Bad, mem_filter, mem_Ico, mem_union] at hy ⊢
        omega
      have hcard_bad : (Bad.card : ℝ) ≤ 2 * (q : ℝ) * (J : ℝ) := by
        have h1 : Bad.card ≤ (Ico (0 : ℤ) ((q : ℤ) * (J : ℤ))).card +
            (Ico ((Y : ℤ) - (q : ℤ) * (J : ℤ)) (Y : ℤ)).card :=
          (Finset.card_le_card hBad_sub).trans (Finset.card_union_le _ _)
        have h2 : (Ico (0 : ℤ) ((q : ℤ) * (J : ℤ))).card = q * J := by
          rw [Int.card_Ico, sub_zero, ← Nat.cast_mul, Int.toNat_natCast]
        have h3 : (Ico ((Y : ℤ) - (q : ℤ) * (J : ℤ)) (Y : ℤ)).card = q * J := by
          rw [Int.card_Ico, sub_sub_cancel, ← Nat.cast_mul, Int.toNat_natCast]
        have h4 : Bad.card ≤ 2 * (q * J) := by omega
        rw [mul_assoc]; exact_mod_cast h4
      linarith
    -- (b) Quadrant sign-flip + shift by `off ≤ q * J` on `G`.
    set off : ℤ := ∑ j : Fin q, if s j < 0 then -s j else 0
    have hoff_nonneg : 0 ≤ off := Finset.sum_nonneg fun j _ => by split_ifs <;> linarith
    have hoff_le : off ≤ (q : ℤ) * (J : ℤ) := by
      calc off ≤ ∑ _j : Fin q, (J : ℤ) := Finset.sum_le_sum fun j _ => by
            split_ifs with h
            · have := hs_abs j; rw [abs_of_neg h] at this; exact this
            · positivity
        _ = (q : ℤ) * (J : ℤ) := by simp
    set sN : Fin q → ℤ := fun j => ((|s j|).toNat : ℤ)
    have hsN_eq : sN = fun j => |s j| := by
      funext j; dsimp only [sN]; exact Int.toNat_of_nonneg (abs_nonneg _)
    have hflip_norm : ‖∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ G y s‖ =
        ‖∑ y ∈ Ico (-off) ((Y : ℤ) - off), cubeProdZ G y sN‖ := by
      have hrew : ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ G y s =
          conjPow ((Finset.univ.filter (fun j : Fin q => s j < 0)).card)
            (∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ G (y - off) sN) := by
        have hconj_sum : ∀ (k : ℕ) (S : Finset ℤ) (f : ℤ → ℂ),
            conjPow k (∑ y ∈ S, f y) = ∑ y ∈ S, conjPow k (f y) := by
          intro k S f; unfold conjPow; split_ifs; rfl; exact map_sum (starRingEnd ℂ) f S
        rw [hconj_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hsN_eq]; exact cubeProdZ_sign_flip G y s
      rw [hrew, norm_conjPow]
      congr 1
      refine Finset.sum_bij (fun y _ => y - off)
        (fun y hy => by simp only [mem_Ico] at hy ⊢; omega)
        (fun _ _ _ _ h => by omega)
        (fun z hz => ⟨z + off, by simp only [mem_Ico] at hz ⊢; omega, by omega⟩)
        (fun _ _ => rfl)
    have hshift_diff : ‖∑ y ∈ Ico (-off) ((Y : ℤ) - off), cubeProdZ G y sN -
        ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ G y sN‖ ≤ 2 * (q : ℝ) * (J : ℝ) := by
      -- Symmetric difference of `Ico (-off) (Y - off)` and `Ico 0 Y` has size `≤ 2 * off ≤ 2 * q * J`.
      set S1 := Ico (-off) ((Y : ℤ) - off)
      set S2 := Ico (0 : ℤ) (Y : ℤ)
      have hsd : ∑ y ∈ S1, cubeProdZ G y sN - ∑ y ∈ S2, cubeProdZ G y sN =
          ∑ y ∈ S1 \ S2, cubeProdZ G y sN - ∑ y ∈ S2 \ S1, cubeProdZ G y sN := by
        have h1 := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S1) (s₂ := S2))
          (f := fun y => cubeProdZ G y sN)
        have h2 := Finset.sum_sdiff (Finset.inter_subset_right (s₁ := S1) (s₂ := S2))
          (f := fun y => cubeProdZ G y sN)
        have hs1 : S1 \ (S1 ∩ S2) = S1 \ S2 := by ext x; simp
        have hs2 : S2 \ (S1 ∩ S2) = S2 \ S1 := by ext x; simp
        rw [hs1] at h1; rw [hs2] at h2
        linear_combination h1.symm - h2.symm
      rw [hsd]
      have h1_sub : S1 \ S2 ⊆ Ico (-off) 0 := by
        intro y hy; simp only [S1, S2, mem_sdiff, mem_Ico] at hy ⊢; omega
      have h2_sub : S2 \ S1 ⊆ Ico ((Y : ℤ) - off) (Y : ℤ) := by
        intro y hy; simp only [S1, S2, mem_sdiff, mem_Ico] at hy ⊢; omega
      have hc1 : (S1 \ S2).card ≤ off.toNat := by
        simpa [Int.card_Ico] using Finset.card_le_card h1_sub
      have hc2 : (S2 \ S1).card ≤ off.toNat := by
        simpa [Int.card_Ico] using Finset.card_le_card h2_sub
      have hoff_nat : (off.toNat : ℝ) ≤ (q : ℝ) * (J : ℝ) := by
        have : (off.toNat : ℤ) ≤ (q : ℤ) * (J : ℤ) := by omega
        exact_mod_cast this
      calc ‖∑ y ∈ S1 \ S2, cubeProdZ G y sN - ∑ y ∈ S2 \ S1, cubeProdZ G y sN‖
          ≤ ‖∑ y ∈ S1 \ S2, cubeProdZ G y sN‖ + ‖∑ y ∈ S2 \ S1, cubeProdZ G y sN‖ := norm_sub_le _ _
        _ ≤ ((S1 \ S2).card : ℝ) + ((S2 \ S1).card : ℝ) := by
            refine add_le_add ((norm_sum_le _ _).trans ?_) ((norm_sum_le _ _).trans ?_)
            · simp [hGnorm]
            · simp [hGnorm]
        _ ≤ (off.toNat : ℝ) + (off.toNat : ℝ) := add_le_add (by exact_mod_cast hc1) (by exact_mod_cast hc2)
        _ ≤ 2 * (q : ℝ) * (J : ℝ) := by linarith
    have hIco_range : ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ G y sN =
        ∑ y ∈ range Y, cubeProdZ G (y : ℤ) sN := by
      refine Finset.sum_bij (fun y _ => y.toNat)
        (fun y hy => mem_range.2 (by simp only [mem_Ico] at hy; omega))
        (fun y₁ hy₁ y₂ hy₂ h => by simp only [mem_Ico] at hy₁ hy₂; omega)
        (fun n hn => ⟨(n : ℤ), mem_Ico.2 ⟨by omega, by exact_mod_cast mem_range.1 hn⟩, by simp⟩)
        (fun y hy => by simp only [mem_Ico] at hy; rw [Int.toNat_of_nonneg hy.1])
    have htot : ‖∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖ ≤
        ‖∑ y ∈ range Y, cubeProdZ G (y : ℤ) sN‖ + 6 * (q : ℝ) * (J : ℝ) := by
      calc ‖∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖
          ≤ ‖∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ G y s‖ +
            ‖∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s - ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ G y s‖ := by
              have h := norm_add_le (∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ G y s)
                (∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s - ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ G y s)
              simpa using h
        _ ≤ ‖∑ y ∈ Ico (-off) ((Y : ℤ) - off), cubeProdZ G y sN‖ + 4 * (q : ℝ) * (J : ℝ) := by
              rw [hflip_norm]; linarith
        _ ≤ (‖∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ G y sN‖ +
              ‖∑ y ∈ Ico (-off) ((Y : ℤ) - off), cubeProdZ G y sN -
                ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ G y sN‖) + 4 * (q : ℝ) * (J : ℝ) := by
              have h := norm_add_le (∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ G y sN)
                (∑ y ∈ Ico (-off) ((Y : ℤ) - off), cubeProdZ G y sN -
                  ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ G y sN)
              have : (∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ G y sN) +
                (∑ y ∈ Ico (-off) ((Y : ℤ) - off), cubeProdZ G y sN -
                  ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ G y sN) =
                ∑ y ∈ Ico (-off) ((Y : ℤ) - off), cubeProdZ G y sN := by ring
              rw [this] at h; linarith
        _ ≤ ‖∑ y ∈ range Y, cubeProdZ G (y : ℤ) sN‖ + 6 * (q : ℝ) * (J : ℝ) := by
              rw [hIco_range] at hshift_diff ⊢; linarith
    rw [norm_mul, norm_inv, Complex.norm_natCast, norm_mul, norm_inv, Complex.norm_natCast,
      inv_mul_eq_div, inv_mul_eq_div, ← add_div]
    exact div_le_div_of_nonneg_right htot hYpos.le
  -- Step 2: Bound `fejerWeight J (s j) ≤ (J : ℝ)⁻¹` and collapse `Ioo (-J) J` to `range J` (fiber ≤ 2^q).
  unfold locCube
  have hfw_nonneg : ∀ s : ℤ, 0 ≤ fejerWeight J s := by
    intro s; unfold fejerWeight; split_ifs with h
    · have : (|s| : ℝ) < (J : ℝ) := by exact_mod_cast h
      exact div_nonneg (by linarith) (by positivity)
    · exact le_rfl
  have hfw_le : ∀ s : ℤ, fejerWeight J s ≤ (J : ℝ)⁻¹ := by
    intro s; unfold fejerWeight; split_ifs with h
    · have h0 : (0 : ℝ) ≤ (|s| : ℝ) := by positivity
      calc ((J : ℝ) - (|s| : ℝ)) / (J : ℝ) ^ 2
          ≤ (J : ℝ) / (J : ℝ) ^ 2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = (J : ℝ)⁻¹ := by field_simp [hJpos.ne']
    · positivity
  have hprod_fw_le : ∀ s : Fin q → ℤ, ∏ j : Fin q, fejerWeight J (s j) ≤ ((J : ℝ) ^ q)⁻¹ := by
    intro s
    calc ∏ j : Fin q, fejerWeight J (s j)
        ≤ ∏ _j : Fin q, (J : ℝ)⁻¹ := hprod_le_R Finset.univ _ _ (fun j _ => hfw_nonneg (s j)) (fun j _ => hfw_le (s j))
      _ = ((J : ℝ) ^ q)⁻¹ := by simp
  have hstep1 :
      ∑ s ∈ Fintype.piFinset (fun _ : Fin q => Ioo (-(J : ℤ)) J),
        (∏ j : Fin q, fejerWeight J (s j)) * ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖ ≤
      ∑ s ∈ Fintype.piFinset (fun _ : Fin q => Ioo (-(J : ℤ)) J),
        (((J : ℝ) ^ q)⁻¹ *
          (‖((Y : ℂ)⁻¹) * ∑ y ∈ range Y, cubeProdZ G (y : ℤ) (fun j => ((|s j|).toNat : ℤ))‖ +
            6 * (q : ℝ) * (J : ℝ) / (Y : ℝ))) := by
    refine Finset.sum_le_sum fun s hs => ?_
    have hprod0 : 0 ≤ ∏ j : Fin q, fejerWeight J (s j) := Finset.prod_nonneg fun j _ => hfw_nonneg (s j)
    calc (∏ j : Fin q, fejerWeight J (s j)) * ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖
        ≤ (∏ j : Fin q, fejerWeight J (s j)) *
          (‖((Y : ℂ)⁻¹) * ∑ y ∈ range Y, cubeProdZ G (y : ℤ) (fun j => ((|s j|).toNat : ℤ))‖ +
            6 * (q : ℝ) * (J : ℝ) / (Y : ℝ)) := mul_le_mul_of_nonneg_left (hpt s hs) hprod0
      _ ≤ ((J : ℝ) ^ q)⁻¹ *
          (‖((Y : ℂ)⁻¹) * ∑ y ∈ range Y, cubeProdZ G (y : ℤ) (fun j => ((|s j|).toNat : ℤ))‖ +
            6 * (q : ℝ) * (J : ℝ) / (Y : ℝ)) :=
          mul_le_mul_of_nonneg_right (hprod_fw_le s) (by positivity)
  refine hstep1.trans ?_
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Group `s ∈ piFinset (Ioo (-J) J)` by `φ s = fun j => (|s j|).toNat ∈ piFinset (range J)`.
  set S_all := Fintype.piFinset (fun _ : Fin q => Ioo (-(J : ℤ)) J)
  set T_all := Fintype.piFinset (fun _ : Fin q => range J)
  let φ : (Fin q → ℤ) → (Fin q → ℕ) := fun s j => (|s j|).toNat
  have hφ_maps : ∀ s ∈ S_all, φ s ∈ T_all := by
    intro s hs; rw [Fintype.mem_piFinset] at hs ⊢; intro j
    rw [mem_range]; have hj := abs_lt.2 (mem_Ioo.1 (hs j)); dsimp only [φ]; omega
  have hfiber_le : ∀ t ∈ T_all, (S_all.filter (fun s => φ s = t)).card ≤ 2 ^ q := by
    intro t _
    have hsub : S_all.filter (fun s => φ s = t) ⊆
        Fintype.piFinset (fun j : Fin q => ({(t j : ℤ), -((t j : ℤ))} : Finset ℤ)) := by
      intro s hs
      rw [mem_filter] at hs
      rw [Fintype.mem_piFinset]; intro j
      have htj : (|s j|).toNat = t j := congr_fun hs.2 j
      have h0 : 0 ≤ |s j| := abs_nonneg _
      have habs : |s j| = (t j : ℤ) := by omega
      rcases eq_or_eq_neg_of_abs_eq habs with h1 | h2
      · simp [h1]
      · simp [h2]
    refine (Finset.card_le_card hsub).trans ?_
    rw [Fintype.card_piFinset]
    calc ∏ j : Fin q, ({(t j : ℤ), -((t j : ℤ))} : Finset ℤ).card
        ≤ ∏ _j : Fin q, 2 := Finset.prod_le_prod' (fun j _ => Finset.card_le_two)
      _ = 2 ^ q := by simp
  have hsum_collapse :
      ∑ s ∈ S_all, ‖((Y : ℂ)⁻¹) * ∑ y ∈ range Y, cubeProdZ G (y : ℤ) (fun j => (φ s j : ℤ))‖ ≤
      ((2 : ℝ) ^ q) *
        ∑ t ∈ T_all, ‖((Y : ℂ)⁻¹) * ∑ y ∈ range Y, cubeProdZ G (y : ℤ) (fun j => (t j : ℤ))‖ := by
    rw [← Finset.sum_fiberwise_of_maps_to hφ_maps]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have hcongr : ∑ s ∈ S_all.filter (fun s => φ s = t),
        ‖((Y : ℂ)⁻¹) * ∑ y ∈ range Y, cubeProdZ G (y : ℤ) (fun j => (φ s j : ℤ))‖ =
        ((S_all.filter (fun s => φ s = t)).card : ℝ) *
          ‖((Y : ℂ)⁻¹) * ∑ y ∈ range Y, cubeProdZ G (y : ℤ) (fun j => (t j : ℤ))‖ := by
      rw [Finset.sum_congr rfl (fun s hs => by rw [(mem_filter.1 hs).2]), Finset.sum_const, nsmul_eq_mul]
    rw [hcongr]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber_le t ht) (norm_nonneg _)
  have hcard_Sall : (S_all.card : ℝ) ≤ ((2 : ℝ) * (J : ℝ)) ^ q := by
    have hc : S_all.card = (2 * J - 1) ^ q := by
      simp only [S_all, Fintype.card_piFinset, Int.card_Ioo, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      congr 1; omega
    rw [hc]
    have hle : (2 * J - 1 : ℕ) ≤ 2 * J := Nat.sub_le _ _
    have hleR : ((2 * J - 1 : ℕ) : ℝ) ≤ 2 * (J : ℝ) := by exact_mod_cast hle
    exact_mod_cast pow_le_pow_left₀ (by positivity) hleR q
  have hterm1 :
      ((J : ℝ) ^ q)⁻¹ * ∑ s ∈ S_all,
        ‖((Y : ℂ)⁻¹) * ∑ y ∈ range Y, cubeProdZ G (y : ℤ) (fun j => (φ s j : ℤ))‖ ≤
      ((2 : ℝ) ^ q) * (((J : ℝ) ^ q)⁻¹ *
        ∑ t ∈ T_all, ‖((Y : ℂ)⁻¹) * ∑ y ∈ range Y, cubeProdZ G (y : ℤ) (fun j => (t j : ℤ))‖) := by
    calc ((J : ℝ) ^ q)⁻¹ * ∑ s ∈ S_all,
          ‖((Y : ℂ)⁻¹) * ∑ y ∈ range Y, cubeProdZ G (y : ℤ) (fun j => (φ s j : ℤ))‖
        ≤ ((J : ℝ) ^ q)⁻¹ * (((2 : ℝ) ^ q) *
          ∑ t ∈ T_all, ‖((Y : ℂ)⁻¹) * ∑ y ∈ range Y, cubeProdZ G (y : ℤ) (fun j => (t j : ℤ))‖) :=
          mul_le_mul_of_nonneg_left hsum_collapse (by positivity)
      _ = ((2 : ℝ) ^ q) * (((J : ℝ) ^ q)⁻¹ *
          ∑ t ∈ T_all, ‖((Y : ℂ)⁻¹) * ∑ y ∈ range Y, cubeProdZ G (y : ℤ) (fun j => (t j : ℤ))‖) := by ring
  have hterm2 :
      ((J : ℝ) ^ q)⁻¹ * ∑ _s ∈ S_all, (6 * (q : ℝ) * (J : ℝ) / (Y : ℝ)) ≤
      ((2 : ℝ) ^ q) * (6 * (q : ℝ) * (J : ℝ) / (Y : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc ((J : ℝ) ^ q)⁻¹ * (S_all.card : ℝ)
        ≤ ((J : ℝ) ^ q)⁻¹ * ((2 : ℝ) * (J : ℝ)) ^ q := mul_le_mul_of_nonneg_left hcard_Sall (by positivity)
      _ = (2 : ℝ) ^ q := by rw [mul_pow]; field_simp [hJpos.ne']
  exact add_le_add hterm1 hterm2

set_option maxHeartbeats 800000 in
/-- **Main Theorem (`pureSingleCube_deg_one`)**:
Unconditional proof of `PureSingleCube b P γ q u₀ c₁` for ALL bases `b ≥ 2`, ALL frequencies
`γ : ℝ` with `(b - 1)γ ∉ ℤ`, ALL cube dimensions `q ≥ 1`, and ALL linear polynomials `P : ℤ[X]`
with `P.natDegree = 1` and `0 < P.leadingCoeff` (zero `sorry`, standard axioms only). -/
theorem pureSingleCube_deg_one (b : ℕ) (hb : 2 ≤ b) (γ : ℝ)
    (hγ : ∀ z : ℤ, ((b : ℝ) - 1) * γ ≠ z) (q : ℕ) (hq : 1 ≤ q) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ P : ℤ[X], P.natDegree = 1 → 0 < P.leadingCoeff →
        PureSingleCube b P γ q u₀ c₁ := by
  -- Smooth strictly positive contraction base `η' = (1 + avgBlockEta b q γ) / 2 ∈ (0, 1)`.
  set η := avgBlockEta b q γ
  have hη_nonneg : 0 ≤ η := avgBlockEta_nonneg b q hb γ
  have hη_lt_one : η < 1 := avgBlockEta_lt_one b q hb hq γ hγ
  set η' : ℝ := (1 + η) / 2
  have hη'_pos : 0 < η' := by dsimp only [η']; linarith
  have hη'_lt_one : η' < 1 := by dsimp only [η']; linarith
  have hη_le_η' : η ≤ η' := by dsimp only [η']; linarith
  have hlog_b_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlog_η'_neg : Real.log η' < 0 := Real.log_neg hη'_pos hη'_lt_one
  set α : ℝ := (-Real.log η') / (24 * (q : ℝ) * Real.log (b : ℝ))
  have hα_pos : 0 < α := div_pos (by linarith) (by positivity)
  set u₀ : ℝ := 1 / (16 * (b : ℝ))
  have hu₀_pos : 0 < u₀ := by positivity
  set c₁ : ℝ := min (1 / 16 : ℝ) (α / 2)
  have hc₁_pos : 0 < c₁ := lt_min (by norm_num) (by linarith)
  have hc₁_le_16 : c₁ ≤ 1 / 16 := min_le_left _ _
  have hc₁_le_α : c₁ ≤ α := (min_le_right _ _).trans (by linarith)
  refine ⟨u₀, hu₀_pos, c₁, hc₁_pos, ?_⟩
  intro P hdeg hlc
  -- Linear form `P.eval x = c1P * x + c0P` with `1 ≤ c1P`.
  set c1P : ℕ := P.leadingCoeff.toNat
  have hc1P_pos : 1 ≤ c1P := by dsimp only [c1P]; omega
  have hc1P_cast : (c1P : ℤ) = P.leadingCoeff := Int.toNat_of_nonneg hlc.le
  set c0P : ℤ := P.coeff 0
  have hP_eval : ∀ x : ℤ, P.eval x = (c1P : ℤ) * x + c0P := by
    intro x
    have hP_eq : P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) :=
      Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le hdeg.le)
    have hcoeff1 : P.coeff 1 = P.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hdeg]
    conv_lhs => rw [hP_eq]
    simp [hcoeff1, hc1P_cast, c0P]
  -- Explicit constant `C₁` and threshold `X₁` (depending on `b, q, γ, P`).
  set C₁ : ℝ := ((2 : ℝ) ^ q) *
    (η'⁻¹ + 2 * (((q : ℝ) * (c1P : ℝ) + 1) * ((b ^ (3 * q) : ℕ) : ℝ)) +
      (c1P : ℝ) ^ b + 6 * (q : ℝ) * (c1P : ℝ) ^ b)
  set X₁ : ℕ := max (c0P.natAbs + 1) (max (c1P ^ (2 * b) + 2) (b ^ (24 * q) + 2))
  refine ⟨C₁, X₁, ?_⟩
  intro X hX k hk hk_le a a' ha haa' ha' hY_gt
  set Y : ℕ := a' - a
  have hY_pos : 1 ≤ Y := by omega
  have hX_ge2 : 2 ≤ X := by
    have : c1P ^ (2 * b) + 2 ≤ X₁ := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hX_posR : (0 : ℝ) < (X : ℝ) := by positivity
  have hX_ge1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  -- Multiplier `m = c1P * k ≥ 1` and its factorization `m = m₀ * m₁`, `b^r = m₀ * q₀`.
  set m : ℕ := c1P * k
  have hm_pos : 1 ≤ m := Nat.mul_pos hc1P_pos hk
  rcases multiplier_decomp b hb m hm_pos with
    ⟨r, m₀, q₀, m₁, hm₀, hq₀, hm₁, hm_eq, hpow_eq, hcop, h2r⟩
  -- Scale `T₁ = ⌊log X / (24 q log b)⌋`, `T₂ = T₁`, `J = q₀ * b^(3 q T₁)`.
  set T₁ : ℕ := Nat.floor (Real.log (X : ℝ) / (24 * (q : ℝ) * Real.log (b : ℝ)))
  set L₁ : ℕ := 3 * q * T₁
  set J : ℕ := q₀ * b ^ L₁
  have hJ_pos : 1 ≤ J := Nat.mul_pos hq₀ (pow_pos (by omega) L₁)
  -- Key real bounds on `b^L₁`, `q₀`, `m₁`, `J`, `P_Y`.
  have hT1_le : (T₁ : ℝ) ≤ Real.log (X : ℝ) / (24 * (q : ℝ) * Real.log (b : ℝ)) :=
    Nat.floor_le (by positivity)
  have hT1_gt : Real.log (X : ℝ) / (24 * (q : ℝ) * Real.log (b : ℝ)) - 1 < (T₁ : ℝ) := by
    have := Nat.lt_floor_add_one (Real.log (X : ℝ) / (24 * (q : ℝ) * Real.log (b : ℝ)))
    linarith
  have hbL1_le : ((b ^ L₁ : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) := by
    have hlog_le : (L₁ : ℝ) * Real.log (b : ℝ) ≤ (1 / 8 : ℝ) * Real.log (X : ℝ) := by
      have hL1R : (L₁ : ℝ) = 3 * (q : ℝ) * (T₁ : ℝ) := by dsimp only [L₁]; push_cast; ring
      rw [hL1R]
      have h1 : (T₁ : ℝ) * (24 * (q : ℝ) * Real.log (b : ℝ)) ≤ Real.log (X : ℝ) :=
        (le_div_iff₀ (by positivity)).1 hT1_le
      linarith
    have hexp := Real.exp_le_exp.2 hlog_le
    rw [mul_comm (1 / 8 : ℝ), ← Real.rpow_def_of_pos hX_posR] at hexp
    have hlhs : Real.exp ((L₁ : ℝ) * Real.log (b : ℝ)) = ((b ^ L₁ : ℕ) : ℝ) := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (b : ℝ)),
        Real.rpow_natCast, Nat.cast_pow]
    rwa [hlhs] at hexp
  have hbL1_ge : (X : ℝ) ^ (1 / 8 : ℝ) / ((b ^ (3 * q) : ℕ) : ℝ) ≤ ((b ^ L₁ : ℕ) : ℝ) := by
    have hlog_ge : (1 / 8 : ℝ) * Real.log (X : ℝ) - (3 * (q : ℝ)) * Real.log (b : ℝ) ≤
        (L₁ : ℝ) * Real.log (b : ℝ) := by
      have hL1R : (L₁ : ℝ) = 3 * (q : ℝ) * (T₁ : ℝ) := by dsimp only [L₁]; push_cast; ring
      rw [hL1R]
      have h1 : Real.log (X : ℝ) - 24 * (q : ℝ) * Real.log (b : ℝ) <
          (T₁ : ℝ) * (24 * (q : ℝ) * Real.log (b : ℝ)) := by
        have hpos24 : (0 : ℝ) < 24 * (q : ℝ) * Real.log (b : ℝ) := by positivity
        have := mul_lt_mul_of_pos_right hT1_gt hpos24
        rw [sub_mul, div_mul_cancel₀ _ hpos24.ne', one_mul] at this
        exact this
      linarith
    have hexp := Real.exp_le_exp.2 hlog_ge
    rw [Real.exp_sub, mul_comm (1 / 8 : ℝ), ← Real.rpow_def_of_pos hX_posR] at hexp
    have h1 : Real.exp ((L₁ : ℝ) * Real.log (b : ℝ)) = ((b ^ L₁ : ℕ) : ℝ) := by
      rw [mul_comm, ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (b : ℝ)),
        Real.rpow_natCast, Nat.cast_pow]
    have h2 : Real.exp ((3 * (q : ℝ)) * Real.log (b : ℝ)) = ((b ^ (3 * q) : ℕ) : ℝ) := by
      have h3q : (3 * (q : ℝ)) = ((3 * q : ℕ) : ℝ) := by push_cast; rfl
      rw [h3q, mul_comm, ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (b : ℝ)),
        Real.rpow_natCast, Nat.cast_pow]
    rwa [h1, h2] at hexp
  have hm_le : (m : ℝ) ≤ (c1P : ℝ) * (X : ℝ) ^ (1 / 16 : ℝ) := by
    have hu0_le : u₀ ≤ 1 / 16 := by
      dsimp only [u₀]
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    calc (m : ℝ) = (c1P : ℝ) * (k : ℝ) := by dsimp only [m]; push_cast; rfl
      _ ≤ (c1P : ℝ) * (X : ℝ) ^ u₀ := mul_le_mul_of_nonneg_left hk_le (by positivity)
      _ ≤ (c1P : ℝ) * (X : ℝ) ^ (1 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1R hu0_le) (by positivity)
  have hm1_le : (m₁ : ℝ) ≤ (c1P : ℝ) * (X : ℝ) ^ (1 / 16 : ℝ) := by
    have hle : m₁ ≤ m := by rw [hm_eq]; exact Nat.le_mul_of_pos_left m₁ hm₀
    exact (by exact_mod_cast hle : (m₁ : ℝ) ≤ (m : ℝ)).trans hm_le
  have hq0_le : (q₀ : ℝ) ≤ (c1P : ℝ) ^ b * (X : ℝ) ^ (1 / 16 : ℝ) := by
    have hq0_br : q₀ ≤ b ^ r := by rw [hpow_eq]; exact Nat.le_mul_of_pos_left q₀ hm₀
    have hbr_mb : b ^ r ≤ m ^ b := pow_le_pow_of_two_pow_le b r m h2r
    have hq0_mb : (q₀ : ℝ) ≤ (m : ℝ) ^ b := by exact_mod_cast hq0_br.trans hbr_mb
    have hkb : ((X : ℝ) ^ u₀) ^ b = (X : ℝ) ^ (1 / 16 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_posR.le]
      congr 1; dsimp only [u₀]; have hbne : (b : ℝ) ≠ 0 := by positivity
      field_simp [hbne]
    calc (q₀ : ℝ) ≤ (m : ℝ) ^ b := hq0_mb
      _ = ((c1P : ℝ) * (k : ℝ)) ^ b := by dsimp only [m]; push_cast; rfl
      _ ≤ ((c1P : ℝ) * (X : ℝ) ^ u₀) ^ b :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hk_le (by positivity)) b
      _ = (c1P : ℝ) ^ b * ((X : ℝ) ^ u₀) ^ b := mul_pow _ _ _
      _ = (c1P : ℝ) ^ b * (X : ℝ) ^ (1 / 16 : ℝ) := by rw [hkb]
  have hc1Pb_le : (c1P : ℝ) ^ b ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    have hX_c1P : (c1P : ℝ) ^ (2 * b) ≤ (X : ℝ) := by
      have : c1P ^ (2 * b) + 2 ≤ X₁ := (le_max_left _ _).trans (le_max_right _ _)
      exact_mod_cast (by omega : c1P ^ (2 * b) ≤ X)
    have hsq : ((c1P : ℝ) ^ b) ^ 2 ≤ ((X : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [← pow_mul, mul_comm b 2]
      calc (c1P : ℝ) ^ (2 * b) ≤ (X : ℝ) := hX_c1P
        _ = ((X : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hX_posR.le]; norm_num
    nlinarith [sq_nonneg ((X : ℝ) ^ (1 / 2 : ℝ) - (c1P : ℝ) ^ b),
      Real.rpow_nonneg hX_posR.le (1 / 2 : ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) c1P) b]
  have hJ_le_Y : J ≤ Y := by
    have hJR : (J : ℝ) < (Y : ℝ) := by
      calc (J : ℝ) = (q₀ : ℝ) * ((b ^ L₁ : ℕ) : ℝ) := by dsimp only [J]; push_cast; rfl
        _ ≤ ((c1P : ℝ) ^ b * (X : ℝ) ^ (1 / 16 : ℝ)) * (X : ℝ) ^ (1 / 8 : ℝ) :=
            mul_le_mul hq0_le hbL1_le (by positivity) (by positivity)
        _ ≤ ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 16 : ℝ)) * (X : ℝ) ^ (1 / 8 : ℝ) := by
            gcongr
        _ = (X : ℝ) ^ ((1 / 2 : ℝ) + (1 / 16 : ℝ) + (1 / 8 : ℝ)) := by
            rw [← Real.rpow_add hX_posR, ← Real.rpow_add hX_posR]
        _ ≤ (X : ℝ) ^ (1 - c₁) := Real.rpow_le_rpow_of_exponent_le hX_ge1R (by linarith)
        _ < (Y : ℝ) := hY_gt
    exact_mod_cast hJR.le
  refine ⟨J, hJ_pos, hJ_le_Y, ?_⟩
  -- Positive constant shift `N₀ = c1P * k * a + c0P ≥ 1`.
  have hN0_pos : 0 ≤ (m : ℤ) * (a : ℤ) + c0P := by
    have hc0_le : c0P.natAbs + 1 ≤ X := le_trans (le_max_left _ _) hX
    have hma : (X : ℤ) ≤ (m : ℤ) * (a : ℤ) := by
      have : X ≤ m * a := calc X ≤ a := ha
        _ = 1 * a := (one_mul a).symm
        _ ≤ m * a := Nat.mul_le_mul_right a hm_pos
      exact_mod_cast this
    have hc0_ge : -(c0P.natAbs : ℤ) ≤ c0P := neg_le_of_abs_le (by simp)
    omega
  set N₀ : ℕ := ((m : ℤ) * (a : ℤ) + c0P).toNat
  have hN0_cast : (N₀ : ℤ) = (m : ℤ) * (a : ℤ) + c0P := Int.toNat_of_nonneg hN0_pos
  -- Express `win (fun x => e(γ * sb b (P.eval (k * x)))) a Y` in terms of `G(u) = e(γ * sb b (m * u + N₀))`.
  let G : ℤ → ℂ := fun u => e (γ * (sb b ((m : ℤ) * u + (N₀ : ℤ)) : ℝ))
  have hwin_eq : win (fun x => e (γ * (sb b (P.eval ((k * x : ℕ) : ℤ)) : ℝ))) a Y =
      win (fun x => G ((x : ℤ) - (a : ℤ))) a Y := by
    funext y; unfold win; split_ifs with hy
    · dsimp only [G]; congr 3
      rw [hP_eval, hN0_cast]; dsimp only [m]; push_cast; ring
    · rfl
  rw [hwin_eq]
  -- Apply `locCube_win_le_nonneg_avg` + `linear_interval_cube_bound` + `avg_goodBlockCount_linear`!
  have hred := locCube_win_le_nonneg_avg q Y J a hq hY_pos hJ_pos G (fun u => norm_e _)
  refine hred.trans ?_
  have havg_bound :
      (((J : ℝ) ^ q)⁻¹) *
        ∑ s ∈ Fintype.piFinset (fun _ : Fin q => range J),
          ‖((Y : ℂ)⁻¹) * ∑ y ∈ range Y, cubeProdZ G (y : ℤ) (fun j => (s j : ℤ))‖ ≤
        η ^ T₁ +
          2 * ((q * m₁ * b ^ L₁ + 1 : ℕ) : ℝ) / ((b ^ (3 * q * (T₁ + T₁)) : ℕ) : ℝ) +
          ((q₀ * b ^ (3 * q * (T₁ + T₁)) : ℕ) : ℝ) / (Y : ℝ) := by
    have hpt_s : ∀ s ∈ Fintype.piFinset (fun _ : Fin q => range J),
        ‖((Y : ℂ)⁻¹) * ∑ y ∈ range Y, cubeProdZ G (y : ℤ) (fun j => (s j : ℤ))‖ ≤
          (blockTheta b q γ) ^ (goodBlockCount b q T₁ (fun j => (m₀ * m₁ * s j) / b ^ r)) +
          (2 * ((q * m₁ * b ^ L₁ + 1 : ℕ) : ℝ) / ((b ^ (3 * q * (T₁ + T₁)) : ℕ) : ℝ) +
            ((q₀ * b ^ (3 * q * (T₁ + T₁)) : ℕ) : ℝ) / (Y : ℝ)) := by
      intro s hs
      rw [Fintype.mem_piFinset] at hs
      have hs_lt : ∀ j : Fin q, s j < q₀ * b ^ L₁ := fun j => mem_range.1 (hs j)
      have hbnd := linear_interval_cube_bound b q r m₀ q₀ m₁ T₁ T₁ N₀ Y hb hq hq₀ hY_pos hpow_eq hcop γ s hs_lt
      have hm_eq' : (m : ℤ) = ((m₀ * m₁ : ℕ) : ℤ) := by exact_mod_cast hm_eq
      dsimp only [G]; rw [hm_eq']; linarith
    have hsum_le := Finset.sum_le_sum hpt_s
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_le
    have hcard_J : (Fintype.piFinset (fun _ : Fin q => range J)).card = J ^ q := by
      simp [Fintype.card_piFinset]
    rw [hcard_J] at hsum_le
    have hJposR : (0 : ℝ) < (J : ℝ) ^ q := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hJposR.le)
    rw [mul_add] at hmul
    have hcancel : ((J : ℝ) ^ q)⁻¹ * (((J ^ q : ℕ) : ℝ) *
        (2 * ((q * m₁ * b ^ L₁ + 1 : ℕ) : ℝ) / ((b ^ (3 * q * (T₁ + T₁)) : ℕ) : ℝ) +
          ((q₀ * b ^ (3 * q * (T₁ + T₁)) : ℕ) : ℝ) / (Y : ℝ))) =
        2 * ((q * m₁ * b ^ L₁ + 1 : ℕ) : ℝ) / ((b ^ (3 * q * (T₁ + T₁)) : ℕ) : ℝ) +
          ((q₀ * b ^ (3 * q * (T₁ + T₁)) : ℕ) : ℝ) / (Y : ℝ) := by
      rw [Nat.cast_pow, inv_mul_cancel_left₀ hJposR.ne']
    rw [hcancel] at hmul
    have havg_eq := avg_goodBlockCount_linear b q r m₀ q₀ m₁ T₁ hb hq hq₀ hpow_eq hcop γ
    change (((J : ℝ) ^ q)⁻¹) * _ = η ^ T₁ at havg_eq
    rw [havg_eq] at hmul
    linarith
  -- Bound each of the 4 terms by `const * X^(-c₁)`.
  have hXc1_ge : (X : ℝ) ^ (-1 / 16 : ℝ) ≤ (X : ℝ) ^ (-c₁) :=
    Real.rpow_le_rpow_of_exponent_le hX_ge1R (by linarith)
  -- Term 1: `η^T₁ ≤ η'^T₁ ≤ η'⁻¹ * X^(-c₁)`
  have ht1 : η ^ T₁ ≤ η'⁻¹ * (X : ℝ) ^ (-c₁) := by
    have h1 : η ^ T₁ ≤ η' ^ T₁ := pow_le_pow_left₀ hη_nonneg hη_le_η' T₁
    have h2 : η' ^ T₁ ≤ η'⁻¹ * (X : ℝ) ^ (-α) := by
      have hlog : (T₁ : ℝ) * Real.log η' ≤ -Real.log η' + (-α) * Real.log (X : ℝ) := by
        have hmul := mul_lt_mul_of_neg_right hT1_gt hlog_η'_neg
        have hα_eq : (-α) * Real.log (X : ℝ) =
            Real.log (X : ℝ) / (24 * (q : ℝ) * Real.log (b : ℝ)) * Real.log η' := by
          dsimp only [α]; ring
        linarith
      have hexp := Real.exp_le_exp.2 hlog
      rw [Real.exp_add, Real.exp_neg, Real.exp_log hη'_pos,
        mul_comm (-α), ← Real.rpow_def_of_pos hX_posR] at hexp
      have hlhs : Real.exp ((T₁ : ℝ) * Real.log η') = η' ^ T₁ := by
        rw [mul_comm, ← Real.rpow_def_of_pos hη'_pos, Real.rpow_natCast]
      rwa [hlhs] at hexp
    have h3 : (X : ℝ) ^ (-α) ≤ (X : ℝ) ^ (-c₁) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1R (by linarith)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
  -- Term 2: `2 * (q * m₁ * b^L₁ + 1) / b^(2*L₁) ≤ 2 * (q * c1P + 1) * b^(3q) * X^(-c₁)`
  have ht2 : 2 * ((q * m₁ * b ^ L₁ + 1 : ℕ) : ℝ) / ((b ^ (3 * q * (T₁ + T₁)) : ℕ) : ℝ) ≤
      2 * (((q : ℝ) * (c1P : ℝ) + 1) * ((b ^ (3 * q) : ℕ) : ℝ)) * (X : ℝ) ^ (-c₁) := by
    have h2L : ((b ^ (3 * q * (T₁ + T₁)) : ℕ) : ℝ) = ((b ^ L₁ : ℕ) : ℝ) * ((b ^ L₁ : ℕ) : ℝ) := by
      exact_mod_cast (show b ^ (3 * q * (T₁ + T₁)) = b ^ L₁ * b ^ L₁ by
        dsimp only [L₁]; rw [← pow_add]; congr 1; ring)
    have hbL1_pos : (0 : ℝ) < ((b ^ L₁ : ℕ) : ℝ) := by positivity
    have hnum_le : ((q * m₁ * b ^ L₁ + 1 : ℕ) : ℝ) ≤ ((q : ℝ) * (m₁ : ℝ) + 1) * ((b ^ L₁ : ℕ) : ℝ) := by
      have h1le : (1 : ℝ) ≤ (b : ℝ) ^ L₁ := by exact_mod_cast Nat.one_le_pow L₁ b (by omega)
      push_cast; nlinarith
    have hqm1_le : (q : ℝ) * (m₁ : ℝ) + 1 ≤ ((q : ℝ) * (c1P : ℝ) + 1) * (X : ℝ) ^ (1 / 16 : ℝ) := by
      have hX16 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 16 : ℝ) := Real.one_le_rpow hX_ge1R (by norm_num)
      have hqm1_mul : (q : ℝ) * (m₁ : ℝ) ≤ (q : ℝ) * ((c1P : ℝ) * (X : ℝ) ^ (1 / 16 : ℝ)) :=
        mul_le_mul_of_nonneg_left hm1_le (Nat.cast_nonneg q)
      linarith
    have hinv_bL1 : ((b ^ L₁ : ℕ) : ℝ)⁻¹ ≤ ((b ^ (3 * q) : ℕ) : ℝ) * (X : ℝ) ^ (-1 / 8 : ℝ) := by
      have h1 := inv_anti₀ (by positivity : (0 : ℝ) < (X : ℝ) ^ (1 / 8 : ℝ) / ((b ^ (3 * q) : ℕ) : ℝ)) hbL1_ge
      rw [inv_div, div_eq_mul_inv, ← Real.rpow_neg hX_posR.le] at h1
      simpa [neg_div] using h1
    calc 2 * ((q * m₁ * b ^ L₁ + 1 : ℕ) : ℝ) / ((b ^ (3 * q * (T₁ + T₁)) : ℕ) : ℝ)
        ≤ 2 * (((q : ℝ) * (m₁ : ℝ) + 1) * ((b ^ L₁ : ℕ) : ℝ)) / (((b ^ L₁ : ℕ) : ℝ) * ((b ^ L₁ : ℕ) : ℝ)) := by
          rw [h2L]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_le (by norm_num)) (by positivity)
      _ = 2 * ((q : ℝ) * (m₁ : ℝ) + 1) * ((b ^ L₁ : ℕ) : ℝ)⁻¹ := by
          field_simp [hbL1_pos.ne']
      _ ≤ 2 * (((q : ℝ) * (c1P : ℝ) + 1) * (X : ℝ) ^ (1 / 16 : ℝ)) *
          (((b ^ (3 * q) : ℕ) : ℝ) * (X : ℝ) ^ (-1 / 8 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hqm1_le (by norm_num)) hinv_bL1 (by positivity) (by positivity)
      _ = 2 * (((q : ℝ) * (c1P : ℝ) + 1) * ((b ^ (3 * q) : ℕ) : ℝ)) *
          ((X : ℝ) ^ (1 / 16 : ℝ) * (X : ℝ) ^ (-1 / 8 : ℝ)) := by ring
      _ = 2 * (((q : ℝ) * (c1P : ℝ) + 1) * ((b ^ (3 * q) : ℕ) : ℝ)) * (X : ℝ) ^ (-1 / 16 : ℝ) := by
          rw [← Real.rpow_add hX_posR]; norm_num
      _ ≤ 2 * (((q : ℝ) * (c1P : ℝ) + 1) * ((b ^ (3 * q) : ℕ) : ℝ)) * (X : ℝ) ^ (-c₁) :=
          mul_le_mul_of_nonneg_left hXc1_ge (by positivity)
  -- Term 3: `q₀ * b^(2*L₁) / Y ≤ c1P^b * X^(-c₁)`
  have ht3 : ((q₀ * b ^ (3 * q * (T₁ + T₁)) : ℕ) : ℝ) / (Y : ℝ) ≤ (c1P : ℝ) ^ b * (X : ℝ) ^ (-c₁) := by
    have h2L : ((b ^ (3 * q * (T₁ + T₁)) : ℕ) : ℝ) = ((b ^ L₁ : ℕ) : ℝ) * ((b ^ L₁ : ℕ) : ℝ) := by
      exact_mod_cast (show b ^ (3 * q * (T₁ + T₁)) = b ^ L₁ * b ^ L₁ by
        dsimp only [L₁]; rw [← pow_add]; congr 1; ring)
    have hnum : ((q₀ * b ^ (3 * q * (T₁ + T₁)) : ℕ) : ℝ) ≤ (c1P : ℝ) ^ b * (X : ℝ) ^ (5 / 16 : ℝ) := by
      rw [Nat.cast_mul, h2L]
      have hsqL : ((b ^ L₁ : ℕ) : ℝ) * ((b ^ L₁ : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ) :=
        mul_le_mul hbL1_le hbL1_le (by positivity) (by positivity)
      calc (q₀ : ℝ) * (((b ^ L₁ : ℕ) : ℝ) * ((b ^ L₁ : ℕ) : ℝ))
          ≤ ((c1P : ℝ) ^ b * (X : ℝ) ^ (1 / 16 : ℝ)) * ((X : ℝ) ^ (1 / 8 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ)) :=
            mul_le_mul hq0_le hsqL (by positivity) (by positivity)
        _ = (c1P : ℝ) ^ b * ((X : ℝ) ^ (1 / 16 : ℝ) * ((X : ℝ) ^ (1 / 8 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ))) := by ring
        _ = (c1P : ℝ) ^ b * (X : ℝ) ^ (5 / 16 : ℝ) := by
            rw [← Real.rpow_add hX_posR, ← Real.rpow_add hX_posR]; norm_num
    have hY_inv : (Y : ℝ)⁻¹ ≤ (X : ℝ) ^ (c₁ - 1) := by
      have h1 := inv_anti₀ (Real.rpow_pos_of_pos hX_posR (1 - c₁)) hY_gt.le
      rwa [← Real.rpow_neg hX_posR.le, neg_sub] at h1
    have hexp3 : (X : ℝ) ^ ((5 / 16 : ℝ) + (c₁ - 1)) ≤ (X : ℝ) ^ (-c₁) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1R (by linarith)
    calc ((q₀ * b ^ (3 * q * (T₁ + T₁)) : ℕ) : ℝ) / (Y : ℝ)
        = ((q₀ * b ^ (3 * q * (T₁ + T₁)) : ℕ) : ℝ) * (Y : ℝ)⁻¹ := div_eq_mul_inv _ _
      _ ≤ ((c1P : ℝ) ^ b * (X : ℝ) ^ (5 / 16 : ℝ)) * (X : ℝ) ^ (c₁ - 1) :=
          mul_le_mul hnum hY_inv (by positivity) (by positivity)
      _ = (c1P : ℝ) ^ b * (X : ℝ) ^ ((5 / 16 : ℝ) + (c₁ - 1)) := by
          rw [mul_assoc, ← Real.rpow_add hX_posR]
      _ ≤ (c1P : ℝ) ^ b * (X : ℝ) ^ (-c₁) :=
          mul_le_mul_of_nonneg_left hexp3 (by positivity)
  -- Term 4: `6 * q * J / Y ≤ 6 * q * c1P^b * X^(-c₁)`
  have ht4 : 6 * (q : ℝ) * (J : ℝ) / (Y : ℝ) ≤ 6 * (q : ℝ) * (c1P : ℝ) ^ b * (X : ℝ) ^ (-c₁) := by
    have hJ_ub : (J : ℝ) ≤ (c1P : ℝ) ^ b * (X : ℝ) ^ (3 / 16 : ℝ) := by
      calc (J : ℝ) = (q₀ : ℝ) * ((b ^ L₁ : ℕ) : ℝ) := by dsimp only [J]; push_cast; rfl
        _ ≤ ((c1P : ℝ) ^ b * (X : ℝ) ^ (1 / 16 : ℝ)) * (X : ℝ) ^ (1 / 8 : ℝ) :=
            mul_le_mul hq0_le hbL1_le (by positivity) (by positivity)
        _ = (c1P : ℝ) ^ b * (X : ℝ) ^ (3 / 16 : ℝ) := by
            rw [mul_assoc, ← Real.rpow_add hX_posR]; norm_num
    have hY_inv : (Y : ℝ)⁻¹ ≤ (X : ℝ) ^ (c₁ - 1) := by
      have h1 := inv_anti₀ (Real.rpow_pos_of_pos hX_posR (1 - c₁)) hY_gt.le
      rwa [← Real.rpow_neg hX_posR.le, neg_sub] at h1
    have hexp4 : (X : ℝ) ^ ((3 / 16 : ℝ) + (c₁ - 1)) ≤ (X : ℝ) ^ (-c₁) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1R (by linarith)
    calc 6 * (q : ℝ) * (J : ℝ) / (Y : ℝ)
        = 6 * (q : ℝ) * ((J : ℝ) * (Y : ℝ)⁻¹) := by ring
      _ ≤ 6 * (q : ℝ) * (((c1P : ℝ) ^ b * (X : ℝ) ^ (3 / 16 : ℝ)) * (X : ℝ) ^ (c₁ - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hJ_ub hY_inv (by positivity) (by positivity)) (by positivity)
      _ = 6 * (q : ℝ) * (c1P : ℝ) ^ b * (X : ℝ) ^ ((3 / 16 : ℝ) + (c₁ - 1)) := by
          rw [mul_assoc ((c1P : ℝ) ^ b), ← Real.rpow_add hX_posR]; ring
      _ ≤ 6 * (q : ℝ) * (c1P : ℝ) ^ b * (X : ℝ) ^ (-c₁) :=
          mul_le_mul_of_nonneg_left hexp4 (by positivity)
  -- Assemble all 4 terms!
  have h2q0 : (0 : ℝ) ≤ (2 : ℝ) ^ q := by positivity
  have hsum3 : η ^ T₁ +
      2 * ((q * m₁ * b ^ L₁ + 1 : ℕ) : ℝ) / ((b ^ (3 * q * (T₁ + T₁)) : ℕ) : ℝ) +
      ((q₀ * b ^ (3 * q * (T₁ + T₁)) : ℕ) : ℝ) / (Y : ℝ) ≤
      η'⁻¹ * (X : ℝ) ^ (-c₁) +
      2 * (((q : ℝ) * (c1P : ℝ) + 1) * ((b ^ (3 * q) : ℕ) : ℝ)) * (X : ℝ) ^ (-c₁) +
      (c1P : ℝ) ^ b * (X : ℝ) ^ (-c₁) :=
    add_le_add (add_le_add ht1 ht2) ht3
  calc ((2 : ℝ) ^ q) * ((((J : ℝ) ^ q)⁻¹) *
          ∑ s ∈ Fintype.piFinset (fun _ : Fin q => range J),
            ‖((Y : ℂ)⁻¹) * ∑ y ∈ range Y, cubeProdZ G (y : ℤ) (fun j => (s j : ℤ))‖) +
        ((2 : ℝ) ^ q) * (6 * (q : ℝ) * (J : ℝ) / (Y : ℝ))
      ≤ ((2 : ℝ) ^ q) * (η ^ T₁ +
          2 * ((q * m₁ * b ^ L₁ + 1 : ℕ) : ℝ) / ((b ^ (3 * q * (T₁ + T₁)) : ℕ) : ℝ) +
          ((q₀ * b ^ (3 * q * (T₁ + T₁)) : ℕ) : ℝ) / (Y : ℝ)) +
        ((2 : ℝ) ^ q) * (6 * (q : ℝ) * (J : ℝ) / (Y : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left havg_bound h2q0) le_rfl
    _ ≤ ((2 : ℝ) ^ q) * (η'⁻¹ * (X : ℝ) ^ (-c₁) +
          2 * (((q : ℝ) * (c1P : ℝ) + 1) * ((b ^ (3 * q) : ℕ) : ℝ)) * (X : ℝ) ^ (-c₁) +
          (c1P : ℝ) ^ b * (X : ℝ) ^ (-c₁)) +
        ((2 : ℝ) ^ q) * (6 * (q : ℝ) * (c1P : ℝ) ^ b * (X : ℝ) ^ (-c₁)) :=
          add_le_add (mul_le_mul_of_nonneg_left hsum3 h2q0) (mul_le_mul_of_nonneg_left ht4 h2q0)
    _ = C₁ * (X : ℝ) ^ (-c₁) := by dsimp only [C₁]; ring

/-! ### Stage 4: `PurePairCube` Resonant-Pair Elimination & Diophantine Non-Resonance Reduction -/

/-- Verbatim Q11762 `PurePairCube` definition (twist-free, long-interval, off-diagonal pair cube). -/
def PurePairCube (b : ℕ) (P : ℤ[X]) (γ : ℝ) (q : ℕ) (u c₂ : ℝ) : Prop :=
  ∃ C₂ : ℝ, ∃ X₂ : ℕ, ∀ X : ℕ, X₂ ≤ X → ∀ K : ℕ, (X : ℝ) ^ u ≤ K → K ≤ X →
    ∀ a a' : ℕ → ℕ → ℕ, (∀ k₁ k₂, X ≤ a k₁ k₂ ∧ a' k₁ k₂ ≤ 2 * X) →
      ∃ J : ℕ → ℕ → ℕ, (∀ k₁ k₂, a k₁ k₂ < a' k₁ k₂ → 1 ≤ J k₁ k₂ ∧ J k₁ k₂ ≤ a' k₁ k₂ - a k₁ k₂) ∧
        ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ (Ico K (2 * K)).filter (fun k₂ => k₂ ≠ k₁),
          (if (X : ℝ) ^ (1 - c₂) < ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) then
            locCube q (win (fun x => e (γ * (sb b (P.eval ((k₁ * x : ℕ) : ℤ)) : ℝ) -
                γ * (sb b (P.eval ((k₂ * x : ℕ) : ℤ)) : ℝ)))
              (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂)) (a' k₁ k₂ - a k₁ k₂) (J k₁ k₂)
          else 0)
          ≤ C₂ * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₂)

/-- Exact normalization of the 1D Fejér kernel: `∑_{s ∈ (-J, J)} fejerWeight J s = 1` for `J ≥ 1`. -/
lemma fejerWeight_sum_eq_one (J : ℕ) (hJ : 1 ≤ J) :
    ∑ s ∈ Ioo (-(J : ℤ)) (J : ℤ), fejerWeight J s = 1 := by
  have hJpos : (0 : ℝ) < (J : ℝ) := by positivity
  have hcongr : ∑ s ∈ Ioo (-(J : ℤ)) (J : ℤ), fejerWeight J s =
      ∑ s ∈ Ioo (-(J : ℤ)) (J : ℤ), (((J : ℝ) - (|s| : ℝ)) / (J : ℝ) ^ 2) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    unfold fejerWeight
    rw [if_pos (abs_lt.2 (mem_Ioo.1 hs))]
  rw [hcongr, ← Finset.sum_div]
  have hsum_num : ∑ s ∈ Ioo (-(J : ℤ)) (J : ℤ), ((J : ℝ) - (|s| : ℝ)) = (J : ℝ) ^ 2 := by
    -- Split `Ioo (-J) J` into `{0}`, `Ico 1 J`, and `Ioo (-J) 0`.
    have hsplit : Ioo (-(J : ℤ)) (J : ℤ) =
        insert (0 : ℤ) (Ico (1 : ℤ) (J : ℤ) ∪ Ioo (-(J : ℤ)) (0 : ℤ)) := by
      ext x; simp only [mem_Ioo, mem_insert, mem_union, mem_Ico]; omega
    have h0_not : (0 : ℤ) ∉ Ico (1 : ℤ) (J : ℤ) ∪ Ioo (-(J : ℤ)) (0 : ℤ) := by
      simp only [mem_union, mem_Ico, mem_Ioo]; omega
    have hdisj : Disjoint (Ico (1 : ℤ) (J : ℤ)) (Ioo (-(J : ℤ)) (0 : ℤ)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [mem_Ico, mem_Ioo] at hx1 hx2; omega
    rw [hsplit, Finset.sum_insert h0_not, Finset.sum_union hdisj]
    have hneg_eq : ∑ s ∈ Ioo (-(J : ℤ)) (0 : ℤ), ((J : ℝ) - (|s| : ℝ)) =
        ∑ s ∈ Ico (1 : ℤ) (J : ℤ), ((J : ℝ) - (|s| : ℝ)) := by
      refine Finset.sum_bij (fun s _ => -s)
        (fun s hs => by simp only [mem_Ioo, mem_Ico] at hs ⊢; omega)
        (fun _ _ _ _ h => by omega)
        (fun t ht => ⟨-t, by simp only [mem_Ico, mem_Ioo] at ht ⊢; omega, by omega⟩)
        (fun s _ => by push_cast; rw [abs_neg])
    rw [hneg_eq]
    have hpos_sum : ∑ s ∈ Ico (1 : ℤ) (J : ℤ), ((J : ℝ) - (|s| : ℝ)) =
        ∑ k ∈ Ico 1 J, (k : ℝ) := by
      refine Finset.sum_bij (fun s _ => (J - s.toNat : ℕ))
        (fun s hs => by simp only [mem_Ico] at hs ⊢; omega)
        (fun s₁ hs₁ s₂ hs₂ h => by simp only [mem_Ico] at hs₁ hs₂; omega)
        (fun k hk => by
          simp only [mem_Ico] at hk
          refine ⟨((J - k : ℕ) : ℤ), ?_, by omega⟩
          simp only [mem_Ico]; omega)
        (fun s hs => by
          simp only [mem_Ico] at hs
          have habs : |(s : ℝ)| = (s : ℝ) := abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ s))
          rw [habs]
          have hle : s.toNat ≤ J := by omega
          rw [Nat.cast_sub hle]
          have hs_eq : (s.toNat : ℝ) = (s : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
          rw [hs_eq])
    have hIco_range : ∑ k ∈ Ico 1 J, (k : ℝ) = ∑ k ∈ range J, (k : ℝ) := by
      have hsplitR : range J = insert 0 (Ico 1 J) := by
        ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
      rw [hsplitR, Finset.sum_insert (by simp), Nat.cast_zero, zero_add]
    rw [hpos_sum, hIco_range]
    have hgauss : 2 * ∑ k ∈ range J, (k : ℝ) = (J : ℝ) * ((J : ℝ) - 1) := by
      have hN : 2 * ∑ k ∈ range J, k = J * (J - 1) := by
        have := Finset.sum_range_id_mul_two J
        linarith
      have hNR : ((2 * ∑ k ∈ range J, k : ℕ) : ℝ) = ((J * (J - 1) : ℕ) : ℝ) := by exact_mod_cast hN
      push_cast at hNR
      rw [hNR, Nat.cast_sub hJ, Nat.cast_one]
    simp only [abs_zero, Int.cast_zero, sub_zero]
    linarith
  rw [hsum_num, div_self (by positivity)]

/-- Universal trivial bound `locCube r A Y J ≤ 1` whenever `‖A y‖ ≤ 1` everywhere. -/
theorem locCube_le_one (r Y J : ℕ) (hY : 1 ≤ Y) (hJ : 1 ≤ J)
    (A : ℤ → ℂ) (hA : ∀ y : ℤ, ‖A y‖ ≤ 1) :
    locCube r A Y J ≤ 1 := by
  have hYpos : (0 : ℝ) < (Y : ℝ) := by positivity
  have hJpos : (0 : ℝ) < (J : ℝ) := by positivity
  have hfw0 : ∀ s : ℤ, 0 ≤ fejerWeight J s := by
    intro s; unfold fejerWeight; split_ifs with h
    · have : (|s| : ℝ) < (J : ℝ) := by exact_mod_cast h
      exact div_nonneg (by linarith) (by positivity)
    · exact le_rfl
  have hprod_le_R : ∀ (S : Finset (Fin r → Bool)) (f : (Fin r → Bool) → ℝ),
      (∀ x ∈ S, 0 ≤ f x) → (∀ x ∈ S, f x ≤ 1) → ∏ x ∈ S, f x ≤ 1 := by
    intro S f hf hf1
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S' ha ih =>
      rw [Finset.prod_insert ha]
      have h1 := hf1 a (mem_insert_self a S')
      have h2 := ih (fun x hx => hf x (mem_insert_of_mem hx)) (fun x hx => hf1 x (mem_insert_of_mem hx))
      have h3 : 0 ≤ ∏ x ∈ S', f x := Finset.prod_nonneg fun x hx => hf x (mem_insert_of_mem hx)
      nlinarith
  have hcube_le : ∀ (y : ℤ) (s : Fin r → ℤ), ‖cubeProdZ A y s‖ ≤ 1 := by
    intro y s; unfold cubeProdZ; rw [norm_prod]
    exact hprod_le_R Finset.univ _ (fun _ _ => norm_nonneg _) fun ω _ => by rw [norm_conjPow]; exact hA _
  have havg_le : ∀ s : Fin r → ℤ, ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖ ≤ 1 := by
    intro s
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hYpos, mul_one]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun y _ => hcube_le y s).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Ico, sub_zero, Int.toNat_natCast]
  unfold locCube
  calc ∑ s ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
        (∏ j : Fin r, fejerWeight J (s j)) * ‖((Y : ℂ)⁻¹) * ∑ y ∈ Ico (0 : ℤ) Y, cubeProdZ A y s‖
      ≤ ∑ s ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
          (∏ j : Fin r, fejerWeight J (s j)) * 1 := by
        refine Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (havg_le s) (Finset.prod_nonneg fun j _ => hfw0 (s j))
    _ = ∑ s ∈ Fintype.piFinset (fun _ : Fin r => Ioo (-(J : ℤ)) J),
          ∏ j : Fin r, fejerWeight J (s j) := by simp
    _ = ∏ _j : Fin r, ∑ s ∈ Ioo (-(J : ℤ)) (J : ℤ), fejerWeight J s :=
        (Finset.prod_univ_sum (t := fun _ : Fin r => Ioo (-(J : ℤ)) (J : ℤ))
          (f := fun _ s => fejerWeight J s)).symm
    _ = 1 := by simp [fejerWeight_sum_eq_one J hJ]

/-- **Resonant Pair Count Bound (`resonantPairCount_le`)**:
The number of pairs `(k₁, k₂) ∈ [K, 2K) × [K, 2K)` with `k₁ / gcd(k₁, k₂) ≤ M` is at most
`4 * K * M * M`. -/
theorem resonantPairCount_le (K M : ℕ) (hK : 1 ≤ K) (hM : 1 ≤ M) :
    (((Ico K (2 * K)) ×ˢ (Ico K (2 * K))).filter (fun p => p.1 / Nat.gcd p.1 p.2 ≤ M)).card ≤
      4 * K * M * M := by
  set Res := ((Ico K (2 * K)) ×ˢ (Ico K (2 * K))).filter (fun p => p.1 / Nat.gcd p.1 p.2 ≤ M)
  set Target := (Ico 1 (M + 1)) ×ˢ ((Ico 1 (2 * M)) ×ˢ (Ico 1 (2 * K)))
  let φ : ℕ × ℕ → ℕ × (ℕ × ℕ) := fun p => (p.1 / Nat.gcd p.1 p.2, (p.2 / Nat.gcd p.1 p.2, Nat.gcd p.1 p.2))
  have hmaps : ∀ p ∈ Res, φ p ∈ Target := by
    intro ⟨k₁, k₂⟩ hp
    simp only [Res, mem_filter, Finset.mem_product, mem_Ico] at hp
    rcases hp with ⟨⟨⟨hk1_lo, hk1_hi⟩, ⟨hk2_lo, hk2_hi⟩⟩, hres⟩
    set g := Nat.gcd k₁ k₂
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left k₂ (by omega)
    have hg_dvd1 : g ∣ k₁ := Nat.gcd_dvd_left k₁ k₂
    have hg_dvd2 : g ∣ k₂ := Nat.gcd_dvd_right k₁ k₂
    have hg_le1 : g ≤ k₁ := Nat.le_of_dvd (by omega) hg_dvd1
    have hg_le2 : g ≤ k₂ := Nat.le_of_dvd (by omega) hg_dvd2
    have hp1_pos : 1 ≤ k₁ / g := Nat.div_pos hg_le1 hg_pos
    have hp2_pos : 1 ≤ k₂ / g := Nat.div_pos hg_le2 hg_pos
    have hp2_lt : k₂ / g < 2 * M := by
      have h1 : g * (k₁ / g) = k₁ := Nat.mul_div_cancel' hg_dvd1
      have h2 : g * (k₂ / g) = k₂ := Nat.mul_div_cancel' hg_dvd2
      have h3 : g * (k₂ / g) < g * (2 * (k₁ / g)) := by nlinarith
      have h4 : k₂ / g < 2 * (k₁ / g) := Nat.lt_of_mul_lt_mul_left h3
      omega
    simp only [Target, φ, Finset.mem_product, mem_Ico]
    exact ⟨⟨hp1_pos, Nat.lt_succ_of_le hres⟩, ⟨hp2_pos, hp2_lt⟩, ⟨hg_pos, lt_of_le_of_lt hg_le1 hk1_hi⟩⟩
  have hinj : Set.InjOn φ Res := by
    intro ⟨k₁, k₂⟩ _ ⟨k₁', k₂'⟩ _ heq
    simp only [φ, Prod.mk.injEq] at heq
    rcases heq with ⟨hp1, hp2, hg⟩
    have h1 : k₁ = Nat.gcd k₁ k₂ * (k₁ / Nat.gcd k₁ k₂) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k₁ k₂)).symm
    have h2 : k₂ = Nat.gcd k₁ k₂ * (k₂ / Nat.gcd k₁ k₂) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right k₁ k₂)).symm
    have h1' : k₁' = Nat.gcd k₁' k₂' * (k₁' / Nat.gcd k₁' k₂') := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k₁' k₂')).symm
    have h2' : k₂' = Nat.gcd k₁' k₂' * (k₂' / Nat.gcd k₁' k₂') := (Nat.mul_div_cancel' (Nat.gcd_dvd_right k₁' k₂')).symm
    exact Prod.ext (by rw [h1, h1', hp1, hg]) (by rw [h2, h2', hp2, hg])
  have hle : Res.card ≤ Target.card := Finset.card_le_card_of_injOn φ hmaps hinj
  refine hle.trans ?_
  simp only [Target, Finset.card_product, Nat.card_Ico]
  have h1 : M + 1 - 1 = M := by omega
  have h2 : 2 * M - 1 ≤ 2 * M := Nat.sub_le _ _
  have h3 : 2 * K - 1 ≤ 2 * K := Nat.sub_le _ _
  rw [h1]
  calc M * ((2 * M - 1) * (2 * K - 1))
      ≤ M * ((2 * M) * (2 * K)) := Nat.mul_le_mul_left M (Nat.mul_le_mul h2 h3)
    _ = 4 * K * M * M := by ring

/-- **Diophantine Non-Resonance (`nonresonant_pair_diophantine`)**:
If `k₁, k₂ ≥ 1` satisfy `M < k₁ / gcd(k₁, k₂)`, then no nonzero integer relation
`a * k₁ + c * k₂ = 0` holds with `|a|, |c| ≤ M`. -/
theorem nonresonant_pair_diophantine (k₁ k₂ M : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hnonres : M < k₁ / Nat.gcd k₁ k₂) (a c : ℤ)
    (hc : |c| ≤ (M : ℤ)) (hrel : a * (k₁ : ℤ) + c * (k₂ : ℤ) = 0) :
    a = 0 ∧ c = 0 := by
  set g := Nat.gcd k₁ k₂
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k₂ (by omega)
  set p₁ := k₁ / g
  set p₂ := k₂ / g
  have hcop : Nat.Coprime p₁ p₂ := Nat.coprime_div_gcd_div_gcd hg_pos
  have hk1_eq : k₁ = g * p₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k₁ k₂)).symm
  have hk2_eq : k₂ = g * p₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right k₁ k₂)).symm
  have hrel' : a * (p₁ : ℤ) + c * (p₂ : ℤ) = 0 := by
    have hmul : (g : ℤ) * (a * (p₁ : ℤ) + c * (p₂ : ℤ)) = 0 := by
      have : (g : ℤ) * (a * (p₁ : ℤ) + c * (p₂ : ℤ)) = a * (k₁ : ℤ) + c * (k₂ : ℤ) := by
        rw [hk1_eq, hk2_eq]; push_cast; ring
      rw [this, hrel]
    exact (mul_eq_zero.1 hmul).resolve_left (by exact_mod_cast hg_pos.ne')
  have hdvd_nat : p₁ ∣ c.natAbs * p₂ := by
    have hmul : a.natAbs * p₁ = c.natAbs * p₂ := by
      have h1 : a * (p₁ : ℤ) = -(c * (p₂ : ℤ)) := by linarith
      have h2 := congr_arg Int.natAbs h1
      simpa [Int.natAbs_mul, Int.natAbs_neg] using h2
    exact ⟨a.natAbs, by linarith⟩
  have hp1_dvd_c : p₁ ∣ c.natAbs := hcop.dvd_of_dvd_mul_right hdvd_nat
  have hc_lt : c.natAbs < p₁ := by
    rw [Int.abs_eq_natAbs] at hc
    omega
  have hc0 : c.natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hp1_dvd_c hc_lt
  have hcZ : c = 0 := Int.natAbs_eq_zero.1 hc0
  have haZ : a = 0 := by
    rw [hcZ, zero_mul, add_zero] at hrel'
    exact (mul_eq_zero.1 hrel').resolve_right (by exact_mod_cast (by omega : p₁ ≠ 0))
  exact ⟨haZ, hcZ⟩

/-- **Unconditional Reduction of `PurePairCube` to Strictly Non-Resonant Pairs (`purePairCube_of_nonresonant`)**:
For any `b ≥ 2`, `P : ℤ[X]`, `γ : ℝ`, `q ≥ 1`, `u > 0`, resonant pairs (`k₁ / gcd(k₁, k₂) ≤ ⌊K^(1/3)⌋`)
contribute at most `4 * K^2 * X^(-u/3)`. Hence `PurePairCube` reduces unconditionally to
non-resonant pairs (`k₁ / gcd(k₁, k₂) > ⌊K^(1/3)⌋`), where `nonresonant_pair_diophantine` forbids
all integer relations of height `≤ K^(1/3)`. -/
theorem purePairCube_of_nonresonant (b : ℕ) (P : ℤ[X]) (γ : ℝ) (q : ℕ) (u c₂' : ℝ)
    (hu : 0 < u) (hc₂' : 0 < c₂')
    (hnonres : ∃ C₂' : ℝ, ∃ X₂' : ℕ, ∀ X : ℕ, X₂' ≤ X → ∀ K : ℕ, (X : ℝ) ^ u ≤ K → K ≤ X →
      ∀ a a' : ℕ → ℕ → ℕ, (∀ k₁ k₂, X ≤ a k₁ k₂ ∧ a' k₁ k₂ ≤ 2 * X) →
        ∃ J : ℕ → ℕ → ℕ, (∀ k₁ k₂, a k₁ k₂ < a' k₁ k₂ → 1 ≤ J k₁ k₂ ∧ J k₁ k₂ ≤ a' k₁ k₂ - a k₁ k₂) ∧
          ∑ k₁ ∈ Ico K (2 * K),
            ∑ k₂ ∈ (Ico K (2 * K)).filter (fun k₂ => k₂ ≠ k₁ ∧ Nat.floor ((K : ℝ) ^ (1 / 3 : ℝ)) < k₁ / Nat.gcd k₁ k₂),
              (if (X : ℝ) ^ (1 - c₂') < ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) then
                locCube q (win (fun x => e (γ * (sb b (P.eval ((k₁ * x : ℕ) : ℤ)) : ℝ) -
                    γ * (sb b (P.eval ((k₂ * x : ℕ) : ℤ)) : ℝ)))
                  (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂)) (a' k₁ k₂ - a k₁ k₂) (J k₁ k₂)
              else 0)
            ≤ C₂' * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₂')) :
    PurePairCube b P γ q u (min c₂' (u / 3)) := by
  rcases hnonres with ⟨C₂', X₂', hnr⟩
  set c₂ : ℝ := min c₂' (u / 3)
  have hc₂_le1 : c₂ ≤ c₂' := min_le_left _ _
  have hc₂_le2 : c₂ ≤ u / 3 := min_le_right _ _
  refine ⟨max 0 C₂' + 4, max X₂' 2, ?_⟩
  intro X hX K hKu hKX a a' haa'
  have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  have hXge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hKpos : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) ^ u := Real.one_le_rpow hXge1 hu.le
    exact_mod_cast h1.trans hKu
  have hKposR : (0 : ℝ) < (K : ℝ) := by positivity
  rcases hnr X (le_trans (le_max_left _ _) hX) K hKu hKX a a' haa' with ⟨J, hJ_ok, hnr_bound⟩
  refine ⟨J, hJ_ok, ?_⟩
  set M : ℕ := Nat.floor ((K : ℝ) ^ (1 / 3 : ℝ))
  have hM_pos : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (K : ℝ) ^ (1 / 3 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hKpos) (by norm_num)
    exact Nat.one_le_iff_ne_zero.2 (Nat.floor_pos.2 h1).ne'
  have hM_le : (M : ℝ) ≤ (K : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  -- Helper: each summand is nonnegative and ≤ 1.
  let term : ℕ → ℕ → ℝ := fun k₁ k₂ =>
    if (X : ℝ) ^ (1 - c₂) < ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) then
      locCube q (win (fun x => e (γ * (sb b (P.eval ((k₁ * x : ℕ) : ℤ)) : ℝ) -
          γ * (sb b (P.eval ((k₂ * x : ℕ) : ℤ)) : ℝ)))
        (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂)) (a' k₁ k₂ - a k₁ k₂) (J k₁ k₂)
    else 0
  let term' : ℕ → ℕ → ℝ := fun k₁ k₂ =>
    if (X : ℝ) ^ (1 - c₂') < ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) then
      locCube q (win (fun x => e (γ * (sb b (P.eval ((k₁ * x : ℕ) : ℤ)) : ℝ) -
          γ * (sb b (P.eval ((k₂ * x : ℕ) : ℤ)) : ℝ)))
        (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂)) (a' k₁ k₂ - a k₁ k₂) (J k₁ k₂)
    else 0
  have hloc_nonneg : ∀ k₁ k₂,
      0 ≤ locCube q (win (fun x => e (γ * (sb b (P.eval ((k₁ * x : ℕ) : ℤ)) : ℝ) -
          γ * (sb b (P.eval ((k₂ * x : ℕ) : ℤ)) : ℝ)))
        (a k₁ k₂) (a' k₁ k₂ - a k₁ k₂)) (a' k₁ k₂ - a k₁ k₂) (J k₁ k₂) := by
    intro k₁ k₂; unfold locCube
    refine Finset.sum_nonneg fun s _ => mul_nonneg (Finset.prod_nonneg fun j _ => ?_) (norm_nonneg _)
    unfold fejerWeight; split_ifs with h
    · have : (|s j| : ℝ) < (J k₁ k₂ : ℝ) := by exact_mod_cast h
      exact div_nonneg (by linarith) (by positivity)
    · exact le_rfl
  have hterm_le_term' : ∀ k₁ k₂, term k₁ k₂ ≤ term' k₁ k₂ := by
    intro k₁ k₂; dsimp only [term, term']
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; apply h2
      have hpow : (X : ℝ) ^ (1 - c₂') ≤ (X : ℝ) ^ (1 - c₂) :=
        Real.rpow_le_rpow_of_exponent_le hXge1 (by linarith)
      exact lt_of_le_of_lt hpow h1
    · exact hloc_nonneg k₁ k₂
    · exact le_rfl
  have hterm_le_one : ∀ k₁ k₂, term k₁ k₂ ≤ 1 := by
    intro k₁ k₂; dsimp only [term]
    split_ifs with h
    · have hYpos : 1 ≤ a' k₁ k₂ - a k₁ k₂ := by
        have h0 : (0 : ℝ) < ((a' k₁ k₂ - a k₁ k₂ : ℕ) : ℝ) := lt_trans (Real.rpow_pos_of_pos hXpos _) h
        exact_mod_cast (by exact_mod_cast h0 : 0 < a' k₁ k₂ - a k₁ k₂)
      have ha_lt : a k₁ k₂ < a' k₁ k₂ := by omega
      have hJ1 : 1 ≤ J k₁ k₂ := (hJ_ok k₁ k₂ ha_lt).1
      refine locCube_le_one q (a' k₁ k₂ - a k₁ k₂) (J k₁ k₂) hYpos hJ1 _ (fun y => ?_)
      unfold win; split_ifs
      · rw [norm_e]
      · simp
    · norm_num
  -- Split each inner sum into non-resonant (`M < k₁ / gcd`) and resonant (`k₁ / gcd ≤ M`).
  have hsplit_inner : ∀ k₁ ∈ Ico K (2 * K),
      ∑ k₂ ∈ (Ico K (2 * K)).filter (fun k₂ => k₂ ≠ k₁), term k₁ k₂ =
      (∑ k₂ ∈ (Ico K (2 * K)).filter (fun k₂ => k₂ ≠ k₁ ∧ M < k₁ / Nat.gcd k₁ k₂), term k₁ k₂) +
      (∑ k₂ ∈ (Ico K (2 * K)).filter (fun k₂ => k₂ ≠ k₁ ∧ k₁ / Nat.gcd k₁ k₂ ≤ M), term k₁ k₂) := by
    intro k₁ _
    rw [← Finset.sum_union]
    · congr 1; ext k₂; simp only [mem_union, mem_filter]
      by_cases hM' : M < k₁ / Nat.gcd k₁ k₂
      · have hnot : ¬ k₁ / Nat.gcd k₁ k₂ ≤ M := not_le.2 hM'
        tauto
      · have hle : k₁ / Nat.gcd k₁ k₂ ≤ M := not_lt.1 hM'
        tauto
    · rw [Finset.disjoint_left]; intro k₂ h1 h2; simp only [mem_filter] at h1 h2; omega
  change ∑ k₁ ∈ Ico K (2 * K), ∑ k₂ ∈ (Ico K (2 * K)).filter (fun k₂ => k₂ ≠ k₁), term k₁ k₂ ≤ _
  rw [Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib]
  -- Non-resonant part ≤ `max 0 C₂' * K^2 * X^(-c₂)`.
  have hpart1 :
      ∑ k₁ ∈ Ico K (2 * K),
        ∑ k₂ ∈ (Ico K (2 * K)).filter (fun k₂ => k₂ ≠ k₁ ∧ M < k₁ / Nat.gcd k₁ k₂), term k₁ k₂ ≤
      max 0 C₂' * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₂) := by
    have hle1 :
        ∑ k₁ ∈ Ico K (2 * K),
          ∑ k₂ ∈ (Ico K (2 * K)).filter (fun k₂ => k₂ ≠ k₁ ∧ M < k₁ / Nat.gcd k₁ k₂), term k₁ k₂ ≤
        C₂' * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₂') :=
      (Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ => hterm_le_term' k₁ k₂).trans hnr_bound
    have hexp : (X : ℝ) ^ (-c₂') ≤ (X : ℝ) ^ (-c₂) :=
      Real.rpow_le_rpow_of_exponent_le hXge1 (by linarith)
    calc _ ≤ C₂' * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₂') := hle1
      _ ≤ max 0 C₂' * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₂') :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
      _ ≤ max 0 C₂' * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₂) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg (le_max_left _ _) (by positivity))
  -- Resonant part ≤ `4 * K * M^2 ≤ 4 * K^2 * X^(-c₂)`.
  have hpart2 :
      ∑ k₁ ∈ Ico K (2 * K),
        ∑ k₂ ∈ (Ico K (2 * K)).filter (fun k₂ => k₂ ≠ k₁ ∧ k₁ / Nat.gcd k₁ k₂ ≤ M), term k₁ k₂ ≤
      4 * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₂) := by
    have hle_cnt :
        ∑ k₁ ∈ Ico K (2 * K),
          ∑ k₂ ∈ (Ico K (2 * K)).filter (fun k₂ => k₂ ≠ k₁ ∧ k₁ / Nat.gcd k₁ k₂ ≤ M), term k₁ k₂ ≤
        ((((Ico K (2 * K)) ×ˢ (Ico K (2 * K))).filter (fun p => p.1 / Nat.gcd p.1 p.2 ≤ M)).card : ℝ) := by
      calc ∑ k₁ ∈ Ico K (2 * K),
            ∑ k₂ ∈ (Ico K (2 * K)).filter (fun k₂ => k₂ ≠ k₁ ∧ k₁ / Nat.gcd k₁ k₂ ≤ M), term k₁ k₂
          ≤ ∑ k₁ ∈ Ico K (2 * K),
              ∑ _k₂ ∈ (Ico K (2 * K)).filter (fun k₂ => k₂ ≠ k₁ ∧ k₁ / Nat.gcd k₁ k₂ ≤ M), (1 : ℝ) :=
            Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ => hterm_le_one k₁ k₂
        _ = ∑ k₁ ∈ Ico K (2 * K),
              ∑ k₂ ∈ Ico K (2 * K), (if k₂ ≠ k₁ ∧ k₁ / Nat.gcd k₁ k₂ ≤ M then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun k₁ _ => by rw [Finset.sum_filter]
        _ ≤ ∑ k₁ ∈ Ico K (2 * K),
              ∑ k₂ ∈ Ico K (2 * K), (if k₁ / Nat.gcd k₁ k₂ ≤ M then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exact (h2 h1.2).elim
            · norm_num
            · exact le_rfl
        _ = ∑ p ∈ (Ico K (2 * K)) ×ˢ (Ico K (2 * K)), (if p.1 / Nat.gcd p.1 p.2 ≤ M then (1 : ℝ) else 0) := by
            rw [Finset.sum_product]
        _ = ((((Ico K (2 * K)) ×ˢ (Ico K (2 * K))).filter (fun p => p.1 / Nat.gcd p.1 p.2 ≤ M)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcnt : ((((Ico K (2 * K)) ×ˢ (Ico K (2 * K))).filter (fun p => p.1 / Nat.gcd p.1 p.2 ≤ M)).card : ℝ) ≤
        4 * (K : ℝ) * (M : ℝ) ^ 2 := by
      have hN := resonantPairCount_le K M hKpos hM_pos
      have hR : ((((Ico K (2 * K)) ×ˢ (Ico K (2 * K))).filter (fun p => p.1 / Nat.gcd p.1 p.2 ≤ M)).card : ℝ) ≤
          ((4 * K * M * M : ℕ) : ℝ) := by exact_mod_cast hN
      refine hR.trans_eq ?_; push_cast; ring
    have hKM : 4 * (K : ℝ) * (M : ℝ) ^ 2 ≤ 4 * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₂) := by
      have hM2 : (M : ℝ) ^ 2 ≤ (K : ℝ) ^ (2 / 3 : ℝ) := by
        calc (M : ℝ) ^ 2 ≤ ((K : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hM_le 2
          _ = (K : ℝ) ^ (2 / 3 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hKposR.le]; norm_num
      have hK_neg : (K : ℝ) ^ (-1 / 3 : ℝ) ≤ (X : ℝ) ^ (-u / 3) := by
        have h1 : (X : ℝ) ^ (u / 3) ≤ (K : ℝ) ^ (1 / 3 : ℝ) := by
          calc (X : ℝ) ^ (u / 3) = ((X : ℝ) ^ u) ^ (1 / 3 : ℝ) := by
                rw [← Real.rpow_mul hXpos.le]; congr 1; ring
            _ ≤ (K : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hKu (by norm_num)
        have h2 := inv_anti₀ (Real.rpow_pos_of_pos hXpos (u / 3)) h1
        rw [← Real.rpow_neg hKposR.le, ← Real.rpow_neg hXpos.le] at h2
        simpa [neg_div] using h2
      have hX_exp : (X : ℝ) ^ (-u / 3) ≤ (X : ℝ) ^ (-c₂) :=
        Real.rpow_le_rpow_of_exponent_le hXge1 (by linarith)
      calc 4 * (K : ℝ) * (M : ℝ) ^ 2
          ≤ 4 * (K : ℝ) * (K : ℝ) ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_left hM2 (by positivity)
        _ = 4 * ((K : ℝ) ^ (1 : ℝ) * (K : ℝ) ^ (2 / 3 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 4 * ((K : ℝ) ^ (2 : ℝ) * (K : ℝ) ^ (-1 / 3 : ℝ)) := by
            rw [← Real.rpow_add hKposR, ← Real.rpow_add hKposR]; norm_num
        _ = 4 * (K : ℝ) ^ 2 * (K : ℝ) ^ (-1 / 3 : ℝ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ ≤ 4 * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₂) :=
            mul_le_mul_of_nonneg_left (hK_neg.trans hX_exp) (by positivity)
    exact hle_cnt.trans (hcnt.trans hKM)
  calc _ ≤ max 0 C₂' * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₂) + 4 * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₂) :=
        add_le_add hpart1 hpart2
    _ = (max 0 C₂' + 4) * (K : ℝ) ^ 2 * (X : ℝ) ^ (-c₂) := by ring

end H4P.HL.UR.DC.PureDigitCube
