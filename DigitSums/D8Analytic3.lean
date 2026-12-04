import Mathlib
import DigitSums.D8Analytic2

/-!
# D8 analytic lemmas, part 3 (work package S3b)

Paper: `papers/D8-central-without-note/central_without_the_note.tex`.

* §5.2, proof of Lemma `lem:wg15-add`: the borrow factorization
  `E_u H_b(u) e(θu) = e₀ᵀ (∏_{j<t} M(d_j, e(2^j θ); δ)) e_b` (`borrowFactorization`, discharging
  the hypothesis `D8Analytic2.BorrowFactorization` of work package S3), hence
  `lem_wg15_add` and `add_contract` unconditionally.
-/

set_option autoImplicit false

namespace DigitSums.D8Analytic3

open Finset DigitSums.ClassicalIneq DigitSums.D8Analytic2 DigitSums.D8Analytic2.M2

/-! ## Entries of a `2 × 2` matrix -/

/-- The `(c, b)` entry (row `c` = incoming borrow, column `b` = outgoing borrow). -/
def ent (P : M2) (c b : Bool) : ℂ :=
  if c then (if b then P.d else P.c) else (if b then P.b else P.a)

theorem ent_mul (P Q : M2) (c b : Bool) :
    ent (P * Q) c b = ent P c false * ent Q false b + ent P c true * ent Q true b := by
  cases c <;> cases b <;> simp [ent]

theorem ent_one (c b : Bool) : ent 1 c b = if c = b then 1 else 0 := by
  cases c <;> cases b <;> simp [ent]

/-! ## Arithmetic of one borrow step -/

theorem bs_two_mul_add (n r : ℕ) (hr : r < 2) : bs (2 * n + r) = r + bs n := by
  rcases Nat.eq_zero_or_pos (2 * n + r) with h | h
  · have : n = 0 := by omega
    have : r = 0 := by omega
    subst_vars; simp [bs]
  · unfold bs
    rw [Nat.digits_def' (by norm_num) h, List.sum_cons,
      show (2 * n + r) % 2 = r by omega, show (2 * n + r) / 2 = n by omega]

theorem mod_of_lt_two_mul (x K : ℕ) (h : x < 2 * K) : x % K = if x < K then x else x - K := by
  split_ifs with hx
  · exact Nat.mod_eq_of_lt hx
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- One digit of `N - u - c` (all as naturals): `N = d + 2N'`, `u = 2u' + u₀`, incoming borrow
`cn`, outgoing borrow `c₁` and output digit `v₀` with `d + 2c₁ = v₀ + u₀ + cn`. -/
theorem borrow_step (K N' u' d u0 cn c1 v0 : ℕ) (hN' : N' < K) (hu : u' < K) (hd : d < 2)
    (hu0 : u0 < 2) (hcn : cn < 2) (hc1 : c1 < 2) (hv0 : v0 < 2)
    (hrel : d + 2 * c1 = v0 + u0 + cn) :
    (d + 2 * N' < 2 * u' + u0 + cn ↔ N' < u' + c1) ∧
    (d + 2 * N' + 2 * K - (2 * u' + u0) - cn) % (2 * K) =
      v0 + 2 * ((N' + K - u' - c1) % K) := by
  refine ⟨by omega, ?_⟩
  rw [mod_of_lt_two_mul _ (2 * K) (by omega), mod_of_lt_two_mul _ K (by omega)]
  split_ifs <;> omega

/-! ## The average with an incoming borrow -/

/-- The summand of `G`. -/
noncomputable def g (t N : ℕ) (α : ℝ) (c b : Bool) (θ : ℝ) (u : ℕ) : ℂ :=
  if decide (N < u + c.toNat) = b then
    eC (α * ((bs u : ℝ) - bs ((N + 2 ^ t - u - c.toNat) % 2 ^ t))) * eC (θ * u) else 0

/-- `E_{u ∈ ℤ/2^t} 1[borrow out of N - u - c = b] e(α[s(u) - s((N - u - c) mod 2^t)]) e(θu)`:
the average of `lem:wg15-add` with an incoming borrow `c` (for `c = 0` it is `expAvg`). -/
noncomputable def G (t N : ℕ) (α : ℝ) (c b : Bool) (θ : ℝ) : ℂ :=
  (1 / 2 ^ t : ℂ) * ∑ u ∈ range (2 ^ t), g t N α c b θ u

theorem G_false (t N : ℕ) (α : ℝ) (b : Bool) (θ : ℝ) : G t N α false b θ = expAvg t N α b θ := by
  simp [G, g, expAvg]

/-- Outgoing borrow at a position with digit `d`, incoming borrow `c`, digit `u₀` of `u`. -/
def c1f (d : ℕ) (c u0 : Bool) : Bool := decide (d < u0.toNat + c.toNat)

/-- Output digit at that position. -/
def v0f (d : ℕ) (c u0 : Bool) : ℕ := d + 2 * (c1f d c u0).toNat - u0.toNat - c.toNat

/-- The phase at that position: `e(α(u₀ - v₀)) e(θ u₀)`. -/
noncomputable def ph (α θ : ℝ) (d : ℕ) (c u0 : Bool) : ℂ :=
  eC (α * ((u0.toNat : ℝ) - (v0f d c u0 : ℝ))) * eC (θ * u0.toNat)

theorem step_facts (d : ℕ) (hd : d < 2) (c u0 : Bool) :
    (c1f d c u0).toNat < 2 ∧ v0f d c u0 < 2 ∧
      d + 2 * (c1f d c u0).toNat = v0f d c u0 + u0.toNat + c.toNat := by
  have h1 := Bool.toNat_lt c
  have h2 := Bool.toNat_lt u0
  unfold v0f c1f
  by_cases h : d < u0.toNat + c.toNat
  · simp only [h, decide_true, Bool.toNat_true]; omega
  · simp only [h, decide_false, Bool.toNat_false]; omega

theorem g_succ (t N : ℕ) (hN : N < 2 ^ (t + 1)) (α θ : ℝ) (c b u0 : Bool) (u' : ℕ)
    (hu : u' < 2 ^ t) :
    g (t + 1) N α c b θ (2 * u' + u0.toNat) =
      ph α θ (N % 2) c u0 * g t (N / 2) α (c1f (N % 2) c u0) b (2 * θ) u' := by
  obtain ⟨h1, h2, h3⟩ := step_facts (N % 2) (Nat.mod_lt _ (by norm_num)) c u0
  have hK : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
  have hN' : N / 2 < 2 ^ t := by omega
  obtain ⟨hA, hB⟩ := borrow_step (2 ^ t) (N / 2) u' (N % 2) u0.toNat c.toNat _ _ hN' hu
    (Nat.mod_lt _ (by norm_num)) (Bool.toNat_lt _) (Bool.toNat_lt _) h1 h2 h3
  have hNe : N = N % 2 + 2 * (N / 2) := by omega
  unfold g
  rw [hK]
  have hdec : decide (N < 2 * u' + u0.toNat + c.toNat) =
      decide (N / 2 < u' + (c1f (N % 2) c u0).toNat) := by
    have e : N % 2 + 2 * (N / 2) = N := by omega
    rw [e] at hA; simp only [decide_eq_decide]; exact hA
  rw [hdec]
  have hmod : (N + 2 * 2 ^ t - (2 * u' + u0.toNat) - c.toNat) % (2 * 2 ^ t) =
      2 * ((N / 2 + 2 ^ t - u' - (c1f (N % 2) c u0).toNat) % 2 ^ t) + v0f (N % 2) c u0 := by
    rw [show N + 2 * 2 ^ t - (2 * u' + u0.toNat) - c.toNat =
      N % 2 + 2 * (N / 2) + 2 * 2 ^ t - (2 * u' + u0.toNat) - c.toNat by omega, hB]; ring
  rw [hmod, bs_two_mul_add _ _ h2, bs_two_mul_add _ _ (Bool.toNat_lt _)]
  split_ifs
  · unfold ph
    rw [show α * (((u0.toNat + bs u' : ℕ) : ℝ) -
          ((v0f (N % 2) c u0 + bs ((N / 2 + 2 ^ t - u' - (c1f (N % 2) c u0).toNat) % 2 ^ t) : ℕ)
            : ℝ)) =
        α * ((u0.toNat : ℝ) - (v0f (N % 2) c u0 : ℝ)) +
          α * ((bs u' : ℝ) - bs ((N / 2 + 2 ^ t - u' - (c1f (N % 2) c u0).toNat) % 2 ^ t)) by
        push_cast; ring,
      show θ * ((2 * u' + u0.toNat : ℕ) : ℝ) = θ * u0.toNat + 2 * θ * u' by push_cast; ring,
      eC_add, eC_add]
    ring
  · simp

theorem sum_range_two_mul (K : ℕ) (f : ℕ → ℂ) :
    ∑ u ∈ range (2 * K), f u = ∑ u ∈ range K, (f (2 * u + (false).toNat) + f (2 * u + (true).toNat)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    simp only [Bool.toNat_false, Bool.toNat_true, add_zero]
    ring

theorem G_succ (t N : ℕ) (hN : N < 2 ^ (t + 1)) (α θ : ℝ) (c b : Bool) :
    G (t + 1) N α c b θ = (1 / 2) * (ph α θ (N % 2) c false * G t (N / 2) α (c1f (N % 2) c false) b (2 * θ) +
      ph α θ (N % 2) c true * G t (N / 2) α (c1f (N % 2) c true) b (2 * θ)) := by
  unfold G
  rw [show 2 ^ (t + 1) = 2 * 2 ^ t by ring, sum_range_two_mul]
  rw [sum_congr rfl (fun u hu => by
    rw [g_succ t N hN α θ c b false u (mem_range.mp hu), g_succ t N hN α θ c b true u (mem_range.mp hu)])]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  field_simp
  ring

theorem eC_half : eC (1 / 2) = -1 := by
  unfold eC
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by push_cast; ring]
  exact Complex.exp_pi_mul_I

theorem eC_neg_half : eC (-(1 / 2)) = -1 := by
  rw [show (-(1 / 2) : ℝ) = 1 / 2 + ((-1 : ℤ) : ℝ) by push_cast; ring, eC_add, eC_intCast, eC_half]
  ring

/-- The transfer matrix entries are the digit averages of one borrow step. -/
theorem Mb_combine (d : ℕ) (hd : d < 2) (δ θ : ℝ) (c : Bool) (X : Bool → ℂ) :
    ent (Mb (decide (d = 1)) (eC θ) δ) c false * X false +
      ent (Mb (decide (d = 1)) (eC θ) δ) c true * X true =
    (1 / 2) * (ph (1 / 2 + δ) θ d c false * X (c1f d c false) +
      ph (1 / 2 + δ) θ d c true * X (c1f d c true)) := by
  have h1 : eC (-1 / 2 - δ) = -eC (-δ) := by
    rw [show (-1 / 2 - δ : ℝ) = -(1 / 2) + -δ by ring, eC_add, eC_neg_half]; ring
  have h2 : eC (1 / 2 + δ) = -eC δ := by
    rw [eC_add, eC_half]; ring
  interval_cases d <;> cases c <;>
    simp [ent, Mb, ph, v0f, c1f, sig, eC_zero] <;> ring_nf <;> ring_nf at h1 h2 <;>
    rw [h1, h2] <;> ring

theorem prodFrom_shift (A : ℕ → M2) (m : ℕ) : ∀ j,
    prodFrom A (j + 1) m = prodFrom (fun i => A (i + 1)) j m := by
  induction m with
  | zero => intro j; rfl
  | succ m ih => intro j; simp only [prodFrom]; rw [ih (j + 1)]

theorem Mj_shift (dig : ℕ → Bool) (θ δ : ℝ) :
    (fun i => Mj dig θ δ (i + 1)) = Mj (fun i => dig (i + 1)) (2 * θ) δ := by
  funext i; unfold Mj; congr 2; ring

/-- **The borrow factorization** in the proof of `lem:wg15-add`, with an incoming borrow `c`:
`E_u 1[borrow out = b] e(α[s(u) - s((N-u-c) mod 2^t)]) e(θu) = e_cᵀ (∏_{j<t} M(d_j, e(2^jθ); δ)) e_b`
for `α = ½ + δ` and `N < 2^t` with binary digits `d_j`.  Induction on `t`, peeling the lowest
digit. -/
theorem factor (δ : ℝ) : ∀ t N, N < 2 ^ t → ∀ (θ : ℝ) (c b : Bool),
    G t N (1 / 2 + δ) c b θ = ent (prodFrom (Mj (fun j => N.testBit j) θ δ) 0 t) c b := by
  intro t
  induction t with
  | zero =>
    intro N hN θ c b
    have : N = 0 := by simpa using hN
    subst this
    cases c <;> cases b <;> simp [G, g, ent, prodFrom, bs, eC_zero]
  | succ t ih =>
    intro N hN θ c b
    rw [G_succ t N hN, ih (N / 2) (by omega) (2 * θ), ih (N / 2) (by omega) (2 * θ)]
    simp only [prodFrom]
    rw [prodFrom_shift, Mj_shift, ent_mul]
    have hd : (fun j => N.testBit (j + 1)) = fun j => (N / 2).testBit j := by
      funext j; exact Nat.testBit_succ N j
    rw [hd]
    have h0 : Mj (fun j => N.testBit j) θ δ 0 = Mb (decide (N % 2 = 1)) (eC θ) δ := by
      simp [Mj]
    rw [h0, Mb_combine (N % 2) (Nat.mod_lt _ (by norm_num)) δ θ c
      (fun c' => ent (prodFrom (Mj (fun j => (N / 2).testBit j) (2 * θ) δ) 0 t) c' b)]

/-- **`BorrowFactorization` holds** (the hypothesis of S3's `lem_wg15_add` and `add_contract`). -/
theorem borrowFactorization : BorrowFactorization := by
  intro t N hN δ θ b
  rw [← G_false, factor δ t N hN θ false b]
  cases b <;> rfl

/-- **Lemma `lem:wg15-add`** (additive bound), unconditional.

Paper: D8 §5.2, Lemma \ref{lem:wg15-add}: for `|δ| ≤ 1/(120π)` and `b ∈ {0, 1}`,
`|E_{u ∈ ℤ/2^t} H_b(u) e(θu)| ≤ (4/5)^{⌊T₀/3⌋}` for every `θ`, `T₀` the transitions of
`n_bot` in `[0, t-1)` (the transitions of `n` there, since `n ≡ n_bot mod 2^t`).  Full. -/
theorem lem_wg15_add (t N : ℕ) (hN : N < 2 ^ t) {δ : ℝ} (hδ : |δ| ≤ 1 / (120 * Real.pi))
    (b : Bool) (θ : ℝ) : ‖expAvg t N (1 / 2 + δ) b θ‖ ≤ (4 / 5) ^ (Tbits N t / 3) :=
  D8Analytic2.lem_wg15_add borrowFactorization t N hN hδ b θ

/-- **Lemma `pvmb-lem:add_contract`**, unconditional (in the paper's proof form; see
`D8Analytic2.add_contract`).  Paper: D8 Appendix, Lemma \ref{pvmb-lem:add_contract}.  Full; the
hypothesis `a ≥ 3` is not needed. -/
theorem add_contract (a N : ℕ) (hN : N < 2 ^ a) (θ : ℝ) :
    ‖expAvg a N (1 / 2) false θ + expAvg a N (1 / 2) true θ‖ ≤ (3 / 4) ^ (Tbits N a / 3) :=
  D8Analytic2.add_contract borrowFactorization a N hN θ

end DigitSums.D8Analytic3

#print axioms DigitSums.D8Analytic3.factor
#print axioms DigitSums.D8Analytic3.borrowFactorization
#print axioms DigitSums.D8Analytic3.lem_wg15_add
#print axioms DigitSums.D8Analytic3.add_contract
