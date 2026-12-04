import Mathlib
import DigitSums.D8Windows4

/-!
# D8 Section 5, fifth part (work package D8-W5): Lemma `lem:wg15-I` (window type I)

Paper: `papers-staging/D8-central-without-note/central_without_the_note.tex` (md5 9f926721…),
Section 5, Lemma `lem:wg15-I` and its proof: "Lemma `lem:wg15-V` with step `2^{σ'-μ'}`; truncate at
`λ = σ'+2ρ+1` (at most `N2^{-ρ} + 2^{σ'+ρ+1}` bad `j`, as `j ↦ mj` permutes residues); the truncated
sums are complete periods of a type I average whose window digits are `⌊mr₀/2^{μ'}⌋`; apply
Lemma `lem:wg15-W`."

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D8Windows5

open Finset ComplexConjugate DigitSums.D8Interfaces DigitSums.D8Analytic DigitSums.D8Windows3
  DigitSums.D8Windows2 DigitSums.ClassicalIneq DigitSums.D8Windows4 DigitSums.D8Exhaustive

/-! ## Part A: the links `f ↔ fNQ` and `G ↔ pv` -/

theorem sQ_link (Q : ℕ) (z : ℤ) : D8Interfaces.sQ Q z = D8Exhaustive.sQ Q z := rfl

/-- `D8Interfaces.fNQ = D8Exhaustive.f`. -/
theorem fNQ_eq_f (n Q : ℕ) (α : ℝ) (u : ℕ) : fNQ n Q α u = D8Exhaustive.f n Q α u := by
  unfold fNQ D8Exhaustive.f D8Exhaustive.phase D8Interfaces.e D8Exhaustive.e
  rw [sQ_link]; push_cast; rfl

theorem sQ_nat (lam y : ℕ) : D8Interfaces.sQ lam (y : ℤ) = s (y % 2 ^ lam) := by
  unfold D8Interfaces.sQ
  have : (y : ℤ) % (2 ^ lam : ℤ) = ((y % 2 ^ lam : ℕ) : ℤ) := by push_cast; rfl
  rw [this, Int.toNat_natCast]

/-- `G_λ`'s phase is the point phase `pv` (for `λ ≤ Q`). -/
theorem Gphase_eq_pv {n Q lam : ℕ} (hl : lam ≤ Q) (c Y : ℕ) :
    D8Exhaustive.Gphase n Q lam (Y + c) = pv lam n c 0 0 Y := by
  unfold D8Exhaustive.Gphase pv
  rw [min_eq_left hl, ← sQ_link, ← sQ_nat]
  push_cast; ring_nf

theorem conj_e (t : ℝ) : conj (D8Exhaustive.e t) = D8Exhaustive.e (-t) := by
  have := D8Exhaustive.sgnPow_e t (σ := -1) (Or.inr rfl)
  unfold D8Exhaustive.sgnPow at this
  simp only [show ((-1 : ℤ) = 1) = False by decide, ite_false] at this
  rw [this]; push_cast; ring_nf

/-- `G_λ(Y+h) conj G_λ(Y)` is the summand of `DI` (for `λ ≤ Q`). -/
theorem G_corr_eq {n Q lam : ℕ} (hl : lam ≤ Q) (α : ℝ) (h Y : ℕ) :
    D8Exhaustive.G n Q lam α (Y + h) * conj (D8Exhaustive.G n Q lam α Y) =
      eC (α * ∑ ω, (sgI ω : ℝ) * (pv lam n (![0, h] ω) 0 0 Y : ℝ)) := by
  unfold D8Exhaustive.G
  rw [conj_e, ← D8Exhaustive.e_add, Gphase_eq_pv hl,
    show Y = Y + 0 by rfl, Gphase_eq_pv hl, ← show Y = Y + 0 by rfl]
  unfold D8Exhaustive.e eC
  congr 1
  simp only [Fin.sum_univ_two, sgI, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast; ring

/-- `G_λ` is `2^λ`-periodic. -/
theorem G_periodic (n Q lam : ℕ) (α : ℝ) (y t : ℕ) :
    D8Exhaustive.G n Q lam α (y + 2 ^ lam * t) = D8Exhaustive.G n Q lam α y := by
  unfold D8Exhaustive.G D8Exhaustive.Gphase
  have h1 : (y + 2 ^ lam * t) % 2 ^ lam = y % 2 ^ lam := Nat.add_mul_mod_self_left _ _ _
  have hd : (2 : ℤ) ^ (min lam Q) ∣ 2 ^ lam * (t : ℤ) :=
    Dvd.dvd.mul_right (pow_dvd_pow 2 (min_le_left _ _)) _
  have h2 : ((n : ℤ) - ((y + 2 ^ lam * t : ℕ) : ℤ)) % 2 ^ (min lam Q) =
      ((n : ℤ) - y) % 2 ^ (min lam Q) := by
    push_cast
    rw [show (n : ℤ) - (y + 2 ^ lam * t) = (n - y) + (-(t : ℤ)) * 2 ^ lam by ring]
    obtain ⟨c, hc⟩ := (pow_dvd_pow (2 : ℤ) (min_le_left lam Q))
    rw [hc, show (n - y : ℤ) + -(t : ℤ) * (2 ^ min lam Q * c) = (n - y) + (-(t : ℤ) * c) * 2 ^ min lam Q by ring,
      Int.add_mul_emod_self_right]
  unfold D8Exhaustive.sQ
  rw [h1, h2]

/-! ## Part B: complete periods (`j ↦ mj` permutes residues) -/

theorem periodic_mod {M : Type} (g : ℕ → M) (T : ℕ) (hper : ∀ y t, g (y + T * t) = g y) (y : ℕ) :
    g y = g (y % T) := by
  conv_lhs => rw [← Nat.mod_add_div y T]
  exact hper _ _

/-- Over complete periods, `Σ_{j < 2^λ P} g(mj) = P Σ_{Y < 2^λ} g(Y)` for odd `m` and `2^λ`-periodic
`g`. -/
theorem sum_periods {M : Type} [AddCommMonoid M] (g : ℕ → M) (lam m P : ℕ) (hm : m % 2 = 1)
    (hper : ∀ y t, g (y + 2 ^ lam * t) = g y) :
    ∑ j ∈ range (2 ^ lam * P), g (m * j) = P • ∑ Y ∈ range (2 ^ lam), g Y := by
  rw [D8Windows3.sum_range_mul_split]
  have h1 : ∀ y0 Y1, g (m * (y0 + 2 ^ lam * Y1)) = g ((y0 * m) % 2 ^ lam) := by
    intro y0 Y1
    rw [show m * (y0 + 2 ^ lam * Y1) = y0 * m + 2 ^ lam * (m * Y1) by ring, hper,
      periodic_mod g _ hper]
  simp_rw [h1, sum_const, card_range]
  rw [← smul_sum, odd_mul_perm g lam m hm]

theorem sum_range_split_periods {M : Type} [AddCommMonoid M] (g : ℕ → M) (T N : ℕ) :
    ∑ j ∈ range N, g j = ∑ j ∈ range (T * (N / T)), g j +
      ∑ x ∈ range (N - T * (N / T)), g (T * (N / T) + x) := by
  rw [← sum_range_add]
  congr 1
  have := Nat.mul_div_le N T
  congr 1
  omega

/-- `‖Σ_{j<N} g(mj)‖ ≤ ⌊N/2^λ⌋ ‖Σ_{Y<2^λ} g(Y)‖ + 2^λ` for odd `m`, `2^λ`-periodic `|g| ≤ 1`. -/
theorem norm_sum_periodic (g : ℕ → ℂ) (lam m N : ℕ) (hm : m % 2 = 1)
    (hper : ∀ y t, g (y + 2 ^ lam * t) = g y) (hg : ∀ y, ‖g y‖ ≤ 1) :
    ‖∑ j ∈ range N, g (m * j)‖ ≤ ((N / 2 ^ lam : ℕ) : ℝ) * ‖∑ Y ∈ range (2 ^ lam), g Y‖ + 2 ^ lam := by
  rw [sum_range_split_periods (fun j => g (m * j)) (2 ^ lam) N]
  rw [sum_periods g lam m _ hm hper, nsmul_eq_mul]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq (by rw [norm_mul]; simp)) ?_)
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (fun x _ => hg _)).trans ?_
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  have h1 : N - 2 ^ lam * (N / 2 ^ lam) ≤ 2 ^ lam := by
    have := Nat.mod_lt N (show 0 < 2 ^ lam by positivity)
    rw [Nat.mod_def] at this; omega
  exact_mod_cast h1

/-- Real version for non-negative `g ≤ 1`: `Σ_{j<N} g(mj) ≤ ⌊N/2^λ⌋ Σ_{Y<2^λ} g(Y) + 2^λ`. -/
theorem sum_periodic_real (g : ℕ → ℝ) (lam m N : ℕ) (hm : m % 2 = 1)
    (hper : ∀ y t, g (y + 2 ^ lam * t) = g y) (hg : ∀ y, g y ≤ 1) :
    ∑ j ∈ range N, g (m * j) ≤ ((N / 2 ^ lam : ℕ) : ℝ) * ∑ Y ∈ range (2 ^ lam), g Y + 2 ^ lam := by
  rw [sum_range_split_periods (fun j => g (m * j)) (2 ^ lam) N]
  rw [sum_periods g lam m _ hm hper, nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  refine (sum_le_sum (fun x _ => hg _)).trans ?_
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  have h1 : N - 2 ^ lam * (N / 2 ^ lam) ≤ 2 ^ lam := by
    have := Nat.mod_lt N (show 0 < 2 ^ lam by positivity)
    rw [Nat.mod_def] at this; omega
  exact_mod_cast h1

/-! ## Part C: truncation of one correlation (Lemma `lem:wg15-T`) and the bad `j` -/

theorem norm_e (t : ℝ) : ‖D8Exhaustive.e t‖ = 1 := by
  unfold D8Exhaustive.e
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem norm_f (n Q : ℕ) (α : ℝ) (u : ℕ) : ‖D8Exhaustive.f n Q α u‖ = 1 := norm_e _
theorem norm_G (n Q lam : ℕ) (α : ℝ) (u : ℕ) : ‖D8Exhaustive.G n Q lam α u‖ = 1 := norm_e _

/-- The residue condition of Lemma `lem:wg15-T` for `y₀` and `B`. -/
def Good (n lam B y : ℕ) : Prop := y % 2 ^ lam < 2 ^ lam - B ∧ (B : ℤ) ≤ ((n : ℤ) - y) % 2 ^ lam

instance (n lam B y : ℕ) : Decidable (Good n lam B y) := by unfold Good; infer_instance

theorem good_periodic (n lam B y t : ℕ) : Good n lam B (y + 2 ^ lam * t) ↔ Good n lam B y := by
  unfold Good
  have h1 : (y + 2 ^ lam * t) % 2 ^ lam = y % 2 ^ lam := Nat.add_mul_mod_self_left _ _ _
  have h2 : ((n : ℤ) - ((y + 2 ^ lam * t : ℕ) : ℤ)) % 2 ^ lam = ((n : ℤ) - y) % 2 ^ lam := by
    push_cast
    rw [show (n : ℤ) - (y + 2 ^ lam * t) = (n - y) + (-(t : ℤ)) * 2 ^ lam by ring,
      Int.add_mul_emod_self_right]
  rw [h1, h2]

/-- **Lemma `lem:wg15-T` for one correlation**: on a good `y₀` (with `B = h + 1`, `λ < Q`),
`f(y₀+h) conj f(y₀) = G_λ(y₀+h) conj G_λ(y₀)`. -/
theorem trunc_pair (n Q lam : ℕ) (α : ℝ) (h y0 : ℕ) (hg : Good n lam (h + 1) y0) :
    D8Exhaustive.f n Q α (y0 + h) * conj (D8Exhaustive.f n Q α y0) =
      D8Exhaustive.G n Q lam α (y0 + h) * conj (D8Exhaustive.G n Q lam α y0) := by
  have hT := D8Exhaustive.lem_wgT (Finset.univ : Finset (Fin 2)) ![h, 0] ![1, -1] n Q lam y0
    (h + 1) α (fun ω _ => by fin_cases ω <;> simp) (fun ω _ => by fin_cases ω <;> simp)
    (by simp [Fin.sum_univ_two]) hg.1 (Or.inr hg.2)
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at hT
  unfold D8Exhaustive.sgnPow at hT
  simpa using hT

/-- At most `2B` residues mod `2^λ` are bad. -/
theorem card_bad (n lam B : ℕ) :
    ((range (2 ^ lam)).filter (fun Y => ¬ Good n lam B Y)).card ≤ 2 * B := by
  have hsub : (range (2 ^ lam)).filter (fun Y => ¬ Good n lam B Y) ⊆
      (range (2 ^ lam)).filter (fun Y => 2 ^ lam - B ≤ Y) ∪
      (range (2 ^ lam)).filter (fun Y => ((n : ℤ) - Y) % 2 ^ lam < B) := by
    intro Y hY
    simp only [mem_filter, mem_range, Good, not_and_or, not_lt, not_le, mem_union] at hY ⊢
    rcases hY with ⟨hY, h | h⟩
    · left; rw [Nat.mod_eq_of_lt hY] at h; exact ⟨hY, h⟩
    · right; exact ⟨hY, h⟩
  have h1 : ((range (2 ^ lam)).filter (fun Y => 2 ^ lam - B ≤ Y)).card ≤ B := by
    calc _ ≤ (Ico (2 ^ lam - B) (2 ^ lam)).card := by
          apply card_le_card; intro Y hY
          simp only [mem_filter, mem_range, mem_Ico] at hY ⊢; omega
      _ ≤ B := by simp; omega
  have h2 : ((range (2 ^ lam)).filter (fun Y : ℕ => ((n : ℤ) - (Y : ℤ)) % 2 ^ lam < B)).card ≤ B := by
    have hpos : (0 : ℤ) < 2 ^ lam := by positivity
    calc _ ≤ (range B).card := by
          apply card_le_card_of_injOn (fun Y : ℕ => (((n : ℤ) - (Y : ℤ)) % 2 ^ lam).toNat)
          · intro Y hY
            simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hY
            simp only [coe_range, Set.mem_Iio]
            have := Int.emod_nonneg ((n : ℤ) - Y) hpos.ne'
            omega
          · intro Y hY Y' hY' hYY
            simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hY hY'
            have a0 := Int.emod_nonneg ((n : ℤ) - Y) hpos.ne'
            have a1 := Int.emod_nonneg ((n : ℤ) - Y') hpos.ne'
            have heq : ((n : ℤ) - Y) % 2 ^ lam = ((n : ℤ) - Y') % 2 ^ lam := by
              simp only at hYY; omega
            have hmod : (Y : ℤ) % 2 ^ lam = (Y' : ℤ) % 2 ^ lam := by
              have := Int.emod_emod_of_dvd ((n : ℤ) - Y) (dvd_refl ((2 : ℤ) ^ lam))
              have e1 : (Y : ℤ) = n - (n - Y) := by ring
              have e2 : (Y' : ℤ) = n - (n - Y') := by ring
              rw [e1, e2, Int.sub_emod, heq, ← Int.sub_emod]
            rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hY.1),
              Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hY'.1)] at hmod
            exact_mod_cast hmod
      _ = B := card_range B
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ 2 * B := by omega

/-- The number of bad `k ≤ N` (`mk` bad mod `2^λ`), as a real sum: at most
`⌊(N+1)/2^λ⌋ · 2B + 2^λ`. -/
theorem sum_bad (n lam B m N : ℕ) (hm : m % 2 = 1) :
    ∑ k ∈ range (N + 1), (if Good n lam B (m * k) then (0 : ℝ) else 1) ≤
      (((N + 1) / 2 ^ lam : ℕ) : ℝ) * (2 * B) + 2 ^ lam := by
  have h := sum_periodic_real (fun y => if Good n lam B y then (0 : ℝ) else 1) lam m (N + 1) hm
    (fun y t => by simp only [good_periodic]) (fun y => by split_ifs <;> norm_num)
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one]
  have := card_bad n lam B
  exact_mod_cast this

/-- **One truncated correlation** (proof of Lemma `lem:wg15-I`): for odd `m`, `λ < Q`,
`m e + 1 ≤ 2^λ`, the correlation `Σ_{1≤k≤N, k+e≤N} f(m(k+e)) conj f(mk)` is within
`e + 2(⌊(N+1)/2^λ⌋ 2(me+1) + 2^λ) + 2^λ + 2` of a quantity of norm at most `N |C_λ(me)|`. -/
theorem corr_le (α : ℝ) (n Q lam m N e : ℕ) (hm : m % 2 = 1) (hlQ : lam < Q) :
    ‖∑ k ∈ Ico 1 (N + 1), (if k + e ≤ N then D8Exhaustive.f n Q α (m * (k + e)) else 0) *
        conj (D8Exhaustive.f n Q α (m * k))‖ ≤
      N * ‖DI α lam n (m * e)‖ + (e + 2 * ((((N + 1) / 2 ^ lam : ℕ) : ℝ) * (2 * (m * e + 1)) + 2 ^ lam)
        + 2 ^ lam + 2) := by
  set f := D8Exhaustive.f n Q α
  set G := D8Exhaustive.G n Q lam α
  set h := m * e
  set A := fun k => (if k + e ≤ N then f (m * (k + e)) else 0) * conj (f (m * k))
  set A' := fun k => f (m * k + h) * conj (f (m * k))
  set B' := fun k => G (m * k + h) * conj (G (m * k))
  -- (a) boundary
  have ha : ‖∑ k ∈ Ico 1 (N + 1), A k - ∑ k ∈ Ico 1 (N + 1), A' k‖ ≤ e := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ k ∈ Ico 1 (N + 1), (if k + e ≤ N then (0 : ℝ) else 1) := by
          apply sum_le_sum; intro k _
          simp only [A, A']
          split_ifs with hk
          · rw [show m * (k + e) = m * k + h by simp only [h]; ring, sub_self, norm_zero]
          · rw [zero_mul, zero_sub, norm_neg, norm_mul, norm_f, Complex.norm_conj, norm_f, mul_one]
      _ ≤ e := by
          rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one]
          have : ((Ico 1 (N + 1)).filter (fun k => ¬ k + e ≤ N)).card ≤ e := by
            calc _ ≤ (Ico (N + 1 - e) (N + 1)).card := by
                  apply card_le_card; intro k hk
                  simp only [mem_filter, mem_Ico] at hk ⊢; omega
              _ ≤ e := by simp; omega
          exact_mod_cast this
  -- (b) truncation
  have hb : ‖∑ k ∈ Ico 1 (N + 1), A' k - ∑ k ∈ Ico 1 (N + 1), B' k‖ ≤
      2 * ((((N + 1) / 2 ^ lam : ℕ) : ℝ) * (2 * (h + 1)) + 2 ^ lam) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ k ∈ Ico 1 (N + 1), 2 * (if Good n lam (h + 1) (m * k) then (0 : ℝ) else 1) := by
          apply sum_le_sum; intro k _
          simp only [A', B']
          split_ifs with hk
          · rw [trunc_pair n Q lam α h (m * k) hk, sub_self, norm_zero]; norm_num
          · refine (norm_sub_le _ _).trans (le_of_eq ?_)
            rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, norm_f, norm_f,
              norm_G, norm_G]; norm_num
      _ ≤ ∑ k ∈ range (N + 1), 2 * (if Good n lam (h + 1) (m * k) then (0 : ℝ) else 1) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro k hk; simp only [mem_Ico, mem_range] at hk ⊢; omega
          · intro k _ _; split_ifs <;> norm_num
      _ ≤ _ := by
          rw [← mul_sum]
          have := sum_bad n lam (h + 1) m N hm
          push_cast at this ⊢
          linarith
  -- (c) complete periods
  set g : ℕ → ℂ := fun y => G (y + h) * conj (G y)
  have hgper : ∀ y t, g (y + 2 ^ lam * t) = g y := by
    intro y t
    simp only [g, G]
    rw [show y + 2 ^ lam * t + h = (y + h) + 2 ^ lam * t by ring, G_periodic, G_periodic]
  have hgn : ∀ y, ‖g y‖ ≤ 1 := by
    intro y; simp only [g, G]
    rw [norm_mul, Complex.norm_conj, norm_G, norm_G]; norm_num
  have hsumg : ∑ Y ∈ range (2 ^ lam), g Y = (2 ^ lam : ℂ) * DI α lam n h := by
    unfold DI
    simp only [g, G]
    rw [← mul_assoc]
    have : (2 ^ lam : ℂ) * ((1 / (2 ^ lam : ℕ) : ℝ) : ℂ) = 1 := by
      push_cast; try field_simp
    rw [this, one_mul]
    exact sum_congr rfl (fun Y _ => G_corr_eq hlQ.le α h Y)
  have hc : ‖∑ k ∈ Ico 1 (N + 1), B' k‖ ≤ N * ‖DI α lam n h‖ + 2 ^ lam + 2 := by
    have e1 : ∑ k ∈ Ico 1 (N + 1), B' k = ∑ j ∈ range (N + 1), g (m * j) - g 0 := by
      rw [sum_range_succ', sum_Ico_eq_sum_range]
      simp only [g, B', mul_zero, add_sub_cancel_right]
      refine sum_congr (by first | (congr 1; done) | (congr 1; omega)) (fun k _ => ?_)
      try rw [show m * (k + 1) = m * (1 + k) by ring]
    rw [e1]
    have hP := norm_sum_periodic g lam m (N + 1) hm hgper hgn
    rw [hsumg, norm_mul] at hP
    have hDI : ‖DI α lam n h‖ ≤ 1 := by
      have : ‖∑ Y ∈ range (2 ^ lam), g Y‖ ≤ 2 ^ lam := by
        refine (norm_sum_le _ _).trans ?_
        refine (sum_le_sum (fun Y _ => hgn Y)).trans ?_
        simp
      rw [hsumg, norm_mul] at this
      have h2 : (0 : ℝ) < ‖(2 ^ lam : ℂ)‖ := by simp
      have h3 : ‖(2 ^ lam : ℂ)‖ = 2 ^ lam := by simp
      rw [h3] at this
      have h4 : (0 : ℝ) < 2 ^ lam := by positivity
      nlinarith
    have hq : (((N + 1) / 2 ^ lam : ℕ) : ℝ) * ‖(2 ^ lam : ℂ)‖ ≤ N + 1 := by
      have h3 : ‖(2 ^ lam : ℂ)‖ = 2 ^ lam := by simp
      rw [h3]
      have := Nat.div_mul_le_self (N + 1) (2 ^ lam)
      exact_mod_cast this
    have hD0 : 0 ≤ ‖DI α lam n h‖ := norm_nonneg _
    calc _ ≤ ‖∑ j ∈ range (N + 1), g (m * j)‖ + ‖g 0‖ := norm_sub_le _ _
      _ ≤ ((((N + 1) / 2 ^ lam : ℕ) : ℝ) * (‖(2 ^ lam : ℂ)‖ * ‖DI α lam n h‖) + 2 ^ lam) + 1 :=
          add_le_add hP (hgn 0)
      _ ≤ (N + 1) * ‖DI α lam n h‖ + 2 ^ lam + 1 := by
          have := mul_le_mul_of_nonneg_right hq hD0
          nlinarith
      _ ≤ _ := by nlinarith
  have hh : (h : ℝ) = (m : ℝ) * e := by simp only [h]; push_cast; ring
  calc ‖∑ k ∈ Ico 1 (N + 1), A k‖
      ≤ ‖∑ k ∈ Ico 1 (N + 1), A k - ∑ k ∈ Ico 1 (N + 1), A' k‖ +
        ‖∑ k ∈ Ico 1 (N + 1), A' k - ∑ k ∈ Ico 1 (N + 1), B' k‖ +
        ‖∑ k ∈ Ico 1 (N + 1), B' k‖ := by
        refine le_trans (le_of_eq ?_) norm_add₃_le
        rw [sub_add_sub_cancel, sub_add_cancel]
    _ ≤ _ := by rw [hh] at hb; linarith

/-! ## Part D: the sum over `r₀` of the type I averages, with the exact factor `2R` -/

/-- Pointwise type I bound in product form. -/
theorem DI_le_prodI (α : ℝ) (hα : dn (α - 1 / 2) ≤ 0.04) (lam n h a o M ρ : ℕ)
    (hM : o + 8 * M ≤ ρ) (hlam : a + ρ ≤ lam) :
    ‖DI α lam n h‖ ≤ ∏ i : Fin M, (1 - dgood n a o i *
      if D8Analytic4.blk o (h / 2 ^ a % 2 ^ ρ) i = 8 then 1 else 0) := by
  classical
  refine le_trans (lemma_wg15_W_I α hα lam n h a o M (by omega)) (le_of_eq ?_)
  rw [← prod_const, prod_filter, Fin.prod_univ_eq_prod_range (fun i => 1 - dgood n a o i *
    if D8Analytic4.blk o (h / 2 ^ a % 2 ^ ρ) i = 8 then 1 else 0)]
  refine prod_congr rfl (fun i hi => ?_)
  have hi' : o + 8 * i + 8 ≤ ρ := by have := mem_range.1 hi; omega
  have e1 : winDig (a + o + 8 * i) h = D8Analytic4.blk o (h / 2 ^ a % 2 ^ ρ) i := by
    unfold winDig; rw [D8TheoremNII.blk_window h a ρ o i hi']
  rw [e1]
  unfold dgood
  by_cases hb : D8Analytic4.blk o (h / 2 ^ a % 2 ^ ρ) i = 8 <;>
    by_cases hg : LowSixConst (winDig (a + o + 8 * i) n) <;> simp [hb, hg]

/-- `Σ_{r₀ ∈ [1, 2^ρ)} |C_λ(m d r₀)| ≤ 2 · 2^ρ (1 - 2^{-16})^{G'}` (`d = 2^{σ'-μ'}`, the window digits
`⌊mr₀/2^{μ'}⌋` at most 2-to-1). -/
theorem sum_DI_le (α : ℝ) (hα : dn (α - 1 / 2) ≤ 0.04) (lam n' σ' ρ μ' o m : ℕ)
    (hρ : 8 ≤ ρ) (ho : o < 8) (hμ : μ' ≤ σ') (hlam : σ' + ρ ≤ lam) (hm1 : 2 ^ μ' < 2 * m)
    (hm2 : m ≤ 2 ^ μ') :
    ∑ r ∈ Ico 1 (2 ^ ρ), ‖DI α lam n' (m * (2 ^ (σ' - μ') * r))‖ ≤
      2 * 2 ^ ρ * (1 - (2 : ℝ)⁻¹ ^ 16) ^ Gcount n' σ' ρ o := by
  classical
  set M := ρ / 8 - 1
  have hM : o + 8 * M ≤ ρ := by omega
  set f : ℕ → ℝ := fun x => ∏ i : Fin M, (1 - dgood n' σ' o i *
    if D8Analytic4.blk o x i = 8 then 1 else 0) with hfdef
  set τ : ℕ → ℕ := fun r => m * r / 2 ^ μ' with hτdef
  have hd : ∀ i, 0 ≤ dgood n' σ' o i ∧ dgood n' σ' o i ≤ 1 := by
    intro i; unfold dgood; split_ifs <;> constructor <;> norm_num [zpow_neg]
  have hf0 : ∀ x, 0 ≤ f x := by
    intro x; apply prod_nonneg; intro i _
    have := hd i
    split_ifs <;> nlinarith
  have hpt : ∀ r ∈ Ico 1 (2 ^ ρ), ‖DI α lam n' (m * (2 ^ (σ' - μ') * r))‖ ≤ f (τ r) := by
    intro r hr
    have := DI_le_prodI α hα lam n' (m * (2 ^ (σ' - μ') * r)) σ' o M ρ hM hlam
    have hdig : m * (2 ^ (σ' - μ') * r) / 2 ^ σ' % 2 ^ ρ = m * r / 2 ^ μ' := by
      rw [← mul_assoc]; exact digits_a hμ hm2 (mem_Ico.1 hr).2
    rw [hdig] at this
    exact this
  have hR2 : 2 ≤ 2 ^ ρ := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ρ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hV : (Ico 1 (2 ^ ρ)).Nonempty := ⟨1, by simp; omega⟩
  have hcardV : ((Ico 1 (2 ^ ρ)).card : ℝ) = ((2 ^ ρ - 1 : ℕ) : ℝ) := by rw [Nat.card_Ico]
  have hVpos : (0 : ℝ) < ((2 ^ ρ - 1 : ℕ) : ℝ) := by
    have : 1 ≤ 2 ^ ρ - 1 := by omega
    exact_mod_cast this
  have h1 := D8Analytic.avg_two_to_one (Ico 1 (2 ^ ρ)) (range (2 ^ ρ)) τ
    (fun v hv => mem_range.2 (floor_mul_lt hm2 (mem_Ico.1 hv).2))
    (fun x _ => floor_mul_twoToOne hm1 x) hV f (fun x _ => hf0 x)
  rw [card_range, hcardV] at h1
  have hR : (0 : ℝ) < ((2 ^ ρ : ℕ) : ℝ) := by positivity
  have h1' : ∑ v ∈ Ico 1 (2 ^ ρ), f (τ v) ≤ 2 * ∑ x ∈ range (2 ^ ρ), f x := by
    have := mul_le_mul_of_nonneg_right h1 hVpos.le
    rw [div_mul_cancel₀ _ hVpos.ne'] at this
    refine this.trans (le_of_eq ?_)
    field_simp
  have hI := D8Analytic4.avg_blocks_bound ρ o M hM (fun i => dgood n' σ' o i) f (fun r _ => le_rfl)
  have hI' : ∑ x ∈ range (2 ^ ρ), f x ≤ 2 ^ ρ * ∏ i : Fin M, (1 - 2 ^ (-8 : ℤ) * dgood n' σ' o i) := by
    have hp : (0 : ℝ) < 2 ^ ρ := by positivity
    rw [div_le_iff₀ hp] at hI; linarith
  have hG := prod_le_G_I n' σ' ρ o
  have hp : (0 : ℝ) ≤ 2 ^ ρ := by positivity
  calc _ ≤ ∑ v ∈ Ico 1 (2 ^ ρ), f (τ v) := sum_le_sum hpt
    _ ≤ 2 * (2 ^ ρ * ∏ i : Fin M, (1 - 2 ^ (-8 : ℤ) * dgood n' σ' o i)) := by linarith
    _ ≤ 2 * (2 ^ ρ * (1 - (2 : ℝ)⁻¹ ^ 16) ^ Gcount n' σ' ρ o) := by
        have := mul_le_mul_of_nonneg_left hG hp; linarith
    _ = _ := by ring

/-! ## Part E: Lemma `lem:wg15-I` -/

theorem sum_Ico_int {M : Type} [AddCommMonoid M] (F : ℤ → M) (N : ℕ) :
    ∑ k ∈ Ico (1 : ℤ) (1 + N), F k = ∑ k ∈ Ico 1 (N + 1), F (k : ℤ) := by
  symm
  apply sum_nbij' (fun k : ℕ => (k : ℤ)) (fun k : ℤ => k.toNat)
  · intro k hk; simp only [mem_Ico] at hk ⊢; omega
  · intro k hk; simp only [mem_Ico] at hk ⊢; omega
  · intro k _; simp
  · intro k hk; simp only [mem_Ico] at hk; omega
  · intro k _; rfl

theorem dn_le_abs (x : ℝ) : dn x ≤ |x| := by
  unfold dn
  have := round_le x 0
  simpa using this

/-- The error of one truncated correlation is at most `3N/R`. -/
theorem err_le {N P R : ℝ} {dr mdr : ℝ} (hP : 1 ≤ P) (hR : 2 ^ 24 ≤ R) (hN : 8 * P * R ^ 3 ≤ N)
    (hdr : dr ≤ P * R) (hmdr0 : 0 ≤ mdr) (hmdr : mdr + 1 ≤ P * R) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q ≤ (N + 1) / (2 * P * R ^ 2)) :
    dr + 2 * (q * (2 * (mdr + 1)) + 2 * P * R ^ 2) + 2 * P * R ^ 2 + 2 ≤ 3 * N / R := by
  have hR0 : 0 < R := by linarith
  have hP0 : 0 < P := by linarith
  have hR2 : 2 ≤ R := by linarith
  have hPR2 : 0 < P * R ^ 2 := by positivity
  have hN0 : 0 ≤ N := by have : 0 < 8 * P * R ^ 3 := by positivity
                         linarith
  have h1 : q * (2 * (mdr + 1)) ≤ (N + 1) / R := by
    calc q * (2 * (mdr + 1)) ≤ (N + 1) / (2 * P * R ^ 2) * (2 * (P * R)) :=
          mul_le_mul hq (by linarith) (by linarith) (div_nonneg (by linarith) (by positivity))
      _ = (N + 1) / R := by field_simp
  rw [le_div_iff₀ hR0]
  have h2 : (q * (2 * (mdr + 1))) * R ≤ N + 1 := by
    have := mul_le_mul_of_nonneg_right h1 hR0.le
    rwa [div_mul_cancel₀ _ hR0.ne'] at this
  have e1 : dr * R ≤ P * R ^ 2 := by
    have := mul_le_mul_of_nonneg_right hdr hR0.le; nlinarith
  have hA : P * R ^ 2 * 2 ≤ P * R ^ 3 := by
    have := mul_le_mul_of_nonneg_left hR2 hPR2.le; nlinarith
  have hR3 : 4 * R ≤ R ^ 3 := by
    have : 4 ≤ R ^ 2 := by nlinarith
    nlinarith
  have hB : R ^ 3 ≤ P * R ^ 3 := by
    have : 0 ≤ R ^ 3 := by positivity
    nlinarith
  have expand : (dr + 2 * (q * (2 * (mdr + 1)) + 2 * P * R ^ 2) + 2 * P * R ^ 2 + 2) * R =
      dr * R + 2 * (q * (2 * (mdr + 1)) * R) + 6 * (P * R ^ 3) + 2 * R := by ring
  rw [expand]
  have : 8 * P * R ^ 3 = 8 * (P * R ^ 3) := by ring
  linarith

/-- **Lemma `lem:wg15-I`** (window type I), as stated in `D8Windows2.LemmaWI` (Lean-checked):
for odd `m`, `2^{μ'-1} < m ≤ 2^{μ'}`, `ρ ≥ 24`, `σ' ≥ μ'`, `N ≥ 2^{σ'+3ρ+3}`, `Q' > σ'+2ρ+1`,
`|α - ½| ≤ 0.04` and every offset `o < 8`:
`|Σ_{j≤N} f'(mj)| ≤ N (8 E₁ + 14·2^{-ρ})^{1/2}`, `E₁ = (1-2^{-16})^{G'}`. -/
theorem lemmaWI : LemmaWI := by
  intro m μ' ρ σ' N n' Q' hmodd hm1 hm2 hρ hμ hN hQ α hα o ho
  have hα' : dn (α - 1 / 2) ≤ 0.04 := (dn_le_abs _).trans hα
  have hm : m % 2 = 1 := Nat.odd_iff.1 hmodd
  have hm1' : 2 ^ μ' < 2 * m := by
    rcases Nat.eq_zero_or_pos μ' with h0 | hpos
    · subst h0; simp at hm1 hm2; omega
    · have : 2 ^ μ' = 2 * 2 ^ (μ' - 1) := by rw [← pow_succ']; congr 1; omega
      omega
  set lam := σ' + 2 * ρ + 1 with hlamdef
  set d := 2 ^ (σ' - μ') with hd
  set R := 2 ^ ρ with hRdef
  set f := D8Exhaustive.f n' Q' α with hfdef
  set E := (1 - (2 : ℝ)⁻¹ ^ 16) ^ Gcount n' σ' ρ o with hEdef
  -- the sequence on ℤ
  set z : ℤ → ℂ := fun k => if 1 ≤ k ∧ k ≤ N then f (m * k.toNat) else 0 with hzdef
  have hz : ∀ k, k ∉ Ico (1 : ℤ) (1 + N) → z k = 0 := by
    intro k hk; simp only [mem_Ico, not_and_or, not_le, not_lt] at hk
    simp only [hzdef]; rw [if_neg]; omega
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  have hdR : d * R ≤ N := by
    calc d * R = 2 ^ (σ' - μ' + ρ) := by rw [pow_add]
      _ ≤ 2 ^ (σ' + 3 * ρ + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ N := hN
  have hV := lemma_wg15_V z 1 N d R hR1 hdR hz
  have hB := UstarTools.vdc_bracket_le_abs (Ico (1 : ℤ) (1 + N)) z d R
  -- the target sum
  have hS : ∑ j ∈ Icc 1 N, fNQ n' Q' α (m * j) = ∑ k ∈ Ico (1 : ℤ) (1 + N), z k := by
    rw [sum_Ico_int, ← Finset.Ico_add_one_right_eq_Icc]
    refine sum_congr rfl (fun k hk => ?_)
    simp only [mem_Ico] at hk
    simp only [hzdef, Int.toNat_natCast, fNQ_eq_f]
    rw [if_pos (by omega)]
  -- Σ |z|² = N
  have hz2 : ∑ k ∈ Ico (1 : ℤ) (1 + N), ‖z k‖ ^ 2 = N := by
    rw [sum_Ico_int]
    rw [sum_congr rfl (fun k hk => by
      simp only [mem_Ico] at hk
      simp only [hzdef, Int.toNat_natCast]
      rw [if_pos (by omega), norm_f]; norm_num : ∀ k ∈ Ico 1 (N + 1), ‖z (k : ℤ)‖ ^ 2 = (1 : ℝ))]
    simp
  -- the correlations
  have hcorr : ∀ r ∈ Ico 1 R, ‖∑ k ∈ Ico (1 : ℤ) (1 + N), z (k + d * r) * conj (z k)‖ ≤
      N * ‖DI α lam n' (m * (d * r))‖ + 3 * N / R := by
    intro r hr
    have hr' := mem_Ico.1 hr
    have e1 : ∑ k ∈ Ico (1 : ℤ) (1 + N), z (k + d * r) * conj (z k) =
        ∑ k ∈ Ico 1 (N + 1), (if k + d * r ≤ N then f (m * (k + d * r)) else 0) *
          conj (f (m * k)) := by
      rw [sum_Ico_int]
      refine sum_congr rfl (fun k hk => ?_)
      simp only [mem_Ico] at hk
      simp only [hzdef]
      rw [if_pos (show 1 ≤ (k : ℤ) ∧ (k : ℤ) ≤ N by omega), Int.toNat_natCast]
      congr 1
      have : ((k : ℤ) + (d : ℤ) * r).toNat = k + d * r := by
        rw [show (k : ℤ) + (d : ℤ) * r = ((k + d * r : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
      by_cases hc : k + d * r ≤ N
      · rw [if_pos hc, if_pos (by constructor <;> push_cast <;> omega), this]
      · rw [if_neg hc, if_neg (by push_cast; omega)]
    rw [e1]
    have hc := corr_le α n' Q' lam m N (d * r) hm (by omega)
    refine hc.trans (add_le_add le_rfl ?_)
    -- the error
    have hP : (1 : ℝ) ≤ 2 ^ σ' := one_le_pow₀ (by norm_num)
    have hRr : (2 : ℝ) ^ 24 ≤ (R : ℝ) := by
      simp only [hRdef]; push_cast
      exact pow_le_pow_right₀ (by norm_num) hρ
    have hNr : 8 * (2 : ℝ) ^ σ' * (R : ℝ) ^ 3 ≤ N := by
      have : ((2 ^ (σ' + 3 * ρ + 3) : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
      simp only [hRdef]; push_cast at this ⊢
      calc 8 * (2 : ℝ) ^ σ' * ((2 : ℝ) ^ ρ) ^ 3 = 2 ^ (σ' + 3 * ρ + 3) := by
            rw [← pow_mul, pow_add, pow_add]; ring
        _ ≤ _ := this
    have hdr : ((d * r : ℕ) : ℝ) ≤ 2 ^ σ' * R := by
      have : d * r ≤ 2 ^ σ' * R := by
        calc d * r ≤ 2 ^ (σ' - μ') * R := Nat.mul_le_mul_left _ hr'.2.le
          _ ≤ 2 ^ σ' * R := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact_mod_cast this
    have hmdr : ((m * (d * r) : ℕ) : ℝ) + 1 ≤ 2 ^ σ' * R := by
      have : m * (d * r) + 1 ≤ 2 ^ σ' * R := by
        have h1 : m * d ≤ 2 ^ σ' := by
          calc m * d ≤ 2 ^ μ' * 2 ^ (σ' - μ') := Nat.mul_le_mul_right _ hm2
            _ = 2 ^ σ' := by rw [← pow_add]; congr 1; omega
        have h2 : m * (d * r) ≤ 2 ^ σ' * (R - 1) := by
          rw [← mul_assoc]; exact Nat.mul_le_mul h1 (by omega)
        have h3 : 2 ^ σ' * (R - 1) + 1 ≤ 2 ^ σ' * R := by
          have : 1 ≤ 2 ^ σ' := Nat.one_le_two_pow
          rw [Nat.mul_sub, mul_one]
          have : 2 ^ σ' ≤ 2 ^ σ' * R := Nat.le_mul_of_pos_right _ (by omega)
          omega
        omega
      exact_mod_cast this
    have hlam : (2 : ℝ) ^ lam = 2 * 2 ^ σ' * (R : ℝ) ^ 2 := by
      simp only [hlamdef, hRdef]; push_cast
      rw [← pow_mul, pow_add, pow_add]; ring
    have hq : (((N + 1) / 2 ^ lam : ℕ) : ℝ) ≤ ((N : ℝ) + 1) / (2 * 2 ^ σ' * (R : ℝ) ^ 2) := by
      rw [← hlam]
      have := Nat.cast_div_le (α := ℝ) (m := N + 1) (n := 2 ^ lam)
      push_cast at this; exact this
    have := err_le hP hRr hNr hdr (Nat.cast_nonneg _) hmdr (Nat.cast_nonneg _) hq
    rw [hlam]
    push_cast at this ⊢
    linarith
  -- the sum over r of |C|
  have hsumC := sum_DI_le α hα' lam n' σ' ρ μ' o m (by omega) ho hμ (by omega) hm1' hm2
  -- assemble
  have hRpos : (0 : ℝ) < R := by positivity
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hE0 : 0 ≤ E := by simp only [hEdef]; apply pow_nonneg; norm_num
  have hbr : ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) *
        ‖∑ k ∈ Ico (1 : ℤ) (1 + N), z (k + d * r) * conj (z k)‖ ≤
      N * (2 * R * E) + 3 * N := by
    calc _ ≤ ∑ r ∈ Ico 1 R, (N * ‖DI α lam n' (m * (d * r))‖ + 3 * N / R) := by
          apply sum_le_sum; intro r hr
          have hr' := mem_Ico.1 hr
          have h0 : 0 ≤ 1 - (r : ℝ) / R := by
            rw [sub_nonneg, div_le_one hRpos]; exact_mod_cast hr'.2.le
          have h1 : 1 - (r : ℝ) / R ≤ 1 := by
            have : 0 ≤ (r : ℝ) / R := by positivity
            linarith
          have hc := hcorr r hr
          calc _ ≤ 1 * ‖∑ k ∈ Ico (1 : ℤ) (1 + N), z (k + d * r) * conj (z k)‖ :=
                mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ ≤ _ := by rw [one_mul]; exact hc
      _ = N * ∑ r ∈ Ico 1 R, ‖DI α lam n' (m * (d * r))‖ + (R - 1 : ℕ) * (3 * N / R) := by
          rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ N * (2 * R * E) + 3 * N := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_left _ hN0
            simpa [hd, hRdef, hEdef] using hsumC
          · have : ((R - 1 : ℕ) : ℝ) ≤ R := by
              rw [Nat.cast_sub hR1]; simp
            calc ((R - 1 : ℕ) : ℝ) * (3 * N / R) ≤ R * (3 * N / R) :=
                  mul_le_mul_of_nonneg_right this (by positivity)
              _ = 3 * N := by field_simp
  have hsq : ‖∑ j ∈ Icc 1 N, fNQ n' Q' α (m * j)‖ ^ 2 ≤
      (N : ℝ) ^ 2 * (8 * E + 14 * (2 : ℝ) ^ (-(ρ : ℝ))) := by
    rw [hS]
    have hfac : 0 ≤ 2 * (N : ℝ) / R := by positivity
    refine (hV.trans (mul_le_mul_of_nonneg_left hB hfac)).trans ?_
    rw [hz2]
    have hrp : (2 : ℝ) ^ (-(ρ : ℝ)) = 1 / R := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, hRdef]; push_cast; ring
    rw [hrp]
    calc 2 * (N : ℝ) / R * (N + 2 * ∑ r ∈ Ico 1 R, (1 - (r : ℝ) / R) *
          ‖∑ k ∈ Ico (1 : ℤ) (1 + N), z (k + d * r) * conj (z k)‖)
        ≤ 2 * (N : ℝ) / R * (N + 2 * (N * (2 * R * E) + 3 * N)) := by
          apply mul_le_mul_of_nonneg_left _ hfac; linarith
      _ = (N : ℝ) ^ 2 * (8 * E + 14 * (1 / R)) := by field_simp; ring
  have hX : 0 ≤ 8 * E + 14 * (2 : ℝ) ^ (-(ρ : ℝ)) := by positivity
  calc ‖∑ j ∈ Icc 1 N, fNQ n' Q' α (m * j)‖
      = Real.sqrt (‖∑ j ∈ Icc 1 N, fNQ n' Q' α (m * j)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((N : ℝ) ^ 2 * (8 * E + 14 * (2 : ℝ) ^ (-(ρ : ℝ)))) := Real.sqrt_le_sqrt hsq
    _ = N * Real.sqrt (8 * E + 14 * (2 : ℝ) ^ (-(ρ : ℝ))) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hN0]

end DigitSums.D8Windows5

#print axioms DigitSums.D8Windows5.fNQ_eq_f
#print axioms DigitSums.D8Windows5.G_corr_eq
#print axioms DigitSums.D8Windows5.corr_le
#print axioms DigitSums.D8Windows5.sum_DI_le
#print axioms DigitSums.D8Windows5.lemmaWI
