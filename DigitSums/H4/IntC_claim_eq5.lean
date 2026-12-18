import Mathlib
import DigitSums.H4.IntSkeleton
import DigitSums.H4.InverseBox
import DigitSums.H4.SecondMoment
import DigitSums.H4.GroupedCoefficient
import DigitSums.H4.DigitSumset

/-!
# INT eq. (5) (Q8010, claim `claim_eq5`)

Route (INT §4 last ¶):
* `W` is a finite product of periodic tents; truncating each tent's Fourier series at `|n| ≤ N`
  gives `W = ∑_n a_n e(∑ n_τ φ_τ) + O(err)` with `a_n ≥ 0`, `∑ a_n ≤ ∏ σ_τ⁻¹ = X^β`.
* every mode gives a polynomial phase in `(x, M)`; its `M²x^{d-3}` coefficient is the added
  coefficient `v b^{2a_h - B} C(d-1,2) d lc(P)` plus weight terms with `r = 2`, `j ≤ 1`,
  `D ≥ A - 2a_h`, which are negligible.  INT (3) on the box (fibres in `M`, then hits in `x`)
  gives a power saving `X^{-θ}` with `θ` depending on `d` only.
* `β ≤ 10dΔ · #active ≤ C_d (d|dE mod m| / m)^k ≤ C_d 10^{-k}` (Haight), so `k` large makes
  `X^β` negligible against the saving.
-/

open Finset Polynomial
open scoped Classical

namespace H4.Int

noncomputable section

/-- bound for the number of active triples at level `k` (INT: `#slots` grows like `|rE_k|`). -/
def claim_eq5_cntB (d m : ℕ) (E : Finset ℕ) (k : ℕ) : ℝ :=
  ((d + 1) ^ 3 * (lmax d + 1).toNat * (d + 2) * (d * ((nfold E d).image (· % m)).card) ^ k : ℕ)

/-- the choice of `k`: `10 d Δ · cntB → 0` as `k → ∞` (Haight: `10 d |dE mod m| < m`). -/
theorem claim_eq5_kchoice (d m : ℕ) (E : Finset ℕ) (hd : 1 ≤ d) (hE : HaightOK d m E)
    (β0 : ℝ) (hβ0 : 0 < β0) : ∃ k0 : ℕ, ∀ k, k0 ≤ k →
      10 * d * (2 * lam d / (m : ℝ) ^ k) * claim_eq5_cntB d m E k ≤ β0 := by
  obtain ⟨hm, -, -, -, hs⟩ := hE
  set s := ((nfold E d).image (· % m)).card with hsdef
  set Cd : ℕ := (d + 1) ^ 3 * (lmax d + 1).toNat * (d + 2) with hCd
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set ρ : ℝ := (d * s : ℕ) / (m : ℝ) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by
    rw [hρ, div_lt_one hmR]
    have : d * s < m := by nlinarith
    exact_mod_cast this
  set K : ℝ := 10 * d * (2 * lam d) * Cd with hK
  have hK0 : 0 ≤ K := by
    rw [hK]; unfold lam; positivity
  have hexpr : ∀ k, 10 * d * (2 * lam d / (m : ℝ) ^ k) * claim_eq5_cntB d m E k = K * ρ ^ k := by
    intro k
    rw [claim_eq5_cntB, ← hCd, hK, hρ, div_pow]
    push_cast
    field_simp
    rw [hsdef]
  obtain ⟨k0, hk0⟩ := exists_pow_lt_of_lt_one (show 0 < β0 / (K + 1) by positivity) hρ1
  refine ⟨k0, fun k hk => ?_⟩
  rw [hexpr]
  have h1 : ρ ^ k ≤ ρ ^ k0 := pow_le_pow_of_le_one hρ0 hρ1.le hk
  have h2 : K * ρ ^ k ≤ K * (β0 / (K + 1)) :=
    mul_le_mul_of_nonneg_left (h1.trans hk0.le) hK0
  refine h2.trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

/-! ### Auxiliary sub-lemmas -/

/-- the extra phase of (5). -/
def claim_eq5_psi (ct : Ctx) (h : ℕ) (v : ℤ) (x : ℤ) (M : ℕ) : ℝ :=
  v * (ct.q h M : ℝ) ^ 2 * (((hasseDeriv 2 (derivative ct.P)).eval x : ℤ) : ℝ) / (ct.b : ℝ) ^ ct.B

/-- powers of `X = b^ν` eventually exceed any constant. -/
theorem claim_eq5_large (b : ℕ) (hb : 2 ≤ b) (a : ℝ) (ha : 0 < a) (C : ℝ) :
    ∃ ν1 : ℕ, ∀ ν, ν1 ≤ ν → C ≤ ((b : ℝ) ^ ν) ^ a := by
  have hb0 : (0 : ℝ) < b := by have : (2 : ℝ) ≤ b := by exact_mod_cast hb
                               linarith
  have hlb : Real.log 2 ≤ Real.log b :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hb)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨⌈C / (a * Real.log 2)⌉₊, fun ν hν => ?_⟩
  have hν' : C / (a * Real.log 2) ≤ ν := le_trans (Nat.le_ceil _) (by exact_mod_cast hν)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le, Real.rpow_def_of_pos hb0]
  have h1 := Real.add_one_le_exp (Real.log b * (ν * a))
  have h2 : C ≤ ν * a * Real.log 2 := by
    rw [div_le_iff₀ (by positivity)] at hν'; linarith
  have h3 : ν * a * Real.log 2 ≤ ν * a * Real.log b :=
    mul_le_mul_of_nonneg_left hlb (by positivity)
  nlinarith

theorem claim_eq5_cntB_one (d m : ℕ) (E : Finset ℕ) (k : ℕ) (hd : 1 ≤ d) (h0 : 0 ∈ E) :
    1 ≤ claim_eq5_cntB d m E k := by
  have hn : ∀ r, 0 ∈ nfold E r := by
    intro r; induction r with
    | zero => simp [nfold]
    | succ r ih => rw [nfold_succ_eq]; exact Finset.mem_add.2 ⟨0, ih, 0, h0, rfl⟩
  have hs : 1 ≤ ((nfold E d).image (· % m)).card :=
    Finset.card_pos.2 ⟨0 % m, Finset.mem_image.2 ⟨0, hn d, rfl⟩⟩
  have hl : 1 ≤ (lmax d + 1).toNat := by
    have : (1 : ℤ) ≤ lmax d := by
      unfold lmax
      have : (0 : ℤ) ≤ ⌈((d : ℝ) + 1) / (2 * lam d)⌉ := by
        apply Int.ceil_nonneg; unfold lam; positivity
      linarith
    omega
  unfold claim_eq5_cntB
  have : 1 ≤ (d + 1) ^ 3 * (lmax d + 1).toNat * (d + 2) *
      (d * ((nfold E d).image (· % m)).card) ^ k :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by positivity) hl) (by omega))
      (pow_pos (Nat.mul_pos (by omega) hs) _)
  exact_mod_cast this

/-- active triples have `r ≥ 2` and `r + j ≤ d`. -/
theorem claim_eq5_active_rj (ct : Ctx) (τ : ℕ × ℕ × ℤ) (hτ : τ ∈ ct.active) :
    2 ≤ τ.1 ∧ τ.1 + τ.2.1 ≤ ct.d := by
  unfold Ctx.active Ctx.slots at hτ
  obtain ⟨hs, -⟩ := Finset.mem_filter.1 hτ
  obtain ⟨rj, -, hrj⟩ := Finset.mem_biUnion.1 hs
  split_ifs at hrj with hc
  · obtain ⟨h, -, hh⟩ := Finset.mem_biUnion.1 hrj
    obtain ⟨is, -, rfl⟩ := Finset.mem_image.1 hh
    exact hc
  · simp at hrj

theorem claim_eq5_pos_invsq (N : ℕ) (t : Finset ℤ) (ht : ∀ n ∈ t, (N : ℤ) < n) :
    ∑ n ∈ t, ((n : ℝ) ^ 2)⁻¹ ≤ 2 / (N + 1) := by
  set K : ℕ := (t.image Int.toNat).sup id + 1 with hK
  have hsub : t ⊆ (Finset.Ioo N K).map (Nat.castEmbedding : ℕ ↪ ℤ) := by
    intro n hn
    have h1 := ht n hn
    have h2 : n.toNat ≤ (t.image Int.toNat).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hn)
    rw [Finset.mem_map]
    refine ⟨n.toNat, Finset.mem_Ioo.2 ⟨by omega, by omega⟩, ?_⟩
    simp only [Nat.castEmbedding_apply]; omega
  calc ∑ n ∈ t, ((n : ℝ) ^ 2)⁻¹
        ≤ ∑ n ∈ (Finset.Ioo N K).map (Nat.castEmbedding : ℕ ↪ ℤ), (((n : ℤ) : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ i ∈ Finset.Ioo N K, ((i : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_map]; simp
    _ ≤ 2 / (N + 1) := sum_Ioo_inv_sq_le N K

theorem claim_eq5_invsq (N : ℕ) (s : Finset ℤ) :
    ∑ n ∈ s.filter (fun n => (N : ℤ) < |n|), ((n : ℝ) ^ 2)⁻¹ ≤ 4 / (N + 1) := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun n : ℤ => 0 < n)]
  have h1 := claim_eq5_pos_invsq N ((s.filter (fun n => (N : ℤ) < |n|)).filter (fun n => 0 < n))
    (by
      intro n hn
      simp only [Finset.mem_filter] at hn
      have := hn.1.2; rw [abs_of_pos hn.2] at this; exact this)
  have h2 := claim_eq5_pos_invsq N
    (((s.filter (fun n => (N : ℤ) < |n|)).filter (fun n => ¬ 0 < n)).image (fun n => -n))
    (by
      intro n hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      simp only [Finset.mem_filter] at hm
      have := hm.1.2; rw [abs_of_nonpos (by omega)] at this; exact this)
  rw [Finset.sum_image (fun a _ b _ h => neg_inj.1 h)] at h2
  simp only [Int.cast_neg, neg_sq] at h2
  have : (4 : ℝ) / (N + 1) = 2 / (N + 1) + 2 / (N + 1) := by ring
  rw [this]; exact add_le_add h1 h2

/-- one tent: tail of its Fourier series. -/
theorem claim_eq5_tail (σ t : ℝ) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2) (N : ℕ) (hN : 1 ≤ N) :
    ‖(ptent σ t : ℂ) - ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (ptentCoeff σ n : ℂ) * Spec.e (n * t)‖
      ≤ σ⁻¹ ^ 2 / N := by
  set f : ℤ → ℂ := fun n => (ptentCoeff σ n : ℂ) * Spec.e (n * t) with hf
  set s := Finset.Icc (-(N : ℤ)) N with hs
  have hfull := ptent_hasSum σ hσ0 hσ1 t
  have hfin : HasSum (fun n => if n ∈ s then f n else 0) (∑ n ∈ s, f n) := by
    have : HasSum (fun n => if n ∈ s then f n else 0) (∑ n ∈ s, if n ∈ s then f n else 0) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => by simp [hn])
    convert this using 1
    exact Finset.sum_congr rfl fun n hn => by simp [hn]
  have hg := hfull.sub hfin
  have hnorm : ∀ n, ‖f n - (if n ∈ s then f n else 0)‖ = if n ∈ s then 0 else ptentCoeff σ n := by
    intro n
    split_ifs
    · simp
    · rw [sub_zero, hf]; simp only [norm_mul, Complex.norm_real, H4.norm_e, mul_one]
      exact Real.norm_of_nonneg (ptentCoeff_nonneg _ _)
  have hsum : Summable fun n => ‖f n - (if n ∈ s then f n else 0)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (ptentCoeff_summable σ hσ0)
    rw [hnorm]; split_ifs
    · exact ptentCoeff_nonneg _ _
    · exact le_rfl
  rw [← hg.tsum_eq]
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  refine tsum_le_of_sum_le' (by positivity) fun u => ?_
  have hπ : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hterm : ∀ n ∈ u, ‖f n - (if n ∈ s then f n else 0)‖ ≤
      if (N : ℤ) < |n| then (1 / (Real.pi ^ 2 * σ ^ 2)) * ((n : ℝ) ^ 2)⁻¹ else 0 := by
    intro n _
    rw [hnorm]
    by_cases hn : n ∈ s
    · rw [if_pos hn]; split_ifs <;> positivity
    · rw [if_neg hn]
      have hlt : (N : ℤ) < |n| := by
        rw [hs, Finset.mem_Icc] at hn
        rw [lt_abs]; omega
      rw [if_pos hlt]
      have hn0 : n ≠ 0 := by intro h; rw [h] at hlt; simp at hlt; omega
      refine (ptentCoeff_le σ hσ0 n hn0).trans (le_of_eq ?_)
      field_simp
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  have hb := claim_eq5_invsq N u
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  calc 1 / (Real.pi ^ 2 * σ ^ 2) * ∑ n ∈ u.filter (fun n => (N : ℤ) < |n|), ((n : ℝ) ^ 2)⁻¹
      ≤ 1 / (4 * σ ^ 2) * (4 / (N + 1)) := by
        apply mul_le_mul _ hb (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        apply one_div_le_one_div_of_le (by positivity)
        exact mul_le_mul_of_nonneg_right hπ (by positivity)
    _ ≤ σ⁻¹ ^ 2 / N := by
        rw [inv_pow, div_eq_mul_inv]
        field_simp
        linarith

theorem claim_eq5_Tnorm (σ t : ℝ) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc (-(N : ℤ)) N, (ptentCoeff σ n : ℂ) * Spec.e (n * t)‖ ≤ σ⁻¹ := by
  refine (norm_sum_le _ _).trans ?_
  have : ∀ n ∈ Finset.Icc (-(N : ℤ)) N, ‖(ptentCoeff σ n : ℂ) * Spec.e (n * t)‖ = ptentCoeff σ n :=
    fun n _ => by
      rw [norm_mul, Complex.norm_real, H4.norm_e, mul_one,
        Real.norm_of_nonneg (ptentCoeff_nonneg _ _)]
  rw [Finset.sum_congr rfl this]
  exact sum_le_hasSum _ (fun n _ => ptentCoeff_nonneg _ _) (ptent_mass σ hσ0 hσ1)

theorem claim_eq5_ptent_le (σ t : ℝ) (hσ0 : 0 < σ) : ‖(ptent σ t : ℂ)‖ ≤ σ⁻¹ := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  unfold ptent
  have h1 : 0 ≤ max 0 (1 - dist1 t / σ) := le_max_left _ _
  have h2 : max 0 (1 - dist1 t / σ) ≤ 1 := by
    apply max_le (by norm_num)
    have : 0 ≤ dist1 t / σ := div_nonneg (abs_nonneg _) hσ0.le
    linarith
  rw [abs_of_nonneg (by positivity)]
  calc σ⁻¹ * max 0 (1 - dist1 t / σ) ≤ σ⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = σ⁻¹ := mul_one _

theorem claim_eq5_prod_diff {ι : Type*} (s : Finset ι) (u w : ι → ℂ) (A δ : ι → ℝ)
    (hA : ∀ i, 1 ≤ A i) (hu : ∀ i, ‖u i‖ ≤ A i) (hw : ∀ i, ‖w i‖ ≤ A i)
    (hd : ∀ i, ‖u i - w i‖ ≤ δ i) :
    ‖∏ i ∈ s, u i - ∏ i ∈ s, w i‖ ≤ (∑ i ∈ s, δ i) * ∏ i ∈ s, A i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have hwp : ‖∏ i ∈ s, w i‖ ≤ ∏ i ∈ s, A i := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hw i)
    have hP : 1 ≤ ∏ i ∈ s, A i := by
      simpa using Finset.prod_le_prod₀ (s := s) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
        (fun i _ => hA i)
    have hδ : 0 ≤ ∑ i ∈ s, δ i := Finset.sum_nonneg fun i _ => (norm_nonneg _).trans (hd i)
    have e : u a * ∏ i ∈ s, u i - w a * ∏ i ∈ s, w i =
        u a * (∏ i ∈ s, u i - ∏ i ∈ s, w i) + (u a - w a) * ∏ i ∈ s, w i := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have hda := (norm_nonneg _).trans (hd a)
    calc ‖u a‖ * ‖∏ i ∈ s, u i - ∏ i ∈ s, w i‖ + ‖u a - w a‖ * ‖∏ i ∈ s, w i‖
        ≤ A a * ((∑ i ∈ s, δ i) * ∏ i ∈ s, A i) + δ a * ∏ i ∈ s, A i := by
          gcongr
          · exact (norm_nonneg _).trans (hu a)
          · exact hu a
          · exact hd a
      _ ≤ (δ a + ∑ i ∈ s, δ i) * (A a * ∏ i ∈ s, A i) := by
          have := hA a
          nlinarith [mul_nonneg hda (by linarith : (0:ℝ) ≤ ∏ i ∈ s, A i),
            mul_nonneg hδ (by linarith : (0:ℝ) ≤ ∏ i ∈ s, A i)]

/-- truncation of the Fourier expansion of a finite product of periodic tents. -/
theorem claim_eq5_trunc {ι : Type*} [Fintype ι] [DecidableEq ι] (σ t : ι → ℝ) (hσ0 : ∀ i, 0 < σ i)
    (hσ1 : ∀ i, σ i ≤ 1 / 2) (N : ℕ) (hN : 1 ≤ N) :
    ‖((∏ i, ptent (σ i) (t i) : ℝ) : ℂ) -
        ∑ n ∈ Fintype.piFinset (fun _ : ι => Finset.Icc (-(N : ℤ)) N),
          ((∏ i, ptentCoeff (σ i) (n i) : ℝ) : ℂ) * Spec.e (∑ i, (n i : ℝ) * t i)‖
      ≤ (∑ i, (σ i)⁻¹ ^ 2) / N * ∏ i, (σ i)⁻¹ := by
  have hA : ∀ i, 1 ≤ (σ i)⁻¹ := fun i => by
    rw [one_le_inv₀ (hσ0 i)]; linarith [hσ1 i]
  have hexp : ∑ n ∈ Fintype.piFinset (fun _ : ι => Finset.Icc (-(N : ℤ)) N),
        ((∏ i, ptentCoeff (σ i) (n i) : ℝ) : ℂ) * Spec.e (∑ i, (n i : ℝ) * t i)
      = ∏ i, ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (ptentCoeff (σ i) n : ℂ) * Spec.e (n * t i) := by
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.prod_mul_distrib, Complex.ofReal_prod]
    congr 1
    unfold Spec.e
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum]
  rw [hexp, Complex.ofReal_prod]
  have := claim_eq5_prod_diff Finset.univ (fun i => (ptent (σ i) (t i) : ℂ))
    (fun i => ∑ n ∈ Finset.Icc (-(N : ℤ)) N, (ptentCoeff (σ i) n : ℂ) * Spec.e (n * t i))
    (fun i => (σ i)⁻¹) (fun i => (σ i)⁻¹ ^ 2 / N) hA
    (fun i => claim_eq5_ptent_le _ _ (hσ0 i)) (fun i => claim_eq5_Tnorm _ _ (hσ0 i) (hσ1 i) N)
    (fun i => claim_eq5_tail _ _ (hσ0 i) (hσ1 i) N hN)
  refine this.trans (le_of_eq ?_)
  rw [Finset.sum_div]

/-- mass of the truncated expansion. -/
theorem claim_eq5_mass {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → ℝ) (hσ0 : ∀ i, 0 < σ i)
    (hσ1 : ∀ i, σ i ≤ 1 / 2) (N : ℕ) :
    ∑ n ∈ Fintype.piFinset (fun _ : ι => Finset.Icc (-(N : ℤ)) N), ∏ i, ptentCoeff (σ i) (n i)
      ≤ ∏ i, (σ i)⁻¹ := by
  rw [← Finset.prod_univ_sum]
  apply Finset.prod_le_prod₀
  · intro i _; exact Finset.sum_nonneg fun n _ => ptentCoeff_nonneg _ _
  · intro i _
    exact sum_le_hasSum _ (fun n _ => ptentCoeff_nonneg _ _) (ptent_mass (σ i) (hσ0 i) (hσ1 i))

theorem claim_eq5_pi2 {α M : Type*} [DecidableEq α] [AddCommMonoid M] (S : Fin 2 → Finset α)
    (f : (Fin 2 → α) → M) :
    ∑ x ∈ Fintype.piFinset S, f x = ∑ a ∈ S 0, ∑ b ∈ S 1, f ![a, b] := by
  rw [← Finset.sum_product']
  apply Finset.sum_nbij' (fun x => (x 0, x 1)) (fun p => ![p.1, p.2])
  · intro x hx
    simp only [Finset.mem_coe, Fintype.mem_piFinset] at hx
    simp only [Finset.mem_coe, Finset.mem_product]
    exact ⟨hx 0, hx 1⟩
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_product] at hp
    simp only [Finset.mem_coe, Fintype.mem_piFinset]
    intro i; fin_cases i
    · simpa using hp.1
    · simpa using hp.2
  · intro x _; funext i; fin_cases i <;> rfl
  · intro p _; rfl
  · intro x _
    congr 1; funext i; fin_cases i <;> rfl

/-- INT (3) on the two-dimensional box `x ∈ [0, Lx)`, `M ∈ [p, q]` (from `H4.inverse_box`). -/
theorem claim_eq5_box2 (dd : ℕ) : ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ (Lx p q : ℕ) (T : ℝ) (c : ℕ → ℕ → ℝ),
      2 ≤ T → C * T ^ K ≤ Lx → C * T ^ K ≤ ((q + 1 - p : ℕ) : ℝ) →
      (p : ℝ) ≤ 2 * ((q + 1 - p : ℕ) : ℝ) →
      ((Lx : ℝ) * ((q + 1 - p : ℕ) : ℝ)) / T ≤
        ‖∑ x ∈ Finset.range Lx, ∑ M ∈ Finset.Icc p q,
          Spec.e (∑ i ∈ Finset.range (dd + 1), ∑ l ∈ Finset.range (dd + 1),
            c i l * (x : ℝ) ^ i * (M : ℝ) ^ l)‖ →
      ∀ i l, i ≤ dd → l ≤ dd → l ≠ 0 →
        ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ C * T ^ K ∧
          dist1 (Q * c i l) ≤ C * T ^ K * (((Lx : ℝ) ^ i)⁻¹ * (((q + 1 - p : ℕ) : ℝ) ^ l)⁻¹) := by
  obtain ⟨C, K, hC, hK, H⟩ := inverse_box 2 dd 2 (by norm_num)
  refine ⟨C, K, hC, hK, ?_⟩
  intro Lx p q T c hT hLx hLm hp hS i l hi hl hl0
  set Lm : ℕ := q + 1 - p with hLm
  have hmono : ∀ (a b : ℤ), ∑ v ∈ Fintype.piFinset (fun _ : Fin 2 => Finset.range (dd + 1)),
      c (v 0) (v 1) * ∏ j, (((![a, b] : Fin 2 → ℤ) j : ℝ)) ^ (v j)
      = ∑ i ∈ Finset.range (dd + 1), ∑ l ∈ Finset.range (dd + 1),
          c i l * (a : ℝ) ^ i * (b : ℝ) ^ l := by
    intro a b
    rw [claim_eq5_pi2]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    simp [Fin.prod_univ_two]; ring
  have hsum : ∑ x ∈ Finset.range Lx, ∑ M ∈ Finset.Icc p q,
          Spec.e (∑ i ∈ Finset.range (dd + 1), ∑ l ∈ Finset.range (dd + 1),
            c i l * (x : ℝ) ^ i * (M : ℝ) ^ l)
      = ∑ x ∈ Fintype.piFinset (fun j => Finset.Ico ((![0, (p : ℤ)] : Fin 2 → ℤ) j)
            ((![0, (p : ℤ)] : Fin 2 → ℤ) j + ((![Lx, Lm] : Fin 2 → ℕ) j))),
          Spec.e (∑ v ∈ Fintype.piFinset (fun _ : Fin 2 => Finset.range (dd + 1)),
            c (v 0) (v 1) * ∏ j, ((x j : ℝ)) ^ (v j)) := by
    rw [claim_eq5_pi2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [hmono]
    rw [wi_sum_Ico_int]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [wi_sum_Ico_int, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr (by rw [hLm]) fun t _ => ?_
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum] at hS
  have hprod : (∏ j, (((![Lx, Lm] : Fin 2 → ℕ) j : ℕ) : ℝ)) = (Lx : ℝ) * Lm := by
    simp [Fin.prod_univ_two]
  rw [← hprod] at hS
  obtain ⟨Q, hQ1, hQ, hd⟩ := H ![Lx, Lm] ![0, (p : ℤ)] T (fun v => c (v 0) (v 1)) hT
    (by intro j; fin_cases j <;> simpa)
    (by intro j; fin_cases j
        · simp
        · simpa using hp)
    hS ![i, l] (by intro j; fin_cases j <;> simpa) (by
      intro h0; apply hl0; simpa using congrFun h0 1)
  refine ⟨Q, hQ1, hQ, ?_⟩
  rw [mul_comm ((Lx : ℝ) ^ i)⁻¹]
  simpa [Fin.prod_univ_two] using hd

/-! ### The phase of one mode as a polynomial in `(x, M)` -/

theorem claim_eq5_eval (p : ℤ[X]) (dd : ℕ) (hp : p.natDegree ≤ dd) (x : ℤ) :
    ((p.eval x : ℤ) : ℝ) = ∑ i ∈ Finset.range (dd + 1), (p.coeff i : ℝ) * (x : ℝ) ^ i := by
  rw [Polynomial.eval_eq_sum_range' (n := dd + 1) (by omega)]
  push_cast; rfl

theorem claim_eq5_mono (dd r : ℕ) (hr : r ≤ dd) (a : ℕ → ℝ) (x M : ℝ) :
    ∑ i ∈ Finset.range (dd + 1), ∑ l ∈ Finset.range (dd + 1),
        (if r = l then a i else 0) * x ^ i * M ^ l
      = M ^ r * ∑ i ∈ Finset.range (dd + 1), a i * x ^ i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (by omega))]
  ring

theorem claim_eq5_lin {ι : Type*} (s : Finset ι) (dd : ℕ) (F : ι → ℕ → ℕ → ℝ)
    (G : ℕ → ℕ → ℝ) (x M : ℝ) :
    ∑ i ∈ Finset.range (dd + 1), ∑ l ∈ Finset.range (dd + 1),
        (∑ τ ∈ s, F τ i l + G i l) * x ^ i * M ^ l
      = ∑ τ ∈ s, ∑ i ∈ Finset.range (dd + 1), ∑ l ∈ Finset.range (dd + 1),
          F τ i l * x ^ i * M ^ l
        + ∑ i ∈ Finset.range (dd + 1), ∑ l ∈ Finset.range (dd + 1), G i l * x ^ i * M ^ l := by
  simp only [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
  exact Finset.sum_comm

/-- the coefficient of `x^i M^l` in the phase of the mode `n` plus the extra phase. -/
def claim_eq5_cf (ct : Ctx) (n : ct.active → ℤ) (h : ℕ) (v : ℤ) (i l : ℕ) : ℝ :=
  ∑ τ : ct.active, (if τ.1.1 = l then (n τ : ℝ) / (ct.b : ℝ) ^ τ.1.2.2 *
      ((hasseDeriv (τ.1.1 + τ.1.2.1) ct.P).coeff i : ℝ) else 0) +
    (if 2 = l then (v : ℝ) * (ct.b : ℝ) ^ (2 * ct.bd.a h) / (ct.b : ℝ) ^ ct.B *
      ((hasseDeriv 2 (derivative ct.P)).coeff i : ℝ) else 0)

theorem claim_eq5_phase (ct : Ctx) (hd2 : 2 ≤ ct.d) (n : ct.active → ℤ) (h : ℕ) (v : ℤ)
    (x M : ℕ) :
    ∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 x M + claim_eq5_psi ct h v x M
      = ∑ i ∈ Finset.range (ct.d + 1), ∑ l ∈ Finset.range (ct.d + 1),
          claim_eq5_cf ct n h v i l * (x : ℝ) ^ i * (M : ℝ) ^ l := by
  unfold claim_eq5_cf
  rw [claim_eq5_lin]
  congr 1
  · refine Finset.sum_congr rfl fun τ _ => ?_
    have hrj := claim_eq5_active_rj ct τ.1 τ.2
    rw [claim_eq5_mono _ _ (by omega)]
    unfold Ctx.phi
    have hdeg : (hasseDeriv (τ.1.1 + τ.1.2.1) ct.P).natDegree ≤ ct.d :=
      (natDegree_hasseDeriv_le _ _).trans (by unfold Ctx.d; omega)
    rw [claim_eq5_eval _ ct.d hdeg]
    have : ∑ i ∈ Finset.range (ct.d + 1), (n τ : ℝ) / (ct.b : ℝ) ^ τ.1.2.2 *
          ((hasseDeriv (τ.1.1 + τ.1.2.1) ct.P).coeff i : ℝ) * ((x : ℤ) : ℝ) ^ i
        = (n τ : ℝ) / (ct.b : ℝ) ^ τ.1.2.2 * ∑ i ∈ Finset.range (ct.d + 1),
          ((hasseDeriv (τ.1.1 + τ.1.2.1) ct.P).coeff i : ℝ) * ((x : ℤ) : ℝ) ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    push_cast at this ⊢
    rw [this]; ring
  · rw [claim_eq5_mono _ _ hd2]
    unfold claim_eq5_psi Ctx.q
    have hdeg : (hasseDeriv 2 (derivative ct.P)).natDegree ≤ ct.d :=
      (natDegree_hasseDeriv_le _ _).trans
        (by have := natDegree_derivative_le ct.P; unfold Ctx.d; omega)
    rw [claim_eq5_eval _ ct.d hdeg]
    have : ∑ i ∈ Finset.range (ct.d + 1), (v : ℝ) * (ct.b : ℝ) ^ (2 * ct.bd.a h) /
          (ct.b : ℝ) ^ ct.B * ((hasseDeriv 2 (derivative ct.P)).coeff i : ℝ) * ((x : ℤ) : ℝ) ^ i
        = (v : ℝ) * (ct.b : ℝ) ^ (2 * ct.bd.a h) / (ct.b : ℝ) ^ ct.B *
          ∑ i ∈ Finset.range (ct.d + 1),
            ((hasseDeriv 2 (derivative ct.P)).coeff i : ℝ) * ((x : ℤ) : ℝ) ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    push_cast at this ⊢
    rw [this, pow_mul]; ring

/-! ### Size facts at one scale -/

theorem claim_eq5_powle (b ν n : ℕ) (hb : 1 ≤ b) (t : ℝ) (h : (n : ℝ) ≤ t * ν) :
    (b : ℝ) ^ n ≤ ((b : ℝ) ^ ν) ^ t := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  rw [← Real.rpow_natCast (b : ℝ) n, ← Real.rpow_natCast (b : ℝ) ν, ← Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hb1 (by linarith [mul_comm (ν : ℝ) t])

theorem claim_eq5_powge (b ν n : ℕ) (hb : 1 ≤ b) (t : ℝ) (h : t * ν ≤ n) :
    ((b : ℝ) ^ ν) ^ t ≤ (b : ℝ) ^ n := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  rw [← Real.rpow_natCast (b : ℝ) n, ← Real.rpow_natCast (b : ℝ) ν, ← Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hb1 (by linarith [mul_comm (ν : ℝ) t])

theorem claim_eq5_digit_lt (m : ℕ) : ∀ (k : ℕ) (c : Fin k → ℕ), (∀ i, c i < m) →
    ∑ i : Fin k, c i * m ^ (i : ℕ) < m ^ k := by
  intro k
  induction k with
  | zero => intro c _; simp
  | succ k ih =>
    intro c hc
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i => c (Fin.castSucc i)) (fun i => hc _)
    simp only [Fin.coe_castSucc, Fin.val_last] at h1 ⊢
    have h2 := hc (Fin.last k)
    have h3 : (c (Fin.last k) + 1) * m ^ k ≤ m * m ^ k := Nat.mul_le_mul_right _ h2
    rw [pow_succ]
    nlinarith

theorem claim_eq5_digitSet_lt (m : ℕ) (E : Finset ℕ) (k : ℕ) (hE : ∀ x ∈ E, x < m)
    (e : ℕ) (he : e ∈ digitSet m E k) : e < m ^ k := by
  unfold digitSet at he
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 he
  rw [Fintype.mem_piFinset] at hc
  exact claim_eq5_digit_lt m k c (fun i => hE (c i) (hc i))

theorem claim_eq5_bot_ge (P : ℤ[X]) (pr : Prm) (ν : ℕ) (bd : Bands) (hB : BandsOK P pr ν bd) :
    ∀ h, h < bd.H → 2 * Aex ν ≤ bd.bot h := by
  obtain ⟨_, hbot, _, hcont, hlen⟩ := hB
  have hDl : 0 ≤ Dl P.natDegree pr := by unfold Dl lam; positivity
  intro h
  induction h with
  | zero => intro _; rw [hbot]
  | succ h ih =>
    intro hh
    rw [← hcont h hh]
    have h1 := (hlen h (by omega)).1
    have : (bd.bot h : ℝ) ≤ bd.top h := by
      have : 0 ≤ Dl P.natDegree pr * ν / 4 := by positivity
      linarith
    have : bd.bot h ≤ bd.top h := by exact_mod_cast this
    exact (ih (by omega)).trans this

theorem claim_eq5_p_ge (P : ℤ[X]) (pr : Prm) (ν : ℕ) (bd : Bands) (hB : BandsOK P pr ν bd) :
    ∀ h, h < bd.H → 2 * Aex ν ≤ bd.p h := by
  intro h hh
  have h1 := claim_eq5_bot_ge P pr ν bd hB h hh
  obtain ⟨_, _, _, _, hlen⟩ := hB
  obtain ⟨hl1, _, htp, _⟩ := hlen h hh
  have hDl : 0 ≤ Dl P.natDegree pr := by unfold Dl lam; positivity
  have : (bd.bot h : ℝ) ≤ bd.top h := by
    have : 0 ≤ Dl P.natDegree pr * ν / 4 := by positivity
    linarith
  have : bd.bot h ≤ bd.top h := by exact_mod_cast this
  omega

theorem claim_eq5_a_le (P : ℤ[X]) (pr : Prm) (ν : ℕ) (bd : Bands)
    (hE : HaightOK P.natDegree pr.m pr.E) (ha1 : lam P.natDegree ≤ pr.a0)
    (ha2 : pr.a0 ≤ 2 * lam P.natDegree) (hB : BandsOK P pr ν bd) :
    ∀ h, h < bd.H → (bd.a h : ℝ) ≤ 3 * lam P.natDegree * ν := by
  intro h hh
  obtain ⟨_, _, _, _, hlen⟩ := hB
  obtain ⟨_, _, _, _, l, _, _, e, he, e', _, _, hae⟩ := hlen h hh
  have hm : 1 ≤ pr.m := hE.1
  have hlt := claim_eq5_digitSet_lt pr.m pr.E pr.k hE.2.1 e he
  have hmk : (0 : ℝ) < (pr.m : ℝ) ^ pr.k := by
    have : (0 : ℝ) < pr.m := by exact_mod_cast hm
    positivity
  have hfrac : (e : ℝ) / (pr.m : ℝ) ^ pr.k ≤ 1 := by
    rw [div_le_one hmk]; exact_mod_cast hlt.le
  have hnn : 0 ≤ (pr.a0 + lam P.natDegree * e / (pr.m : ℝ) ^ pr.k) * ν := by
    have : 0 ≤ lam P.natDegree * e / (pr.m : ℝ) ^ pr.k := by
      unfold lam at *; positivity
    have : 0 ≤ pr.a0 := by linarith
    positivity
  rw [hae]
  refine (Nat.floor_le hnn).trans ?_
  have hν : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  have : lam P.natDegree * e / (pr.m : ℝ) ^ pr.k ≤ lam P.natDegree := by
    rw [mul_div_assoc]
    have : 0 ≤ lam P.natDegree := by unfold lam; positivity
    nlinarith
  nlinarith

theorem claim_eq5_slot2 (ct : Ctx) (τ : ℕ × ℕ × ℤ) (hτ : τ ∈ ct.active) (h2 : τ.1 = 2) :
    ∃ h', h' < ct.H ∧
      τ.2.2 = (ct.bd.p h' : ℤ) - 2 * (ct.bd.a h' : ℤ) - (τ.2.1 : ℤ) * ct.A := by
  unfold Ctx.active Ctx.slots at hτ
  obtain ⟨hs, -⟩ := Finset.mem_filter.1 hτ
  obtain ⟨rj, -, hrj⟩ := Finset.mem_biUnion.1 hs
  split_ifs at hrj with hc
  · obtain ⟨h', hh', hh⟩ := Finset.mem_biUnion.1 hrj
    obtain ⟨is, -, rfl⟩ := Finset.mem_image.1 hh
    simp only at h2 ⊢
    refine ⟨h', Finset.mem_range.1 hh', ?_⟩
    haveI : IsEmpty (Fin (rj.1 - 2)) := ⟨fun i => by have := i.2; omega⟩
    simp
  · simp at hrj

theorem claim_eq5_Dpos (ct : Ctx) (τ : ℕ × ℕ × ℤ) (hτ : τ ∈ ct.active) : 0 < τ.2.2 := by
  unfold Ctx.active at hτ; exact (Finset.mem_filter.1 hτ).2.1

/-- the weight terms on the `M² x^{d-3}` monomial (`r = 2`, `j ≤ 1`, `D ≥ A - 2a_h`). -/
theorem claim_eq5_wt (ct : Ctx) (hb : 1 ≤ ct.b) (hE : HaightOK ct.P.natDegree ct.pr.m ct.pr.E)
    (ha1 : lam ct.P.natDegree ≤ ct.pr.a0) (ha2 : ct.pr.a0 ≤ 2 * lam ct.P.natDegree)
    (hB : BandsOK ct.P ct.pr ct.ν ct.bd) (hlam : lam ct.P.natDegree ≤ 1 / 3000)
    (hd3 : 3 ≤ ct.P.natDegree) (n : ct.active → ℤ) (Nn Kw : ℝ) (hNn : 0 ≤ Nn)
    (hn : ∀ τ, |(n τ : ℝ)| ≤ Nn)
    (hKw : ∀ j, j < 2 → |(((ct.P.natDegree - 3 + (2 + j)).choose (2 + j) : ℕ) : ℝ) *
      (ct.P.coeff (ct.P.natDegree - 3 + (2 + j)) : ℝ)| ≤ Kw) (hKw0 : 0 ≤ Kw) :
    |∑ τ : ct.active, (if τ.1.1 = 2 then (n τ : ℝ) / (ct.b : ℝ) ^ τ.1.2.2 *
        ((hasseDeriv (τ.1.1 + τ.1.2.1) ct.P).coeff (ct.P.natDegree - 3) : ℝ) else 0)|
      ≤ (ct.active.card : ℝ) * (Nn * Kw * ct.b / ((ct.b : ℝ) ^ ct.ν) ^ (898 / 1000 : ℝ)) := by
  set X : ℝ := (ct.b : ℝ) ^ ct.ν with hX
  have hbR : (1 : ℝ) ≤ ct.b := by exact_mod_cast hb
  have hX0 : 0 < X := by positivity
  have rpos : ∀ s : ℝ, 0 < X ^ s := fun s => Real.rpow_pos_of_pos hX0 s
  have hterm : ∀ τ : ct.active, |(if τ.1.1 = 2 then (n τ : ℝ) / (ct.b : ℝ) ^ τ.1.2.2 *
      ((hasseDeriv (τ.1.1 + τ.1.2.1) ct.P).coeff (ct.P.natDegree - 3) : ℝ) else 0)|
      ≤ Nn * Kw * ct.b / X ^ (898 / 1000 : ℝ) := by
    intro τ
    have hbnd : 0 ≤ Nn * Kw * ct.b / X ^ (898 / 1000 : ℝ) := by positivity
    split_ifs with hr
    swap; · simpa using hbnd
    by_cases hj : 2 ≤ τ.1.2.1
    · have : (hasseDeriv (τ.1.1 + τ.1.2.1) ct.P).coeff (ct.P.natDegree - 3) = 0 := by
        rw [hasseDeriv_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
      rw [this]; simpa using hbnd
    · have hj1 : τ.1.2.1 ≤ 1 := by omega
      obtain ⟨h', hh', hD⟩ := claim_eq5_slot2 ct τ.1 τ.2 hr
      have hpge : 2 * Aex ct.ν ≤ ct.bd.p h' := claim_eq5_p_ge ct.P ct.pr ct.ν ct.bd hB h' hh'
      have hale := claim_eq5_a_le ct.P ct.pr ct.ν ct.bd hE ha1 ha2 hB h' hh'
      have hA1 : (0.9 : ℝ) * ct.ν < Aex ct.ν + 1 := Nat.lt_floor_add_one _
      have hDpos : 0 < τ.1.2.2 := claim_eq5_Dpos ct τ.1 τ.2
      have hνR : (0 : ℝ) ≤ ct.ν := Nat.cast_nonneg _
      have hDR : (898 / 1000 : ℝ) * ct.ν ≤ (τ.1.2.2 : ℝ) + 1 := by
        have hA : ct.A = Aex ct.ν := rfl
        rw [hD, hA]; push_cast
        have hj1' : ((τ.1.2.1 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hj1
        have h0A : (0 : ℝ) ≤ Aex ct.ν := Nat.cast_nonneg _
        have : ((τ.1.2.1 : ℕ) : ℝ) * (Aex ct.ν : ℝ) ≤ Aex ct.ν := by nlinarith
        have hp' : (2 : ℝ) * Aex ct.ν ≤ ct.bd.p h' := by exact_mod_cast hpge
        have hl3 : 3 * lam ct.P.natDegree * ct.ν ≤ 1 / 1000 * ct.ν := by nlinarith
        linarith
      have hDnat : τ.1.2.2 = ((τ.1.2.2).toNat : ℤ) := (Int.toNat_of_nonneg hDpos.le).symm
      have hbD : X ^ (898 / 1000 : ℝ) ≤ ct.b * (ct.b : ℝ) ^ τ.1.2.2 := by
        rw [hDnat, zpow_natCast]
        have := claim_eq5_powge ct.b ct.ν ((τ.1.2.2).toNat + 1) hb (898 / 1000) (by
          have e : (((τ.1.2.2).toNat : ℕ) : ℝ) = (τ.1.2.2 : ℝ) := by
            exact_mod_cast (Int.toNat_of_nonneg hDpos.le)
          push_cast; rw [e]; linarith)
        rw [pow_succ] at this; linarith [mul_comm (ct.b : ℝ) ((ct.b : ℝ) ^ (τ.1.2.2).toNat)]
      have hbDpos : 0 < (ct.b : ℝ) ^ τ.1.2.2 := zpow_pos (by linarith) _
      have hcoef : |((hasseDeriv (τ.1.1 + τ.1.2.1) ct.P).coeff (ct.P.natDegree - 3) : ℝ)| ≤ Kw := by
        rw [hasseDeriv_coeff, hr]; push_cast
        exact hKw _ (by omega)
      rw [abs_mul, abs_div, abs_of_pos hbDpos]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hbDpos (rpos _)]
      calc |(n τ : ℝ)| * |((hasseDeriv (τ.1.1 + τ.1.2.1) ct.P).coeff (ct.P.natDegree - 3) : ℝ)| *
            X ^ (898 / 1000 : ℝ)
          ≤ Nn * Kw * (ct.b * (ct.b : ℝ) ^ τ.1.2.2) := by
            apply mul_le_mul (mul_le_mul (hn τ) hcoef (abs_nonneg _) hNn) hbD
              (rpos _).le (by positivity)
        _ = Nn * Kw * ct.b * (ct.b : ℝ) ^ τ.1.2.2 := by ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun τ _ => hterm τ).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]

theorem claim_eq5_nfold_sum (S : Finset ℕ) :
    ∀ (n : ℕ) (f : Fin n → ℕ), (∀ i, f i ∈ S) → ∑ i, f i ∈ nfold S n := by
  intro n
  induction n with
  | zero => intro f _; simp [nfold]
  | succ n ih =>
    intro f hf
    rw [Fin.sum_univ_castSucc, nfold_succ_eq]
    exact Finset.mem_add.2 ⟨_, ih _ (fun i => hf _), _, hf _, rfl⟩

theorem claim_eq5_slot_spec (ct : Ctx) (τ : ℕ × ℕ × ℤ) (hτ : τ ∈ ct.active) :
    ∃ h, h < ct.H ∧ ∃ is : Fin (τ.1 - 2) → ℕ, (∀ i, is i < ct.H) ∧ 2 ≤ τ.1 ∧
      τ.1 + τ.2.1 ≤ ct.d ∧
      τ.2.2 = (ct.bd.p h : ℤ) - 2 * (ct.bd.a h : ℤ) - ∑ i, (ct.bd.a (is i) : ℤ)
        - (τ.2.1 : ℤ) * ct.A := by
  unfold Ctx.active Ctx.slots at hτ
  obtain ⟨hs, -⟩ := Finset.mem_filter.1 hτ
  obtain ⟨rj, -, hrj⟩ := Finset.mem_biUnion.1 hs
  split_ifs at hrj with hc
  · obtain ⟨h, hh, hh2⟩ := Finset.mem_biUnion.1 hrj
    obtain ⟨is, his, rfl⟩ := Finset.mem_image.1 hh2
    exact ⟨h, Finset.mem_range.1 hh, is,
      fun i => Finset.mem_range.1 (Fintype.mem_piFinset.1 his i), hc.1, hc.2, rfl⟩
  · simp at hrj

/-- the number of active triples (INT §4: `β ≪ 10^{-k}`): the triples are determined by
`(r, j, l, σ, rounding offset)` with `σ ∈ r E_k`. -/
theorem claim_eq5_count_gen (ct : Ctx)
    (hE : HaightOK ct.P.natDegree ct.pr.m ct.pr.E) (ha1 : lam ct.P.natDegree ≤ ct.pr.a0)
    (ha2 : ct.pr.a0 ≤ 2 * lam ct.P.natDegree) (hν : 2 ≤ ct.ν)
    (hB : BandsOK ct.P ct.pr ct.ν ct.bd) (hd : 3 ≤ ct.P.natDegree) :
    (ct.active.card : ℝ) ≤ claim_eq5_cntB ct.P.natDegree ct.pr.m ct.pr.E ct.pr.k := by
  set d := ct.P.natDegree with hdd
  set m := ct.pr.m with hmdef
  set k := ct.pr.k with hkdef
  set ν := ct.ν with hνdef
  set Dg := digitSet m ct.pr.E k with hDg
  set U := (Finset.range (d + 1)).biUnion (fun r => nfold Dg r) with hU
  set R := (Finset.range (d + 1)) ×ˢ ((Finset.range (d + 1)) ×ˢ
    ((Finset.Icc (0 : ℤ) (lmax d)) ×ˢ (U ×ˢ Finset.range (d + 1)))) with hR
  set lm := lam d with hlm
  set mk : ℝ := (m : ℝ) ^ k with hmk
  set g : ℕ × ℕ × ℤ × ℕ × ℕ → ℕ × ℕ × ℤ := fun t => (t.1, t.2.1,
    ⌈(ν : ℝ) * (2 * lm * t.2.2.1 - t.1 * ct.pr.a0 - lm * t.2.2.2.1 / mk - 0.9 * t.2.1)⌉
      + t.2.2.2.2) with hg
  have hm : 1 ≤ m := hE.1
  have hmk0 : 0 < mk := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hd3 : 3 ≤ d := hd
  have hlm0 : 0 < lm := by
    rw [hlm]; unfold lam
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  have hνR : (2 : ℝ) ≤ ν := by exact_mod_cast hν
  obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hB
  have hsub : ct.active ⊆ R.image g := by
    intro τ hτ
    obtain ⟨h, hh, is, his, hr2, hrj, hD⟩ := claim_eq5_slot_spec ct τ hτ
    have hrj' : τ.1 + τ.2.1 ≤ d := hrj
    obtain ⟨-, -, -, -, l, hl0, hll, e, he, e', he', hp, ha⟩ := hlen h hh
    have hrep : ∀ i, ∃ ei ∈ Dg, ct.bd.a (is i) =
        ⌊(ct.pr.a0 + lm * ei / mk) * ν⌋₊ := by
      intro i
      obtain ⟨-, -, -, -, _, _, _, ei, hei, _, _, _, hai⟩ := hlen (is i) (his i)
      exact ⟨ei, hei, hai⟩
    choose ef hef haf using hrep
    -- σ
    have h1 := claim_eq5_nfold_sum Dg (τ.1 - 2) ef hef
    have h2 : ∑ i, ef i + e' + e' ∈ nfold Dg (τ.1 - 2 + 1 + 1) := by
      rw [nfold_succ_eq, nfold_succ_eq]
      exact Finset.mem_add.2 ⟨_, Finset.mem_add.2 ⟨_, h1, _, he', rfl⟩, _, he', rfl⟩
    have e3 : τ.1 - 2 + 1 + 1 = τ.1 := by omega
    rw [e3] at h2
    set σ := ∑ i, ef i + e' + e' with hσ
    have hσU : σ ∈ U := Finset.mem_biUnion.2 ⟨τ.1, Finset.mem_range.2 (by
      have : τ.1 + τ.2.1 ≤ d := hrj
      omega), h2⟩
    -- real bounds
    have hA1 : 1 ≤ Aex ν := by
      unfold Aex; apply Nat.le_floor; push_cast; linarith
    have hpge := claim_eq5_p_ge ct.P ct.pr ct.ν ct.bd ⟨hH1, hbot, htop, hcont, hlen⟩ h hh
    set u : ℝ := 2 * lm * (l + ((e : ℝ) - e') / mk) * ν with hu
    have hA1' : 1 ≤ Aex ct.ν := hA1
    have hp0 : 0 < ct.bd.p h := by omega
    have hupos : 0 < u := by
      have : 0 < ⌈u⌉₊ := by rw [hu, ← hp]; exact hp0
      exact Nat.ceil_pos.1 this
    have hpu1 : u ≤ (ct.bd.p h : ℝ) := by rw [hp]; exact Nat.le_ceil _
    have hpu2 : (ct.bd.p h : ℝ) < u + 1 := by rw [hp]; exact Nat.ceil_lt_add_one hupos.le
    have hwnn : ∀ x : ℕ, 0 ≤ (ct.pr.a0 + lm * x / mk) * ν := by
      intro x
      exact mul_nonneg (add_nonneg (by linarith)
        (div_nonneg (mul_nonneg hlm0.le (Nat.cast_nonneg _)) hmk0.le)) (Nat.cast_nonneg _)
    have ha1' : (ct.bd.a h : ℝ) ≤ (ct.pr.a0 + lm * e / mk) * ν := by
      rw [ha]; exact Nat.floor_le (hwnn e)
    have ha2' : (ct.pr.a0 + lm * e / mk) * ν < (ct.bd.a h : ℝ) + 1 := by
      rw [ha]; exact Nat.lt_floor_add_one _
    have hsa1 : ∑ i, (ct.bd.a (is i) : ℝ) ≤ ∑ i, (ct.pr.a0 + lm * ef i / mk) * ν :=
      Finset.sum_le_sum fun i _ => by rw [haf i]; exact Nat.floor_le (hwnn _)
    have hsa2 : ∑ i, ((ct.pr.a0 + lm * ef i / mk) * ν - 1) ≤ ∑ i, (ct.bd.a (is i) : ℝ) :=
      Finset.sum_le_sum fun i _ => by
        have := Nat.lt_floor_add_one ((ct.pr.a0 + lm * (ef i : ℝ) / mk) * ν)
        rw [haf i]; linarith
    have hsw : ∑ i, (ct.pr.a0 + lm * ef i / mk) * ν
        = ((τ.1 : ℝ) - 2) * ct.pr.a0 * ν + lm * (∑ i, (ef i : ℝ)) / mk * ν := by
      have e1 : ∑ i, (ct.pr.a0 + lm * ef i / mk) * ν
          = ∑ _i : Fin (τ.1 - 2), ct.pr.a0 * ν + (lm / mk * ν) * ∑ i, (ef i : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub hr2]
      push_cast; ring
    have hsw2 : ∑ i, ((ct.pr.a0 + lm * ef i / mk) * ν - 1)
        = ∑ i, (ct.pr.a0 + lm * ef i / mk) * ν - ((τ.1 : ℝ) - 2) := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub hr2]; push_cast; ring
    have hAA1 : (ct.A : ℝ) ≤ 0.9 * ν := Nat.floor_le (by positivity)
    have hAA2 : 0.9 * (ν : ℝ) < ct.A + 1 := Nat.lt_floor_add_one _
    have hj0 : (0 : ℝ) ≤ τ.2.1 := Nat.cast_nonneg _
    have hjA1 : (τ.2.1 : ℝ) * ct.A ≤ τ.2.1 * (0.9 * ν) := mul_le_mul_of_nonneg_left hAA1 hj0
    have hjA2 : (τ.2.1 : ℝ) * (0.9 * ν) - τ.2.1 ≤ τ.2.1 * ct.A := by nlinarith
    have hDR : (τ.2.2 : ℝ) = ct.bd.p h - 2 * (ct.bd.a h : ℝ) - ∑ i, (ct.bd.a (is i) : ℝ)
        - τ.2.1 * ct.A := by
      rw [hD]; push_cast; ring
    set V : ℝ := (ν : ℝ) * (2 * lm * l - (τ.1 : ℝ) * ct.pr.a0 - lm * (σ : ℝ) / mk
      - 0.9 * τ.2.1) with hV
    have hVe : V = u - 2 * ((ct.pr.a0 + lm * e / mk) * ν)
        - ∑ i, (ct.pr.a0 + lm * ef i / mk) * ν - τ.2.1 * (0.9 * ν) := by
      rw [hsw, hV, hu, hσ]; push_cast; field_simp; ring
    have hlow : V ≤ τ.2.2 := by rw [hDR, hVe]; linarith
    have hrjR : (τ.1 : ℝ) + τ.2.1 ≤ d := by exact_mod_cast hrj
    have hup : (τ.2.2 : ℝ) < V + d + 1 := by
      rw [hDR, hVe]; rw [hsw2] at hsa2; linarith
    have ho1 : ⌈V⌉ ≤ τ.2.2 := Int.ceil_le.2 hlow
    have ho2 : τ.2.2 - ⌈V⌉ ≤ d := by
      have : (τ.2.2 : ℝ) < ⌈V⌉ + d + 1 := lt_of_lt_of_le hup (by linarith [Int.le_ceil V])
      have : τ.2.2 < ⌈V⌉ + d + 1 := by exact_mod_cast this
      omega
    rw [Finset.mem_image]
    refine ⟨(τ.1, τ.2.1, l, σ, (τ.2.2 - ⌈V⌉).toNat), ?_, ?_⟩
    · simp only [hR, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      refine ⟨by omega, by omega, ⟨hl0, hll⟩, hσU, by omega⟩
    · simp only [hg]
      rw [Int.toNat_of_nonneg (by omega)]
      ext <;> simp [hV]
  have hUc : U.card ≤ (d + 1) * (d * ((nfold ct.pr.E d).image (· % m)).card) ^ k := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ r ∈ Finset.range (d + 1), (nfold Dg r).card
        ≤ ∑ _r ∈ Finset.range (d + 1), (d * ((nfold ct.pr.E d).image (· % m)).card) ^ k :=
          Finset.sum_le_sum fun r hr => nfold_digitSet_card_le m d r k hm (by omega)
            ct.pr.E hE.2.1 hE.2.2.1 (by have := Finset.mem_range.1 hr; omega)
      _ = _ := by simp
  have hRc : R.card ≤ (d + 1) ^ 3 * (lmax d + 1).toNat * (d + 2) *
      (d * ((nfold ct.pr.E d).image (· % m)).card) ^ k := by
    simp only [hR, Finset.card_product, Finset.card_range, Int.card_Icc, sub_zero]
    calc (d + 1) * ((d + 1) * ((lmax d + 1).toNat * (U.card * (d + 1))))
        ≤ (d + 1) * ((d + 1) * ((lmax d + 1).toNat *
            ((d + 1) * (d * ((nfold ct.pr.E d).image (· % m)).card) ^ k * (d + 1)))) := by
          gcongr
      _ ≤ _ := by
          have : (d + 1) * ((d + 1) * ((lmax d + 1).toNat *
              ((d + 1) * (d * ((nfold ct.pr.E d).image (· % m)).card) ^ k * (d + 1))))
              = (d + 1) ^ 3 * (lmax d + 1).toNat * (d + 1) *
                (d * ((nfold ct.pr.E d).image (· % m)).card) ^ k := by ring
          rw [this]
          gcongr; omega
  calc (ct.active.card : ℝ) ≤ ((R.image g).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ (R.card : ℝ) := by exact_mod_cast Finset.card_image_le
    _ ≤ _ := by unfold claim_eq5_cntB; exact_mod_cast hRc

theorem claim_eq5_count (b : ℕ) (P : ℤ[X]) (pr : Prm) (ν : ℕ) (bd : Bands)
    (hE : HaightOK P.natDegree pr.m pr.E) (ha1 : lam P.natDegree ≤ pr.a0)
    (ha2 : pr.a0 ≤ 2 * lam P.natDegree) (hν : 2 ≤ ν) (hB : BandsOK P pr ν bd)
    (hd : 3 ≤ P.natDegree) :
    ((Ctx.mk b P pr ν bd).active.card : ℝ) ≤ claim_eq5_cntB P.natDegree pr.m pr.E pr.k :=
  claim_eq5_count_gen ⟨b, P, pr, ν, bd⟩ hE ha1 ha2 hν hB hd

set_option maxHeartbeats 1000000 in
/-- one Fourier mode: INT (3) on the `(x, M)` box applied to the `M² x^{d-3}` coefficient. -/
theorem claim_eq5_mode (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    ∃ τ0 : ℝ, 0 < τ0 ∧ ∀ pr : Prm, HaightOK P.natDegree pr.m pr.E →
      lam P.natDegree ≤ pr.a0 → pr.a0 ≤ 2 * lam P.natDegree →
      ∃ νm : ℕ, ∀ ν, νm ≤ ν → ∀ bd : Bands, BandsOK P pr ν bd →
        ∀ n : (Ctx.mk b P pr ν bd).active → ℤ,
        (∀ τ, (|n τ| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (1 / 10 : ℝ)) →
        ∀ h < bd.H, ∀ v : ℤ, v ≠ 0 → (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) →
        ‖∑ x ∈ Finset.range (4 * (Ctx.mk b P pr ν bd).Xn), ∑ M ∈ (Ctx.mk b P pr ν bd).Mset,
            Spec.e (∑ τ : (Ctx.mk b P pr ν bd).active,
                (n τ : ℝ) * (Ctx.mk b P pr ν bd).phi τ.1 x M +
              claim_eq5_psi (Ctx.mk b P pr ν bd) h v x M)‖
          ≤ (4 * (Ctx.mk b P pr ν bd).Xn : ℕ) * ((Ctx.mk b P pr ν bd).Mset.card : ℝ) *
              ((b : ℝ) ^ ν) ^ (-τ0) := by
  set d := P.natDegree with hdd
  obtain ⟨C, K, hC, hK, Hbox⟩ := claim_eq5_box2 d
  have hd3 : 3 ≤ d := hd
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  have hlam0 : 0 < lam d := by unfold lam; positivity
  have hlam1 : lam d ≤ 1 / 3000 := by
    unfold lam; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hμ0 : 0 < mu d := by unfold mu; split_ifs <;> [norm_num; exact hlam0]
  have hμ1 : mu d ≤ 1 / 20 := by unfold mu; split_ifs <;> [norm_num; linarith]
  set θ : ℝ := mu d / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 40 := by rw [hθ]; linarith
  refine ⟨θ / K, by positivity, ?_⟩
  intro pr hE ha1 ha2
  set cB := claim_eq5_cntB d pr.m pr.E pr.k with hcB
  have hcB1 : 1 ≤ cB := claim_eq5_cntB_one d pr.m pr.E pr.k (by omega) hE.2.2.1
  set Kw : ℝ := ∑ j ∈ Finset.range 2,
    |(((d - 3 + (2 + j)).choose (2 + j) : ℕ) : ℝ) * (P.coeff (d - 3 + (2 + j)) : ℝ)| with hKw
  have hKw0 : 0 ≤ Kw := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set c' : ℤ := (hasseDeriv 2 (derivative P)).coeff (d - 3) with hc'
  have hc'0 : c' ≠ 0 := by
    rw [hc', hasseDeriv_coeff, coeff_derivative, show d - 3 + 2 + 1 = d by omega]
    refine mul_ne_zero ?_ (mul_ne_zero ?_ ?_)
    · exact_mod_cast (Nat.choose_pos (by omega)).ne'
    · exact hlead.ne'
    · have : (0 : ℤ) < ((d - 3 + 2 : ℕ) : ℤ) + 1 := by positivity
      exact_mod_cast this.ne'
  have hc'1 : (1 : ℝ) ≤ |(c' : ℝ)| := by
    have := Int.one_le_abs hc'0
    rw [← Int.cast_abs]; exact_mod_cast this
  have hb1 : 1 ≤ b := by omega
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  obtain ⟨ν1, H1⟩ := claim_eq5_large b hb (θ / K) (by positivity) 2
  obtain ⟨ν2, H2⟩ := claim_eq5_large b hb (1 - θ) (by linarith) C
  obtain ⟨ν3, H3⟩ := claim_eq5_large b hb (mu d) hμ0 3
  obtain ⟨ν4, H4⟩ := claim_eq5_large b hb θ hθ0 (2 * C)
  obtain ⟨ν5, H5⟩ := claim_eq5_large b hb (298 / 1000) (by norm_num) (2 * cB * Kw * b)
  obtain ⟨ν6, H6⟩ := claim_eq5_large b hb (13 / 1000) (by norm_num) (4 * C * |(c' : ℝ)| * b)
  obtain ⟨ν7, H7⟩ := claim_eq5_large b hb (1 / 40) (by norm_num) (8 * C + 1)
  refine ⟨ν1 + ν2 + ν3 + ν4 + ν5 + ν6 + ν7 + 2, ?_⟩
  intro ν hν bd hB n hn h hh v hv0 hv
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hbR
  have hX0 : 0 < X := by linarith
  have hT2 : 2 ≤ X ^ (θ / K) := H1 ν (by omega)
  have hCX : C ≤ X ^ (1 - θ) := H2 ν (by omega)
  have hY3 : 3 ≤ X ^ (mu d) := H3 ν (by omega)
  have h2C : 2 * C ≤ X ^ θ := H4 ν (by omega)
  have hW5 : 2 * cB * Kw * b ≤ X ^ (298 / 1000 : ℝ) := H5 ν (by omega)
  have hW6 : 4 * C * |(c' : ℝ)| * b ≤ X ^ (13 / 1000 : ℝ) := H6 ν (by omega)
  have hW7 : 8 * C + 1 ≤ X ^ (1 / 40 : ℝ) := H7 ν (by omega)
  have hν2 : 2 ≤ ν := by omega
  have hνR : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  -- rpow helpers
  have rp : ∀ s t : ℝ, X ^ s * X ^ t = X ^ (s + t) := fun s t => (Real.rpow_add hX0 s t).symm
  have rmono : ∀ s t : ℝ, s ≤ t → X ^ s ≤ X ^ t := fun s t hst =>
    Real.rpow_le_rpow_of_exponent_le hX1 hst
  have rpos : ∀ s : ℝ, 0 < X ^ s := fun s => Real.rpow_pos_of_pos hX0 s
  -- B
  set bB : ℝ := (b : ℝ) ^ (Ctx.mk b P pr ν bd).B with hbB
  have hbB0 : 0 < bB := by positivity
  have hBhalf : bB ≤ X ^ (1 / 2 : ℝ) := by
    apply claim_eq5_powle b ν _ hb1
    show ((Bex d ν : ℕ) : ℝ) ≤ 1 / 2 * ν
    unfold Bex; split_ifs
    · exact (Nat.floor_le (by positivity)).trans (by nlinarith)
    · exact (Nat.floor_le (by positivity)).trans (by nlinarith)
  have hB3 : d = 3 → bB ≤ X ^ (1 / 20 : ℝ) := by
    intro h3
    apply claim_eq5_powle b ν _ hb1
    show ((Bex d ν : ℕ) : ℝ) ≤ 1 / 20 * ν
    unfold Bex; rw [if_pos h3]
    exact (Nat.floor_le (by positivity)).trans (by nlinarith)
  have hBlow : X ^ (1 / 20 : ℝ) ≤ b * bB := by
    have : X ^ (1 / 20 : ℝ) ≤ (b : ℝ) ^ ((Ctx.mk b P pr ν bd).B + 1) := by
      apply claim_eq5_powge b ν _ hb1
      show 1 / 20 * (ν : ℝ) ≤ ((Bex d ν + 1 : ℕ) : ℝ)
      push_cast
      unfold Bex; split_ifs
      · have := Nat.lt_floor_add_one ((0.05 : ℝ) * ν); nlinarith
      · have := Nat.lt_floor_add_one ((0.5 : ℝ) * ν); nlinarith
    rw [pow_succ] at this; linarith [mul_comm (b : ℝ) bB]
  -- the M-range
  set Y : ℝ := X ^ (mu d) with hY
  set p : ℕ := ⌈Y⌉₊ with hp
  set q : ℕ := ⌊2 * Y⌋₊ with hq
  have hMset : (Ctx.mk b P pr ν bd).Mset = Finset.Icc p q := rfl
  have hp1 : (p : ℝ) < Y + 1 := Nat.ceil_lt_add_one (by linarith)
  have hq1 : 2 * Y < q + 1 := Nat.lt_floor_add_one _
  have hpq : p ≤ q + 1 := by
    have : (p : ℝ) < (q : ℝ) + 1 + 1 := by linarith
    have : p < q + 2 := by exact_mod_cast this
    have : (p : ℝ) ≤ q := by
      have h1 : (p : ℝ) < q + 1 := by linarith
      have : p < q + 1 := by exact_mod_cast h1
      exact_mod_cast (by omega : p ≤ q)
    exact_mod_cast (by exact_mod_cast this : p ≤ q).trans (Nat.le_succ q)
  set Lr : ℕ := q + 1 - p with hLr
  have hLrR : (Lr : ℝ) = q + 1 - p := by rw [hLr]; push_cast [hpq]; ring
  have hLr_lo : Y / 2 ≤ (Lr : ℝ) := by rw [hLrR]; linarith
  have hcard : (Ctx.mk b P pr ν bd).Mset.card = Lr := by rw [hMset, Nat.card_Icc]
  set Lx : ℕ := 4 * (Ctx.mk b P pr ν bd).Xn with hLx
  have hLxR : (Lx : ℝ) = 4 * X := by rw [hLx]; unfold Ctx.Xn; push_cast; rfl
  -- box hypotheses
  set T : ℝ := X ^ (θ / K) with hT
  have hTK : T ^ K = X ^ θ := by
    rw [hT, ← Real.rpow_mul hX0.le]; congr 1; field_simp
  have hCT_Lx : C * T ^ K ≤ Lx := by
    rw [hTK, hLxR]
    have : C * X ^ θ ≤ X ^ (1 - θ) * X ^ θ :=
      mul_le_mul_of_nonneg_right hCX (rpos θ).le
    rw [rp] at this; simp only [sub_add_cancel, Real.rpow_one] at this; linarith
  have hCT_Lr : C * T ^ K ≤ Lr := by
    rw [hTK]
    have hYθ : Y = X ^ θ * X ^ θ := by rw [rp, hY]; congr 1; rw [hθ]; ring
    have : 2 * C * X ^ θ ≤ X ^ θ * X ^ θ := mul_le_mul_of_nonneg_right h2C (rpos θ).le
    linarith
  have hpLr : (p : ℝ) ≤ 2 * (Lr : ℝ) := by rw [hLrR]; linarith
  -- the coefficient of `x^{d-3} M^2`
  set cf : ℕ → ℕ → ℝ := claim_eq5_cf (Ctx.mk b P pr ν bd) n h v with hcf
  set G : ℝ := (v : ℝ) * (b : ℝ) ^ (2 * bd.a h) / bB * (c' : ℝ) with hG
  set wt : ℝ := ∑ τ : (Ctx.mk b P pr ν bd).active, (if τ.1.1 = 2 then (n τ : ℝ) / (b : ℝ) ^ τ.1.2.2 *
      ((hasseDeriv (τ.1.1 + τ.1.2.1) P).coeff (d - 3) : ℝ) else 0) with hwt
  have hcfe : cf (d - 3) 2 = wt + G := by
    rw [hcf, claim_eq5_cf, if_pos rfl]
  have hv1 : (1 : ℝ) ≤ |(v : ℝ)| := by
    have := Int.one_le_abs hv0
    rw [← Int.cast_abs]; exact_mod_cast this
  have hvX : |(v : ℝ)| ≤ X ^ (1 / 100 : ℝ) := by
    have e : (1 / 100 : ℝ) = 0.01 := by norm_num
    rw [e]; exact hv
  have ha_le := claim_eq5_a_le P pr ν bd hE ha1 ha2 hB h hh
  have hba1 : (1 : ℝ) ≤ (b : ℝ) ^ (2 * bd.a h) := one_le_pow₀ hbR
  have hba2 : (b : ℝ) ^ (2 * bd.a h) ≤ X ^ (1 / 500 : ℝ) := by
    apply claim_eq5_powle b ν _ hb1
    push_cast; nlinarith
  have hGlo : 1 / bB ≤ |G| := by
    rw [hG, abs_mul, abs_div, abs_mul, abs_of_pos hbB0, abs_of_pos (by positivity : (0:ℝ) < (b : ℝ) ^ (2 * bd.a h))]
    rw [div_le_iff₀ hbB0]
    have : 1 ≤ |(v : ℝ)| * (b : ℝ) ^ (2 * bd.a h) := by nlinarith
    field_simp
    nlinarith
  have hGhi : |G| ≤ X ^ (1 / 100 : ℝ) * X ^ (1 / 500 : ℝ) * |(c' : ℝ)| / bB := by
    rw [hG, abs_mul, abs_div, abs_mul, abs_of_pos hbB0, abs_of_pos (by positivity : (0:ℝ) < (b : ℝ) ^ (2 * bd.a h))]
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hbB0.le
    have := mul_le_mul hvX hba2 (by positivity) (rpos _).le
    nlinarith [abs_nonneg (c' : ℝ)]
  -- the weight terms
  have hwt : |wt| ≤ cB * (X ^ (1 / 10 : ℝ) * Kw * b / X ^ (898 / 1000 : ℝ)) := by
    have h0 := claim_eq5_wt (Ctx.mk b P pr ν bd) hb1 hE ha1 ha2 hB hlam1 hd3 n
      (X ^ (1 / 10 : ℝ)) Kw (rpos _).le
      (fun τ => hn τ)
      (fun j hj => by
        rw [hKw]
        exact Finset.single_le_sum (f := fun j => |(((d - 3 + (2 + j)).choose (2 + j) : ℕ) : ℝ) *
          (P.coeff (d - 3 + (2 + j)) : ℝ)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 hj))
      hKw0
    refine h0.trans ?_
    exact mul_le_mul_of_nonneg_right (claim_eq5_count b P pr ν bd hE ha1 ha2 hν2 hB hd)
      (by positivity)
  have hwt2 : |wt| ≤ 1 / (2 * bB) := by
    refine hwt.trans ?_
    have key : 2 * cB * Kw * b * X ^ (1 / 10 : ℝ) * X ^ (1 / 2 : ℝ) ≤ X ^ (898 / 1000 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hW5 (rpos (1 / 10 + 1 / 2 : ℝ)).le
      rw [rp, ← rp (1 / 10) (1 / 2)] at this
      have e : (298 / 1000 : ℝ) + (1 / 10 + 1 / 2) = 898 / 1000 := by norm_num
      rw [e] at this; linarith [mul_assoc (2 * cB * Kw * b) (X ^ (1 / 10 : ℝ)) (X ^ (1 / 2 : ℝ))]
    rw [mul_div_assoc', div_le_div_iff₀ (rpos _) (by positivity)]
    have : 2 * cB * Kw * b * X ^ (1 / 10 : ℝ) * bB ≤ 2 * cB * Kw * b * X ^ (1 / 10 : ℝ) * X ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hBhalf (by positivity)
    nlinarith
  have hcf_lo : 1 / (2 * bB) ≤ |cf (d - 3) 2| := by
    rw [hcfe]
    have := abs_sub_abs_le_abs_sub G (-wt)
    rw [abs_neg, sub_neg_eq_add, add_comm G wt] at this
    have e : 1 / (2 * bB) = 1 / bB - 1 / (2 * bB) := by field_simp; ring
    linarith
  have hcf_hi : |cf (d - 3) 2| ≤ 2 * |G| := by
    rw [hcfe]
    have e : 1 / (2 * bB) ≤ 1 / bB := by
      apply one_div_le_one_div_of_le hbB0; linarith
    linarith [abs_add_le wt G]
  -- contradiction from the inverse theorem
  by_contra hcon
  push_neg at hcon
  have hS : ((Lx : ℝ) * (Lr : ℝ)) / T ≤
      ‖∑ x ∈ Finset.range Lx, ∑ M ∈ Finset.Icc p q,
        Spec.e (∑ i ∈ Finset.range (d + 1), ∑ l ∈ Finset.range (d + 1),
          cf i l * (x : ℝ) ^ i * (M : ℝ) ^ l)‖ := by
    have hrw : ∑ x ∈ Finset.range Lx, ∑ M ∈ Finset.Icc p q,
          Spec.e (∑ i ∈ Finset.range (d + 1), ∑ l ∈ Finset.range (d + 1),
            cf i l * (x : ℝ) ^ i * (M : ℝ) ^ l)
        = ∑ x ∈ Finset.range (4 * (Ctx.mk b P pr ν bd).Xn), ∑ M ∈ (Ctx.mk b P pr ν bd).Mset,
            Spec.e (∑ τ : (Ctx.mk b P pr ν bd).active, (n τ : ℝ) * (Ctx.mk b P pr ν bd).phi τ.1 x M + claim_eq5_psi (Ctx.mk b P pr ν bd) h v x M) := by
      rw [hMset]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
      rw [claim_eq5_phase (Ctx.mk b P pr ν bd) (by show 2 ≤ P.natDegree; omega) n h v x M]
      rfl
    rw [hrw]
    refine le_trans (le_of_eq ?_) hcon.le
    rw [hcard, hT, div_eq_mul_inv, ← Real.rpow_neg hX0.le]
  obtain ⟨Q, hQ1, hQ, hdist⟩ := Hbox Lx p q T cf hT2 hCT_Lx hCT_Lr hpLr hS (d - 3) 2
    (by omega) (by omega) (by norm_num)
  rw [hTK] at hQ hdist
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  -- `Q cf` is small
  have hsmall : |(Q : ℝ) * cf (d - 3) 2| ≤ 1 / 2 := by
    rw [abs_mul, Nat.abs_cast]
    have h1 : 1 / bB ≤ b / X ^ (1 / 20 : ℝ) := by
      rw [div_le_div_iff₀ hbB0 (rpos _)]; linarith
    have hXθ : X ^ θ ≤ X ^ (1 / 40 : ℝ) := rmono _ _ hθ1
    calc (Q : ℝ) * |cf (d - 3) 2| ≤ (C * X ^ θ) * (2 * (X ^ (1 / 100 : ℝ) * X ^ (1 / 500 : ℝ) *
          |(c' : ℝ)| / bB)) :=
          mul_le_mul hQ (hcf_hi.trans (by linarith)) (abs_nonneg _) (by positivity)
      _ = 2 * C * |(c' : ℝ)| * (X ^ θ * X ^ (1 / 100 : ℝ) * X ^ (1 / 500 : ℝ)) * (1 / bB) := by ring
      _ ≤ 2 * C * |(c' : ℝ)| * (X ^ (1 / 40 : ℝ) * X ^ (1 / 100 : ℝ) * X ^ (1 / 500 : ℝ)) *
            (b / X ^ (1 / 20 : ℝ)) := by
          gcongr
      _ = 2 * C * |(c' : ℝ)| * b * X ^ (37 / 1000 : ℝ) / X ^ (1 / 20 : ℝ) := by
          have e : X ^ (1 / 40 : ℝ) * X ^ (1 / 100 : ℝ) * X ^ (1 / 500 : ℝ) = X ^ (37 / 1000 : ℝ) := by
            rw [rp, rp]; congr 1; norm_num
          rw [e]; ring
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ (rpos (1 / 20 : ℝ))]
          have e : X ^ (1 / 20 : ℝ) = X ^ (13 / 1000 : ℝ) * X ^ (37 / 1000 : ℝ) := by
            rw [rp]; congr 1; norm_num
          rw [e]
          have := mul_le_mul_of_nonneg_right hW6 (rpos (37 / 1000 : ℝ)).le
          linarith
  have hdl : |cf (d - 3) 2| ≤ dist1 ((Q : ℝ) * cf (d - 3) 2) := by
    rw [ib_dist1_eq_abs _ hsmall, abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_left (abs_nonneg _) hQR
  have hmain : 1 / (2 * bB) ≤ C * X ^ θ * (((Lx : ℝ) ^ (d - 3))⁻¹ * ((Lr : ℝ) ^ 2)⁻¹) :=
    hcf_lo.trans (hdl.trans hdist)
  have hLx1 : X ^ (d - 3) ≤ (Lx : ℝ) ^ (d - 3) :=
    pow_le_pow_left₀ hX0.le (by rw [hLxR]; linarith) _
  have hY0 : 0 < Y := by positivity
  have hLr2 : Y ^ 2 / 4 ≤ (Lr : ℝ) ^ 2 := by
    have h0 : 0 ≤ Y / 2 := by positivity
    calc Y ^ 2 / 4 = (Y / 2) ^ 2 := by ring
      _ ≤ (Lr : ℝ) ^ 2 := pow_le_pow_left₀ h0 hLr_lo 2
  have hX3 : 0 < X ^ (d - 3) := by positivity
  have hfin : X ^ (d - 3) * Y ^ 2 ≤ 8 * C * X ^ θ * bB := by
    have hLxp : 0 < (Lx : ℝ) ^ (d - 3) := lt_of_lt_of_le hX3 hLx1
    have hLrp : 0 < (Lr : ℝ) ^ 2 := lt_of_lt_of_le (by positivity) hLr2
    have hpos : 0 < (Lx : ℝ) ^ (d - 3) * (Lr : ℝ) ^ 2 := mul_pos hLxp hLrp
    have e1 : C * X ^ θ * (((Lx : ℝ) ^ (d - 3))⁻¹ * ((Lr : ℝ) ^ 2)⁻¹)
        = C * X ^ θ / ((Lx : ℝ) ^ (d - 3) * (Lr : ℝ) ^ 2) := by
      rw [div_eq_mul_inv, mul_inv]
    rw [e1, le_div_iff₀ hpos] at hmain
    have h2 : (Lx : ℝ) ^ (d - 3) * (Lr : ℝ) ^ 2 ≤ 2 * bB * (C * X ^ θ) := by
      have h := mul_le_mul_of_nonneg_left hmain (by positivity : (0 : ℝ) ≤ 2 * bB)
      rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h
    have h3 : X ^ (d - 3) * (Y ^ 2 / 4) ≤ (Lx : ℝ) ^ (d - 3) * (Lr : ℝ) ^ 2 :=
      mul_le_mul hLx1 hLr2 (by positivity) hLxp.le
    linarith
  have hY2 : Y ^ 2 = X ^ (2 * mu d) := by
    rw [hY, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; congr 1; push_cast; ring
  rw [hY2] at hfin
  rcases eq_or_lt_of_le hd3 with h3 | h4
  · -- d = 3
    have hdd3 : d = 3 := h3.symm
    have hbB3 := hB3 hdd3
    have hμ3 : mu d = 1 / 20 := by unfold mu; rw [if_pos hdd3]; norm_num
    have hθ3 : θ = 1 / 40 := by rw [hθ, hμ3]; norm_num
    rw [hμ3, hθ3] at hfin
    have hd0 : d - 3 = 0 := by omega
    rw [hd0, pow_zero, one_mul] at hfin
    have h5 : X ^ (2 * (1 / 20) : ℝ) ≤ 8 * C * X ^ (1 / 40 : ℝ) * X ^ (1 / 20 : ℝ) :=
      hfin.trans (mul_le_mul_of_nonneg_left hbB3 (by positivity))
    rw [mul_assoc, rp] at h5
    have e : X ^ (2 * (1 / 20) : ℝ) = X ^ (1 / 40 : ℝ) * X ^ (1 / 40 + 1 / 20 : ℝ) := by
      rw [rp]; congr 1; norm_num
    rw [e] at h5
    have h6 := le_of_mul_le_mul_right h5 (rpos (1 / 40 + 1 / 20 : ℝ))
    linarith
  · -- d ≥ 4
    have hX1' : X ≤ X ^ (d - 3) := by
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ (d - 3) := pow_le_pow_right₀ hX1 (by omega)
    have hY1 : 1 ≤ X ^ (2 * mu d) := Real.one_le_rpow hX1 (by positivity)
    have hXθ : X ^ θ ≤ X ^ (1 / 40 : ℝ) := rmono _ _ hθ1
    have h5 : X ≤ 8 * C * X ^ (1 / 40 : ℝ) * X ^ (1 / 2 : ℝ) := by
      have a1 : X ≤ X ^ (d - 3) * X ^ (2 * mu d) :=
        calc X ≤ X ^ (d - 3) := hX1'
          _ = X ^ (d - 3) * 1 := (mul_one _).symm
          _ ≤ X ^ (d - 3) * X ^ (2 * mu d) := mul_le_mul_of_nonneg_left hY1 hX3.le
      have a2 : 8 * C * X ^ θ * bB ≤ 8 * C * X ^ (1 / 40 : ℝ) * X ^ (1 / 2 : ℝ) := by
        gcongr
      linarith
    rw [mul_assoc, rp] at h5
    have e : X = X ^ (1 / 40 : ℝ) * X ^ (1 / 40 + 1 / 2 : ℝ) * X ^ (18 / 40 : ℝ) := by
      rw [rp, rp, show (1 / 40 + (1 / 40 + 1 / 2) + 18 / 40 : ℝ) = 1 by norm_num, Real.rpow_one]
    have h6 : X ^ (1 / 40 : ℝ) * X ^ (1 / 40 + 1 / 2 : ℝ) ≤ X := by
      calc X ^ (1 / 40 : ℝ) * X ^ (1 / 40 + 1 / 2 : ℝ)
          ≤ X ^ (1 / 40 : ℝ) * X ^ (1 / 40 + 1 / 2 : ℝ) * X ^ (18 / 40 : ℝ) :=
            le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hX1 (by norm_num))
        _ = X := e.symm
    have h7 := le_of_mul_le_mul_right (h6.trans h5) (rpos (1 / 40 + 1 / 2 : ℝ))
    linarith

set_option maxHeartbeats 2000000 in
/-- the per-scale estimate: for `k` with `10 d Δ cntB ≤ β0` the bound (5) (before dividing by
`Z ≥ 1`) holds at all large scales, for every band family with `BandsOK`. -/
theorem claim_eq5_scale (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    ∃ β0 : ℝ, 0 < β0 ∧ ∀ pr : Prm, HaightOK P.natDegree pr.m pr.E →
      lam P.natDegree ≤ pr.a0 → pr.a0 ≤ 2 * lam P.natDegree → 1 ≤ pr.k →
      10 * P.natDegree * (2 * lam P.natDegree / (pr.m : ℝ) ^ pr.k) *
          claim_eq5_cntB P.natDegree pr.m pr.E pr.k ≤ β0 →
      ∃ c1 : ℝ, 0 < c1 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ bd : Bands,
        BandsOK P pr ν bd → 1 ≤ (Ctx.mk b P pr ν bd).Z 1 →
        ∀ h < (Ctx.mk b P pr ν bd).H, ∀ v : ℤ, v ≠ 0 →
        (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) →
        ‖∑ x ∈ Finset.range (4 * (Ctx.mk b P pr ν bd).Xn), ∑ M ∈ (Ctx.mk b P pr ν bd).Mset,
            ((Ctx.mk b P pr ν bd).jw x M : ℂ) *
            Spec.e (v * ((Ctx.mk b P pr ν bd).q h M : ℝ) ^ 2 *
              (((hasseDeriv 2 (derivative P)).eval (x : ℤ) : ℤ) : ℝ) /
                (b : ℝ) ^ (Ctx.mk b P pr ν bd).B)‖
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1) := by
  obtain ⟨τ0, hτ0, Hmode⟩ := claim_eq5_mode b hb P hd hlead
  refine ⟨min (τ0 / 2) (1 / 40), by positivity, ?_⟩
  intro pr hE ha1 ha2 hk hβ
  obtain ⟨νm, Hm⟩ := Hmode pr hE ha1 ha2
  set β0 : ℝ := min (τ0 / 2) (1 / 40) with hβ0def
  have hβ0a : β0 ≤ τ0 / 2 := min_le_left _ _
  have hβ0b : β0 ≤ 1 / 40 := min_le_right _ _
  have hβ00 : 0 < β0 := by positivity
  set d := P.natDegree with hdd
  set Δ : ℝ := 2 * lam d / (pr.m : ℝ) ^ pr.k with hΔ
  set cB := claim_eq5_cntB d pr.m pr.E pr.k with hcB
  have hm : 1 ≤ pr.m := hE.1
  have hcB1 : 1 ≤ cB := claim_eq5_cntB_one d pr.m pr.E pr.k (by omega) hE.2.2.1
  have hΔ0 : 0 < Δ := by
    rw [hΔ]; unfold lam
    have : (0 : ℝ) < pr.m := by exact_mod_cast hm
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  have hdΔ : 10 * d * Δ ≤ β0 := by
    have : 10 * (d : ℝ) * Δ * 1 ≤ 10 * d * Δ * cB :=
      mul_le_mul_of_nonneg_left hcB1 (by positivity)
    linarith
  obtain ⟨ν1, hν1⟩ := claim_eq5_large b hb (20 * Δ) (by positivity) 2
  obtain ⟨ν2, hν2⟩ := claim_eq5_large b hb (1 / 10) (by norm_num) 2
  refine ⟨min (1 / 40) (τ0 / 2), by positivity, 2 * cB + 1, by positivity,
    max νm (max ν1 (max ν2 2)), ?_⟩
  intro ν hν bd hB hZ h hh v hv0 hv
  have hνm : νm ≤ ν := le_trans (le_max_left _ _) hν
  have hν1' : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hν2' : ν2 ≤ ν := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hν
  have hν3 : 2 ≤ ν := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hν
  set ct : Ctx := ⟨b, P, pr, ν, bd⟩ with hct
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hX0 : 0 < X := by linarith
  have hXΔ : 2 ≤ X ^ (20 * Δ) := hν1 ν hν1'
  have hX10 : 2 ≤ X ^ (1 / 10 : ℝ) := hν2 ν hν2'
  have hcard : ((ct.active.card : ℕ) : ℝ) ≤ cB := claim_eq5_count b P pr ν bd hE ha1 ha2 hν3 hB hd
  -- exponents of the tents
  set ex : ct.active → ℝ := fun τ => 10 * ((τ.1.1 : ℝ) + τ.1.2.1) * Δ with hex
  have hex1 : ∀ τ : ct.active, 20 * Δ ≤ ex τ ∧ ex τ ≤ 10 * d * Δ := by
    intro τ
    obtain ⟨h1, h2⟩ := claim_eq5_active_rj ct τ.1 τ.2
    have h1' : (2 : ℝ) ≤ τ.1.1 := by exact_mod_cast h1
    have h2' : (τ.1.1 : ℝ) + τ.1.2.1 ≤ d := by exact_mod_cast h2
    have h3 : (0 : ℝ) ≤ τ.1.2.1 := Nat.cast_nonneg _
    constructor
    · simp only [hex]; nlinarith
    · simp only [hex]; nlinarith
  set σ : ct.active → ℝ := fun τ => 1 * ct.sig τ.1 with hσ
  have hσe : ∀ τ : ct.active, σ τ = X ^ (-(ex τ)) := fun τ => by
    simp only [hσ, one_mul]; rfl
  have hσ0 : ∀ τ, 0 < σ τ := fun τ => by rw [hσe]; exact Real.rpow_pos_of_pos hX0 _
  have hσinv : ∀ τ, (σ τ)⁻¹ = X ^ (ex τ) := fun τ => by
    rw [hσe, Real.rpow_neg hX0.le, inv_inv]
  have hσ1 : ∀ τ, σ τ ≤ 1 / 2 := fun τ => by
    have h2 : 2 ≤ X ^ (ex τ) :=
      hXΔ.trans (Real.rpow_le_rpow_of_exponent_le hX1 (hex1 τ).1)
    have := hσinv τ
    have hp := hσ0 τ
    rw [← this] at h2
    rw [le_div_iff₀ (by norm_num)]
    have : σ τ * (σ τ)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
    nlinarith
  have hσle : ∀ τ, (σ τ)⁻¹ ≤ X ^ β0 := fun τ => by
    rw [hσinv]
    exact Real.rpow_le_rpow_of_exponent_le hX1 ((hex1 τ).2.trans
      (by have : (10 * d * Δ) ≤ β0 := hdΔ; linarith))
  -- the product of all inverse widths
  have hprod : ∏ τ, (σ τ)⁻¹ ≤ X ^ β0 := by
    simp_rw [hσinv]
    rw [← Real.rpow_sum_of_pos hX0]
    apply Real.rpow_le_rpow_of_exponent_le hX1
    calc ∑ τ, ex τ ≤ ∑ _τ : ct.active, 10 * (d : ℝ) * Δ :=
          Finset.sum_le_sum fun τ _ => (hex1 τ).2
      _ = (ct.active.card : ℝ) * (10 * d * Δ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      _ ≤ cB * (10 * d * Δ) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ β0 := by linarith
  have hsumsq : ∑ τ, (σ τ)⁻¹ ^ 2 ≤ cB * (X ^ β0) ^ 2 := by
    calc ∑ τ, (σ τ)⁻¹ ^ 2 ≤ ∑ _τ : ct.active, (X ^ β0) ^ 2 :=
          Finset.sum_le_sum fun τ _ =>
            pow_le_pow_left₀ (inv_nonneg.2 (hσ0 τ).le) (hσle τ) 2
      _ = (ct.active.card : ℝ) * (X ^ β0) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      _ ≤ cB * (X ^ β0) ^ 2 := mul_le_mul_of_nonneg_right hcard (by positivity)
  -- truncation level
  set N : ℕ := ⌊X ^ (1 / 10 : ℝ)⌋₊ with hN
  have hNlt : X ^ (1 / 10 : ℝ) < N + 1 := Nat.lt_floor_add_one _
  have hNle : (N : ℝ) ≤ X ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < N + 1 := by linarith
    have : (0 : ℝ) < N := by linarith
    exact_mod_cast this
  have hNinv : (1 : ℝ) / N ≤ 2 * X ^ (-(1 / 10 : ℝ)) := by
    rw [Real.rpow_neg hX0.le, div_le_iff₀ (by exact_mod_cast hN1)]
    have hp : 0 < X ^ (1 / 10 : ℝ) := by positivity
    rw [mul_assoc, mul_comm, mul_assoc]
    have : X ^ (1 / 10 : ℝ) ≤ 2 * N := by linarith
    calc (1 : ℝ) = (X ^ (1 / 10 : ℝ))⁻¹ * X ^ (1 / 10 : ℝ) := by field_simp
      _ ≤ (X ^ (1 / 10 : ℝ))⁻¹ * (2 * N) := by gcongr
      _ = _ := by ring
  set eb : ℝ := (∑ τ, (σ τ)⁻¹ ^ 2) / N * ∏ τ, (σ τ)⁻¹ with heb
  have heb : eb ≤ 2 * cB * X ^ (-(1 / 40 : ℝ)) := by
    have e1 : eb ≤ (cB * (X ^ β0) ^ 2) * (2 * X ^ (-(1 / 10 : ℝ))) * X ^ β0 := by
      rw [heb, div_eq_mul_one_div]
      apply mul_le_mul _ hprod (Finset.prod_nonneg fun τ _ => (inv_nonneg.2 (hσ0 τ).le))
        (by positivity)
      exact mul_le_mul hsumsq hNinv (by positivity) (by positivity)
    have e2 : (X ^ β0) ^ 2 * X ^ (-(1 / 10 : ℝ)) * X ^ β0 ≤ X ^ (-(1 / 40 : ℝ)) := by
      rw [sq, ← Real.rpow_add hX0, ← Real.rpow_add hX0, ← Real.rpow_add hX0]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    calc eb ≤ _ := e1
      _ = 2 * cB * ((X ^ β0) ^ 2 * X ^ (-(1 / 10 : ℝ)) * X ^ β0) := by ring
      _ ≤ 2 * cB * X ^ (-(1 / 40 : ℝ)) := by gcongr
  -- the Fourier expansion at each point
  set box := Fintype.piFinset (fun _ : ct.active => Finset.Icc (-(N : ℤ)) N) with hbox
  set a : (ct.active → ℤ) → ℝ := fun n => ∏ τ, ptentCoeff (σ τ) (n τ) with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => Finset.prod_nonneg fun τ _ => ptentCoeff_nonneg _ _
  have hmass : ∑ n ∈ box, a n ≤ X ^ β0 := (claim_eq5_mass σ hσ0 hσ1 N).trans hprod
  set Tr : ℤ → ℕ → ℂ := fun x M =>
    ∑ n ∈ box, (a n : ℂ) * Spec.e (∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 x M) with hTr
  have hW : ∀ (x : ℤ) (M : ℕ), ‖((ct.W 1 x M : ℝ) : ℂ) - Tr x M‖ ≤ eb := by
    intro x M
    have hWp : ct.W 1 x M = ∏ τ : ct.active, ptent (σ τ) (ct.phi τ.1 x M) := by
      unfold Ctx.W
      rw [← Finset.prod_coe_sort]
    rw [hWp]
    exact claim_eq5_trunc σ (fun τ => ct.phi τ.1 x M) hσ0 hσ1 N hN1
  -- the modes
  have hnb : ∀ n ∈ box, ∀ τ, (|n τ| : ℝ) ≤ X ^ (1 / 10 : ℝ) := by
    intro n hn τ
    have := Fintype.mem_piFinset.1 hn τ
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 this
    have : |n τ| ≤ (N : ℤ) := abs_le.2 ⟨h1, h2⟩
    have : (|n τ| : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
    linarith
  set K : ℝ := ((4 * ct.Xn : ℕ) : ℝ) * (ct.Mset.card : ℝ) with hK
  have hK0 : 0 ≤ K := by positivity
  have hmode : ∀ n ∈ box, ‖∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
      Spec.e (∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 x M + claim_eq5_psi ct h v x M)‖
      ≤ K * X ^ (-τ0) := fun n hn =>
    Hm ν hνm bd hB n (hnb n hn) h hh v hv0 hv
  -- the main sum
  set S : ℂ := ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
      ((ct.W 1 x M : ℝ) : ℂ) * Spec.e (claim_eq5_psi ct h v x M) with hS
  have hsplit : S = ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        (((ct.W 1 x M : ℝ) : ℂ) - Tr x M) * Spec.e (claim_eq5_psi ct h v x M) +
      ∑ n ∈ box, (a n : ℂ) * ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        Spec.e (∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 x M + claim_eq5_psi ct h v x M) := by
    have hTe : ∀ (x : ℤ) (M : ℕ), Tr x M * Spec.e (claim_eq5_psi ct h v x M) =
        ∑ n ∈ box, (a n : ℂ) *
          Spec.e (∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 x M + claim_eq5_psi ct h v x M) := by
      intro x M
      rw [hTr, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [H4.e_add]; ring
    have h2 : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        Tr x M * Spec.e (claim_eq5_psi ct h v x M) =
        ∑ n ∈ box, (a n : ℂ) * ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
          Spec.e (∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 x M + claim_eq5_psi ct h v x M) := by
      simp_rw [hTe, Finset.mul_sum]
      have hc : ∀ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ∑ n ∈ box, (a n : ℂ) *
            Spec.e (∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 (x : ℤ) M +
              claim_eq5_psi ct h v (x : ℤ) M)
          = ∑ n ∈ box, ∑ M ∈ ct.Mset, (a n : ℂ) *
            Spec.e (∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 (x : ℤ) M +
              claim_eq5_psi ct h v (x : ℤ) M) := fun x _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hc]
      exact Finset.sum_comm
    rw [← h2, hS, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun M _ => ?_
    ring
  have hSb : ‖S‖ ≤ K * (2 * cB * X ^ (-(1 / 40 : ℝ))) + X ^ β0 * (K * X ^ (-τ0)) := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ x ∈ Finset.range (4 * ct.Xn), ‖∑ M ∈ ct.Mset,
            (((ct.W 1 x M : ℝ) : ℂ) - Tr x M) * Spec.e (claim_eq5_psi ct h v x M)‖
          ≤ ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, eb := by
            refine Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun M _ => ?_)
            rw [norm_mul, H4.norm_e, mul_one]; exact hW x M
        _ = K * eb := by
            rw [Finset.sum_const, Finset.sum_const, Finset.card_range, hK]
            simp only [nsmul_eq_mul]; push_cast; ring
        _ ≤ K * (2 * cB * X ^ (-(1 / 40 : ℝ))) := mul_le_mul_of_nonneg_left heb hK0
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ box, ‖(a n : ℂ) * ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset,
            Spec.e (∑ τ : ct.active, (n τ : ℝ) * ct.phi τ.1 x M + claim_eq5_psi ct h v x M)‖
          ≤ ∑ n ∈ box, a n * (K * X ^ (-τ0)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha0 n)]
            exact mul_le_mul_of_nonneg_left (hmode n hn) (ha0 n)
        _ = (∑ n ∈ box, a n) * (K * X ^ (-τ0)) := by rw [Finset.sum_mul]
        _ ≤ X ^ β0 * (K * X ^ (-τ0)) :=
            mul_le_mul_of_nonneg_right hmass (by positivity)
  -- back to the normalized weight
  have hZ0 : 0 < ct.Z 1 := by linarith
  have hgoal : ∑ x ∈ Finset.range (4 * ct.Xn), ∑ M ∈ ct.Mset, ((ct.jw x M : ℝ) : ℂ) *
        Spec.e (v * (ct.q h M : ℝ) ^ 2 *
          (((hasseDeriv 2 (derivative P)).eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ ct.B)
      = (((ct.Z 1 * K)⁻¹ : ℝ) : ℂ) * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    have hx' : (0 : ℤ) ≤ (x : ℤ) ∧ (x : ℤ) < 4 * (ct.Xn : ℤ) := by
      have := Finset.mem_range.1 hx
      constructor
      · positivity
      · exact_mod_cast this
    have hj : ct.jw x M = ct.W 1 x M * (ct.Z 1 * K)⁻¹ := by
      unfold Ctx.jw Ctx.Wext
      rw [if_pos hx', hK]
      push_cast
      field_simp
    rw [hj]
    unfold claim_eq5_psi
    push_cast
    ring
  rw [hgoal, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hZK : (ct.Z 1 * K)⁻¹ * K ≤ 1 := by
    rcases eq_or_lt_of_le hK0 with h0 | h0
    · rw [← h0]; simp
    · rw [mul_inv, mul_assoc, inv_mul_cancel₀ h0.ne', mul_one]
      exact inv_le_one_of_one_le₀ hZ
  have hc1 : X ^ (-(1 / 40 : ℝ)) ≤ X ^ (-(min (1 / 40) (τ0 / 2))) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by
      have := min_le_left (1 / 40 : ℝ) (τ0 / 2); linarith)
  have hc2 : X ^ β0 * X ^ (-τ0) ≤ X ^ (-(min (1 / 40) (τ0 / 2))) := by
    rw [← Real.rpow_add hX0]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by
      have := min_le_right (1 / 40 : ℝ) (τ0 / 2); linarith)
  have hfin : ‖S‖ ≤ K * ((2 * cB + 1) * X ^ (-(min (1 / 40) (τ0 / 2)))) := by
    refine hSb.trans ?_
    have : K * (2 * cB * X ^ (-(1 / 40 : ℝ))) + X ^ β0 * (K * X ^ (-τ0))
        = K * (2 * cB * X ^ (-(1 / 40 : ℝ)) + X ^ β0 * X ^ (-τ0)) := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ hK0
    have h2cB : 0 ≤ 2 * cB := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hc1 h2cB]
  calc (ct.Z 1 * K)⁻¹ * ‖S‖ ≤ (ct.Z 1 * K)⁻¹ * (K * ((2 * cB + 1) *
          X ^ (-(min (1 / 40) (τ0 / 2))))) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = ((ct.Z 1 * K)⁻¹ * K) * ((2 * cB + 1) * X ^ (-(min (1 / 40) (τ0 / 2)))) := by ring
    _ ≤ 1 * ((2 * cB + 1) * X ^ (-(min (1 / 40) (τ0 / 2)))) :=
        mul_le_mul_of_nonneg_right hZK (by positivity)
    _ = _ := one_mul _

theorem claim_eq5_proof (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ c1 : ℝ, 0 < c1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ h < (cts ν).H, ∀ v : ℤ, v ≠ 0 →
        (|v| : ℝ) ≤ ((b : ℝ) ^ ν) ^ (0.01 : ℝ) →
        ‖∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, ((cts ν).jw x M : ℂ) *
            Spec.e (v * ((cts ν).q h M : ℝ) ^ 2 *
              (((hasseDeriv 2 (derivative P)).eval (x : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ (cts ν).B)‖
          ≤ C * ((b : ℝ) ^ ν) ^ (-c1))) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨β0, hβ0, Hs⟩ := claim_eq5_scale b hb P hd hlead
  obtain ⟨k1, hk1⟩ := claim_eq5_kchoice P.natDegree m E (by omega) hE β0 hβ0
  obtain ⟨k2, hk2⟩ := claim_eq4 b hb P hd hlead m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  refine ⟨max k1 (max k2 1), fun k hk hl => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk2 k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk) hl
  refine ⟨η0, hη0, fun η1 h1 h2 => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 h1 h2
  refine ⟨χ0, hχ0, fun χ hχ hχ' => ?_⟩
  intro ν1 bands hbands
  obtain ⟨_, _, _, _, ν0', hZ⟩ := G χ hχ hχ' ν1 bands hbands
  obtain ⟨c1, hc1, C, hC, ν0, Hν⟩ := Hs ⟨m, E, a0, k, CP, η1, χ⟩ hE ha1 ha2
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)
    (hk1 k (le_trans (le_max_left _ _) hk))
  refine ⟨c1, hc1, C, hC, max ν0 (max ν0' ν1), fun ν hν => ?_⟩
  exact Hν ν (le_trans (le_max_left _ _) hν) (bands ν)
    (hbands ν (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν))
    (hZ ν (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν)).2.2

example : type_of% @claim_eq5_proof = type_of% @claim_eq5 := rfl

end

end H4.Int
