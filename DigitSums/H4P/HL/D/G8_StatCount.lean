import DigitSums.H4P.HL.D.Case1
import DigitSums.H4P.HL.D.G8_ZeroCount

/-!
# Node G8 (Case 1 of `lem:grh-L2`, v7.1 l.240 and l.250): zero counts from the local count

From the named input `Inputs.RvM_LocalCount` (`G8_ZeroCount.lean`: zeros with `|γ − t| < 1`
number `≪ log(r(|t|+2))`, with multiplicity) we prove, by covering with unit windows:

* `rvm_interval`: for `a ≤ b`, the nontrivial zeros with `a ≤ γ ≤ b` are finitely many and,
  with multiplicity, number `≤ C (b − a + 2) log(r (max |a| |b| + 3))` (each zero is put in the
  window `[k, k+1)`, `k = ⌊γ⌋ ∈ [⌊a⌋, ⌊b⌋]`, which lies in `|γ − k| < 1`);
* `rvm_window` (the form used by G9, l.250): for `U ≥ 0`, the zeros with `|γ − T₀| ≤ U` number
  `≤ C (2U + 2) log(r(|T₀| + U + 3))`;
* `g8_statCount : Case1.G8_StatCount` (l.240, `|𝒵| ≪ T L`), from `RvM_LocalCount`.
-/

open Set
open H4P.SpecHL
open scoped Real

namespace H4P.HL.D.Case1

open H4P.HL.C3

/-- The nontrivial zeros of `L(s, χ)` with `a ≤ Im ρ ≤ b`. -/
def ZBox {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (a b : ℝ) : Set ℂ :=
  {ρ | ρ ∈ NTZ χ ∧ a ≤ ρ.im ∧ ρ.im ≤ b}

/-- The unit window `{ρ ∈ NTZ χ : |Im ρ − t| < 1}` of `Inputs.RvM_LocalCount`. -/
def ZWin {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (t : ℝ) : Set ℂ :=
  {ρ | ρ ∈ NTZ χ ∧ |ρ.im - t| < 1}

/-- **Zero count in an interval (covering by unit windows).** -/
theorem rvm_interval (hR : Inputs.RvM_LocalCount) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
      ∀ a b : ℝ, a ≤ b →
        (ZBox χ a b).Finite ∧
          ∑ᶠ ρ ∈ ZBox χ a b, (mult χ ρ : ℝ) ≤
            C * (b - a + 2) * Real.log ((r : ℝ) * (max |a| |b| + 3)) := by
  obtain ⟨C₀, hC₀⟩ := hR
  refine ⟨|C₀|, abs_nonneg _, ?_⟩
  intro r _ χ hχ a b hab
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  set M := max |a| |b| with hM
  have hM0 : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
  have hW : ∀ k : ℤ, (ZWin χ (k : ℝ)).Finite ∧
      ∑ᶠ ρ ∈ ZWin χ (k : ℝ), (mult χ ρ : ℝ) ≤ C₀ * Real.log ((r : ℝ) * (|(k : ℝ)| + 2)) :=
    fun k => hC₀ r χ hχ k
  set I : Finset ℤ := Finset.Icc ⌊a⌋ ⌊b⌋ with hI
  -- every zero of the box lies in the window of `⌊γ⌋`
  have hmaps : ∀ ρ ∈ ZBox χ a b, ⌊ρ.im⌋ ∈ I ∧ ρ ∈ ZWin χ (⌊ρ.im⌋ : ℝ) := by
    intro ρ hρ
    obtain ⟨hn, h1, h2⟩ := hρ
    refine ⟨Finset.mem_Icc.mpr ⟨Int.floor_le_floor h1, Int.floor_le_floor h2⟩, hn, ?_⟩
    have := Int.floor_le ρ.im
    have := Int.lt_floor_add_one ρ.im
    rw [abs_lt]; constructor <;> linarith
  have hsub : ZBox χ a b ⊆ ⋃ k ∈ (I : Set ℤ), ZWin χ (k : ℝ) := by
    intro ρ hρ
    obtain ⟨hk, hw⟩ := hmaps ρ hρ
    exact mem_biUnion (Finset.mem_coe.mpr hk) hw
  have hfin : (ZBox χ a b).Finite :=
    ((Finset.finite_toSet I).biUnion (fun k _ => (hW k).1)).subset hsub
  refine ⟨hfin, ?_⟩
  -- the window bound, uniformly for `k ∈ I`
  have hlogpos : 0 ≤ Real.log ((r : ℝ) * (M + 3)) :=
    Real.log_nonneg (by nlinarith)
  have hk : ∀ k ∈ I, ∑ᶠ ρ ∈ ZWin χ (k : ℝ), (mult χ ρ : ℝ) ≤
      |C₀| * Real.log ((r : ℝ) * (M + 3)) := by
    intro k hkI
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hkI
    have hka : (k : ℝ) ≥ a - 1 := by
      have : (⌊a⌋ : ℝ) ≤ k := by exact_mod_cast hk1
      have := Int.lt_floor_add_one a
      linarith
    have hkb : (k : ℝ) ≤ b := by
      have : (k : ℝ) ≤ ⌊b⌋ := by exact_mod_cast hk2
      have := Int.floor_le b
      linarith
    have hkM : |(k : ℝ)| ≤ M + 1 := by
      have ha := le_max_left |a| |b|
      have hb := le_max_right |a| |b|
      have := neg_abs_le a
      have := le_abs_self b
      rw [abs_le]; constructor <;> linarith
    have hl0 : 0 ≤ Real.log ((r : ℝ) * (|(k : ℝ)| + 2)) :=
      Real.log_nonneg (by have := abs_nonneg (k : ℝ); nlinarith)
    calc ∑ᶠ ρ ∈ ZWin χ (k : ℝ), (mult χ ρ : ℝ) ≤ C₀ * Real.log ((r : ℝ) * (|(k : ℝ)| + 2)) :=
          (hW k).2
      _ ≤ |C₀| * Real.log ((r : ℝ) * (|(k : ℝ)| + 2)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hl0
      _ ≤ |C₀| * Real.log ((r : ℝ) * (M + 3)) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply Real.log_le_log (by have := abs_nonneg (k : ℝ); nlinarith)
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          linarith
  -- fibre the box over `k = ⌊γ⌋`
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  rw [← Finset.sum_fiberwise_of_maps_to (s := hfin.toFinset) (t := I) (g := fun ρ => ⌊ρ.im⌋)
    (fun ρ hρ => (hmaps ρ (hfin.mem_toFinset.mp hρ)).1)]
  have hfib : ∀ k ∈ I, ∑ ρ ∈ hfin.toFinset with ⌊ρ.im⌋ = k, (mult χ ρ : ℝ) ≤
      |C₀| * Real.log ((r : ℝ) * (M + 3)) := by
    intro k hkI
    refine le_trans ?_ (hk k hkI)
    rw [finsum_mem_eq_finite_toFinset_sum _ (hW k).1]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ
      rw [(hW k).1.mem_toFinset]
      have := (hmaps ρ (hfin.mem_toFinset.mp hρ.1)).2
      rw [hρ.2] at this; exact this
    · intro _ _ _; positivity
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
  have hcard : (((⌊b⌋ + 1 - ⌊a⌋).toNat : ℕ) : ℝ) ≤ b - a + 2 := by
    have hle : ⌊a⌋ ≤ ⌊b⌋ := Int.floor_le_floor hab
    have h0 : 0 ≤ ⌊b⌋ + 1 - ⌊a⌋ := by omega
    have : (((⌊b⌋ + 1 - ⌊a⌋).toNat : ℕ) : ℝ) = ((⌊b⌋ + 1 - ⌊a⌋ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
    rw [this]; push_cast
    have := Int.floor_le b
    have := Int.lt_floor_add_one a
    linarith
  have hY : 0 ≤ |C₀| * Real.log ((r : ℝ) * (M + 3)) := mul_nonneg (abs_nonneg _) hlogpos
  calc (((⌊b⌋ + 1 - ⌊a⌋).toNat : ℕ) : ℝ) * (|C₀| * Real.log ((r : ℝ) * (M + 3)))
      ≤ (b - a + 2) * (|C₀| * Real.log ((r : ℝ) * (M + 3))) :=
        mul_le_mul_of_nonneg_right hcard hY
    _ = |C₀| * (b - a + 2) * Real.log ((r : ℝ) * (M + 3)) := by ring

/-- **Zero count in a window `|γ − T₀| ≤ U` (the form of l.250, used by G9).** -/
theorem rvm_window (hR : Inputs.RvM_LocalCount) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), χ.IsPrimitive →
      ∀ T₀ U : ℝ, 0 ≤ U →
        {ρ | ρ ∈ NTZ χ ∧ |ρ.im - T₀| ≤ U}.Finite ∧
          ∑ᶠ ρ ∈ {ρ | ρ ∈ NTZ χ ∧ |ρ.im - T₀| ≤ U}, (mult χ ρ : ℝ) ≤
            C * (2 * U + 2) * Real.log ((r : ℝ) * (|T₀| + U + 3)) := by
  obtain ⟨C, hC0, hC⟩ := rvm_interval hR
  refine ⟨C, hC0, fun r _ χ hχ T₀ U hU => ?_⟩
  have hset : {ρ | ρ ∈ NTZ χ ∧ |ρ.im - T₀| ≤ U} = ZBox χ (T₀ - U) (T₀ + U) := by
    ext ρ; simp only [ZBox, mem_ofPred_eq, abs_le]
    constructor
    · rintro ⟨h, h1, h2⟩; exact ⟨h, by linarith, by linarith⟩
    · rintro ⟨h, h1, h2⟩; exact ⟨h, by linarith, by linarith⟩
  have hM : max |T₀ - U| |T₀ + U| ≤ |T₀| + U := by
    apply max_le
    · calc |T₀ - U| ≤ |T₀| + |U| := abs_sub _ _
        _ = |T₀| + U := by rw [abs_of_nonneg hU]
    · calc |T₀ + U| ≤ |T₀| + |U| := abs_add_le _ _
        _ = |T₀| + U := by rw [abs_of_nonneg hU]
  rw [hset]
  obtain ⟨hfin, hsum⟩ := hC r χ hχ (T₀ - U) (T₀ + U) (by linarith)
  refine ⟨hfin, hsum.trans ?_⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have hM0 : 0 ≤ max |T₀ - U| |T₀ + U| := le_trans (abs_nonneg _) (le_max_left _ _)
  have hlog : Real.log ((r : ℝ) * (max |T₀ - U| |T₀ + U| + 3)) ≤
      Real.log ((r : ℝ) * (|T₀| + U + 3)) :=
    Real.log_le_log (by nlinarith) (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have e : T₀ + U - (T₀ - U) + 2 = 2 * U + 2 := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hlog (by positivity)

/-- **Node G8, first use (l.240): `|𝒵| ≪ T L`**, from the Riemann–von Mangoldt local count. -/
theorem g8_statCount (hR : Inputs.RvM_LocalCount) : G8_StatCount := by
  intro A hA δ hδ
  obtain ⟨C, hC0, hC⟩ := rvm_interval hR
  have hB := expB_pos (by linarith : (0 : ℝ) ≤ A)
  refine ⟨C * (20 * π + 2) * (expB A + 35), ?_⟩
  intro X V q lam hF r _ χ hχ hrq
  obtain ⟨hL1, -, -, hsT, hlam1, -⟩ := far_facts hA hF
  have hX : 2 ≤ X := hF.1
  have hqB : (q : ℝ) ≤ Real.log X ^ expB A := hF.2.2.2.2.1
  set L := Real.log X with hL
  set T := X * |lam| with hT
  have hXpos : 0 < X := by linarith
  have hsX1 : 1 ≤ Real.sqrt X := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hT1 : 1 ≤ T := le_trans hsX1 hsT
  have hTX : T ≤ X := by
    rw [hT]; calc X * |lam| ≤ X * 1 := mul_le_mul_of_nonneg_left hlam1 hXpos.le
      _ = X := mul_one X
  have hpi := Real.pi_pos
  have hsub : Zst χ X lam ⊆ ZBox χ (-(10 * π * T)) (10 * π * T) := by
    rintro ρ ⟨hn, -, -, h2⟩
    exact ⟨hn, by have := neg_abs_le ρ.im; linarith, by have := le_abs_self ρ.im; linarith⟩
  obtain ⟨hfin, hsum⟩ := hC r χ hχ (-(10 * π * T)) (10 * π * T) (by nlinarith)
  have hZfin : (Zst χ X lam).Finite := hfin.subset hsub
  refine ⟨hZfin, ?_⟩
  classical
  have hmono : ∑ᶠ ρ ∈ Zst χ X lam, (mult χ ρ : ℝ) ≤ ∑ᶠ ρ ∈ ZBox χ (-(10 * π * T)) (10 * π * T),
      (mult χ ρ : ℝ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hZfin, finsum_mem_eq_finite_toFinset_sum _ hfin]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Set.Finite.toFinset_subset_toFinset.mpr hsub
    · intro _ _ _; positivity
  refine hmono.trans (hsum.trans ?_)
  -- arithmetic: `(20πT + 2) log(r(10πT + 3)) ≤ (20π + 2)(B + 6) T L`
  have hTpos : 0 < 10 * π * T := by positivity
  have hmax : max |-(10 * π * T)| |10 * π * T| = 10 * π * T := by
    rw [abs_neg, max_self, abs_of_pos hTpos]
  rw [hmax]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have hrq' : (r : ℝ) ≤ q := by exact_mod_cast hrq
  have hLpos : 0 < L := by linarith
  have hlogL : Real.log L ≤ L := by have := Real.log_le_sub_one_of_pos hLpos; linarith
  have hlog : Real.log ((r : ℝ) * (10 * π * T + 3)) ≤ (expB A + 35) * L := by
    have h1 : (r : ℝ) * (10 * π * T + 3) ≤ L ^ expB A * (35 * X) := by
      apply mul_le_mul (hrq'.trans hqB) _ (by positivity) (by positivity)
      have : π < 3.2 := by linarith [Real.pi_lt_d2]
      nlinarith
    have hLB : 0 < L ^ expB A := Real.rpow_pos_of_pos hLpos _
    calc Real.log ((r : ℝ) * (10 * π * T + 3)) ≤ Real.log (L ^ expB A * (35 * X)) :=
          Real.log_le_log (by positivity) h1
      _ = expB A * Real.log L + Real.log 35 + L := by
          rw [Real.log_mul hLB.ne' (by positivity), Real.log_rpow hLpos,
            Real.log_mul (by norm_num) hXpos.ne']; ring
      _ ≤ expB A * L + 35 * L := by
          have h35 : Real.log 35 ≤ 34 := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 35 by norm_num); linarith
          nlinarith
      _ = (expB A + 35) * L := by ring
  have hlog0 : 0 ≤ Real.log ((r : ℝ) * (10 * π * T + 3)) :=
    Real.log_nonneg (by nlinarith)
  have hlen : 10 * π * T - -(10 * π * T) + 2 ≤ (20 * π + 2) * T := by nlinarith
  calc C * (10 * π * T - -(10 * π * T) + 2) * Real.log ((r : ℝ) * (10 * π * T + 3))
      ≤ C * ((20 * π + 2) * T) * ((expB A + 35) * L) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hlen hC0) hlog hlog0
        exact mul_nonneg hC0 (by positivity)
    _ = C * (20 * π + 2) * (expB A + 35) * (X * |lam|) * L := by rw [hT]; ring

end H4P.HL.D.Case1

#print axioms H4P.HL.D.Case1.rvm_interval
#print axioms H4P.HL.D.Case1.rvm_window
#print axioms H4P.HL.D.Case1.g8_statCount
