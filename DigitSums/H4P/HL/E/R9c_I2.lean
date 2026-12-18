import DigitSums.H4P.HL.E.R9c_DMT
import DigitSums.H4P.HL.E.R9_Requested

/-!
# Node R9 (Duet E seat r9c): request I2 (`TZ18_Thm3_5`) is a theorem

`R9_Requested.lean` transcribed the dense model theorem [TZ18, Theorem 3.5] (RTTV 2008, Thm 1.1)
as the NEW INPUT REQUEST I2 (`TZ18_Thm3_5`). Here it is PROVED from the finite dense model
theorem `R9c.dmt_set` (Hahn–Banach + Weierstrass), with a diagonal argument in the accuracy.
The model is even `0 ≤ f' ≤ 1` (the transcription allows `1 + o(1)`).

So request I2 can be withdrawn: nothing in the R9 line needs it as an Input.
-/

open Finset Filter

namespace H4P.HL.E.R9c

open H4P.HL.E.R9.Requested

theorem avg_univ_eq_ex {X : Type} [Fintype X] (g : X → ℝ) : avg univ g = ex g := by
  unfold avg ex; rw [card_univ]

/-- **[TZ18, Theorem 3.5] (request I2), PROVED.** -/
theorem tz18_thm3_5 : TZ18_Thm3_5 := by
  intro Nn _hNn ν Fam hν0 _hνavg ⟨e₀, he₀, hFam⟩ hprod f hf
  -- the finite dense model theorem at accuracy `1/(m+1)`
  have hd := fun m : ℕ => dmt_set.{0} (1 / ((m : ℝ) + 1)) (by positivity)
  choose K η hη H using hd
  choose e he using hprod
  -- thresholds
  have hev : ∀ m, ∀ᶠ n in atTop, (∀ k ∈ range (K m + 1), e k n ≤ η m) ∧ |e₀ n| ≤ 1 := by
    intro m
    refine Eventually.and ((eventually_all_finset _).2 fun k _ => ?_) ?_
    · exact (he k).1 (Iic_mem_nhds (hη m))
    · filter_upwards [he₀ (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num)
        (show (0 : ℝ) < 1 by norm_num))] with n hn
      exact abs_le.mpr hn
  choose n0 hn0 using fun m => eventually_atTop.mp (hev m)
  -- the model at stage `m`
  have step : ∀ m n, n0 m ≤ n → ∃ f' : Fin (Nn n) → ℝ, (∀ x, 0 ≤ f' x ∧ f' x ≤ 1) ∧
      ∀ g ∈ Fam n, |avg univ (fun x => (f n x - f' x) * g x)| ≤ 2 / ((m : ℝ) + 1) := by
    intro m n hmn
    obtain ⟨hek, he0n⟩ := hn0 m n hmn
    set s : ℝ := 1 + |e₀ n| with hs
    have hs1 : 1 ≤ s := by have := abs_nonneg (e₀ n); linarith
    have hs0 : 0 < s := by linarith
    have hs2 : s ≤ 2 := by linarith
    set Φ : Set (Fin (Nn n) → ℝ) := {φ | ∃ g ∈ Fam n, φ = fun x => g x / s} with hΦ
    have hgs : ∀ g ∈ Fam n, ∀ x, 0 ≤ g x ∧ g x ≤ s := by
      intro g hg x
      obtain ⟨h1, h2⟩ := hFam n g hg x
      exact ⟨h1, h2.trans (by linarith [le_abs_self (e₀ n)])⟩
    have hΦb : ∀ φ ∈ Φ, ∀ x, |φ x| ≤ 1 := by
      rintro φ ⟨g, hg, rfl⟩ x
      obtain ⟨h1, h2⟩ := hgs g hg x
      rw [abs_of_nonneg (div_nonneg h1 hs0.le), div_le_one hs0]; exact h2
    have hcorr : ∀ k ≤ K m, ∀ c : Fin k → Fin (Nn n) → ℝ, (∀ l, c l ∈ Φ) →
        |ex (fun x => (ν n x - 1) * ∏ l, c l x)| ≤ η m := by
      intro k hk c hc
      choose g hg hcg using hc
      have heq : ∀ x, (ν n x - 1) * ∏ l, c l x = (s ^ k)⁻¹ * ((∏ l, g l x) * (ν n x - 1)) := by
        intro x
        rw [show (∏ l, c l x) = ∏ l, (g l x / s) from prod_congr rfl fun l _ => by rw [hcg l],
          prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
        field_simp
      rw [ex_congr heq, ex_const_mul, abs_mul, abs_of_pos (by positivity), ← avg_univ_eq_ex]
      have hb := (he k).2 n g hg
      have hk' : e k n ≤ η m := hek k (mem_range.mpr (Nat.lt_succ_of_le hk))
      have hsk : 1 ≤ s ^ k := one_le_pow₀ hs1
      calc (s ^ k)⁻¹ * |avg univ fun x => (∏ l, g l x) * (ν n x - 1)| ≤ 1 * e k n :=
            mul_le_mul (inv_le_one_of_one_le₀ hsk) hb (abs_nonneg _) zero_le_one
        _ ≤ η m := by rw [one_mul]; exact hk'
    obtain ⟨f', hf'box, hf'⟩ := H m (Fin (Nn n)) Φ (ν n) (fun _ => 1) (f n) hΦb
      (fun _ => ⟨zero_le_one, le_refl _⟩) (hf n) hcorr
    refine ⟨f', hf'box, fun g hg => ?_⟩
    have h1 := hf' (fun x => g x / s) ⟨g, hg, rfl⟩
    rw [avg_univ_eq_ex]
    have heq : ex (fun x => (f n x - f' x) * g x) =
        s * ex (fun x => (f n x - f' x) * (g x / s)) := by
      rw [← ex_const_mul]; exact ex_congr fun x => by field_simp
    rw [heq, abs_mul, abs_of_pos hs0]
    calc s * |ex (fun x => (f n x - f' x) * (g x / s))| ≤ 2 * (1 / ((m : ℝ) + 1)) :=
          mul_le_mul hs2 h1 (abs_nonneg _) zero_le_two
      _ = 2 / ((m : ℝ) + 1) := by ring
  -- diagonalisation
  set M : ℕ → ℕ := fun n => Nat.findGreatest (fun m => ∀ m' ≤ m, n0 m' ≤ n) n with hM
  have hMspec : ∀ n, n0 0 ≤ n → n0 (M n) ≤ n := by
    intro n hn
    have := Nat.findGreatest_spec (P := fun m => ∀ m' ≤ m, n0 m' ≤ n) (Nat.zero_le n)
      (fun m' hm' => by rw [Nat.le_zero.mp hm']; exact hn)
    exact this (M n) le_rfl
  have hMtop : Tendsto M atTop atTop := by
    rw [tendsto_atTop]
    intro m
    rw [eventually_atTop]
    refine ⟨max m (∑ m' ∈ range (m + 1), n0 m'), fun n hn => ?_⟩
    refine Nat.le_findGreatest (le_of_max_le_left hn) fun m' hm' => ?_
    have h1 : n0 m' ≤ ∑ m' ∈ range (m + 1), n0 m' :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hm'))
    exact h1.trans (le_of_max_le_right hn)
  have step' : ∀ n, ∃ f' : Fin (Nn n) → ℝ, (∀ x, 0 ≤ f' x ∧ f' x ≤ 1) ∧
      (n0 0 ≤ n → ∀ g ∈ Fam n,
        |avg univ (fun x => (f n x - f' x) * g x)| ≤ 2 / ((M n : ℝ) + 1)) := by
    intro n
    by_cases hn : n0 0 ≤ n
    · obtain ⟨f', h1, h2⟩ := step (M n) n (hMspec n hn)
      exact ⟨f', h1, fun _ => h2⟩
    · exact ⟨fun _ => 0, fun _ => ⟨le_refl _, zero_le_one⟩, fun h => absurd h hn⟩
  choose F hFbox hF using step'
  set e' : ℕ → ℝ := fun n => if n0 0 ≤ n then 2 / ((M n : ℝ) + 1)
    else (avg univ (ν n) + 1) * (1 + |e₀ n|) with he'
  have havgν : ∀ n, 0 ≤ avg univ (ν n) := by
    intro n; rw [avg_univ_eq_ex]; exact ex_nonneg (hν0 n)
  have he'0 : ∀ n, 0 ≤ e' n := by
    intro n; simp only [he']
    split_ifs
    · positivity
    · have := havgν n; positivity
  refine ⟨F, e', ?_, fun n x => ⟨(hFbox n x).1, (hFbox n x).2.trans (by linarith [he'0 n])⟩,
    fun n g hg => ?_⟩
  · have h1 : Tendsto (fun n => 2 / ((M n : ℝ) + 1)) atTop (nhds 0) := by
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hMtop
      have h3 := h2.const_mul 2
      rw [mul_zero] at h3
      refine h3.congr fun n => ?_
      simp only [Function.comp]; ring
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (n0 0)] with n hn
    simp only [he', if_pos hn]
  · by_cases hn : n0 0 ≤ n
    · simp only [he', if_pos hn]; exact hF n hn g hg
    · simp only [he', if_neg hn]
      rw [avg_univ_eq_ex, avg_univ_eq_ex]
      calc |ex (fun x => (f n x - F n x) * g x)|
          ≤ ex (fun x => |(f n x - F n x) * g x|) := abs_ex_le _
        _ ≤ ex (fun x => (ν n x + 1) * (1 + |e₀ n|)) := by
            refine ex_mono fun x => ?_
            rw [abs_mul]
            have h1 : |f n x - F n x| ≤ ν n x + 1 := by
              rw [abs_le]; constructor <;>
                linarith [(hf n x).1, (hf n x).2, (hFbox n x).1, (hFbox n x).2]
            have h2 : |g x| ≤ 1 + |e₀ n| := by
              obtain ⟨g0, g1⟩ := hFam n g hg x
              rw [abs_of_nonneg g0]; linarith [le_abs_self (e₀ n)]
            exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith [hν0 n x])
        _ ≤ (ex (ν n) + 1) * (1 + |e₀ n|) := by
            rw [ex_mul_const, ex_add]
            have : ex (fun _ : Fin (Nn n) => (1 : ℝ)) ≤ 1 :=
              ex_le_of_le zero_le_one fun _ => le_refl _
            have h0 : 0 ≤ 1 + |e₀ n| := by positivity
            nlinarith

end H4P.HL.E.R9c
