import DigitSums.H4P.SpecD5.TIB_SingleM
import DigitSums.H4P.SpecD5.TIB_Assembly
import DigitSums.H4P.SpecD5.ShortTypeIRed

/-!
# H4P.SpecD5.TIB_Core — deterministic core of `eq:appJ-single-m` (App. L, l.1667–1684)

Given the short Type I bound as a hypothesis (`ShortHyp`), for an integer `H ≥ 1` with
`3mH ≤ V` we bound `singleLHS` by
`80 (C₀+1) ((X/m²)((X/m)^{-c} + 1/H) + H/m + H²/X)`.
-/

open Finset MeasureTheory

namespace H4P.SpecD5.TIB

open H4P.SpecHL H4P.SpecD5

/-- The body of `Spec_thm_short_typeI` for fixed `(b, γ, X₀, C₀)`. -/
def ShortHyp (b : ℕ) (γ : ℝ) (X₀ C₀ : ℝ) : Prop :=
  ∀ X : ℝ, X₀ ≤ X → ∀ A B C' : ℤ, QuadHyp (delta1Star b γ) X A B C' →
    ∀ H : ℝ, 1 ≤ H → H ≤ X → ∀ θ : ℝ, ∀ lo hi : ℤ,
      (∀ x ∈ Ico lo hi, X ≤ (x : ℝ) ∧ (x : ℝ) < 2 * X) → X / 2 ≤ ((Ico lo hi).card : ℝ) →
        (1 / ((Ico lo hi).card : ℝ)) * ∑ x ∈ Ico lo hi,
            ‖(1 / (H : ℂ)) * ∑ h ∈ range ⌈H⌉₊,
                gDig b γ (quadZ A B C' (x + h)) * e (θ * h)‖ ^ 2
          ≤ C₀ * (X ^ (-cStar b γ) + (min H (X ^ delta1Star b γ))⁻¹)

lemma norm_zw_one (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ) (m : ℕ) (n : ℤ) :
    ‖zw b γ a₂ a₁ a₀ m (fun _ => 1) n‖ = 1 := by
  unfold zw; rw [norm_mul, ShortTypeIRed.norm_gDig]; simp

lemma norm_zt_le {S : Finset ℤ} {z : ℤ → ℂ} {K : ℝ} (hK : 0 ≤ K) (hz : ∀ n ∈ S, ‖z n‖ ≤ K)
    (y : ℤ) : ‖zt S z y‖ ≤ K := by
  unfold zt; split_ifs with h
  · exact hz y h
  · simpa using hK

/-- Trivial window bound. -/
lemma window_trivial {S : Finset ℤ} {z : ℤ → ℂ} {K : ℝ} (hK : 0 ≤ K) (hz : ∀ n ∈ S, ‖z n‖ ≤ K)
    (H : ℕ) (θ' : ℝ) (x : ℤ) :
    ‖∑ h ∈ range H, zt S z (x + h) * e (θ' * h)‖ ≤ H * K := by
  calc ‖∑ h ∈ range H, zt S z (x + h) * e (θ' * h)‖
      ≤ ∑ h ∈ range H, ‖zt S z (x + h) * e (θ' * h)‖ := norm_sum_le _ _
    _ ≤ ∑ h ∈ range H, K := by
        apply Finset.sum_le_sum; intro h _
        rw [norm_mul, norm_e, mul_one]; exact norm_zt_le hK hz _
    _ = H * K := by simp

/-- `n ∈ hypZ X m` gives `1 ≤ n`, `n ≤ 2X/m`. -/
lemma hypZ_pos {X : ℝ} (hX : 0 ≤ X) {m : ℕ} (hm : 1 ≤ m) {n : ℤ} (hn : n ∈ hypZ X m) :
    1 ≤ n := by
  have h := (mem_hypZ hm hn).1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) h
  have : 0 < n := by exact_mod_cast this
  omega

lemma norm_zw_log_le (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ) (X : ℝ) (hX : 0 ≤ X) (m : ℕ) (hm : 1 ≤ m)
    {n : ℤ} (hn : n ∈ hypZ X m) :
    ‖zw b γ a₂ a₁ a₀ m wlog n‖ ≤ Real.log (2 * X) := by
  unfold zw
  rw [norm_mul, ShortTypeIRed.norm_gDig, mul_one]
  have h1 := hypZ_pos hX hm hn
  have h2 := (mem_hypZ hm hn).2
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hnat : (n.toNat : ℝ) = (n : ℝ) := by
    have : ((n.toNat : ℤ) : ℝ) = (n : ℝ) := by rw [Int.toNat_of_nonneg (by omega)]
    exact_mod_cast this
  unfold wlog
  rw [Complex.norm_real, Real.norm_eq_abs, hnat]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have hnle : (n : ℝ) ≤ 2 * X := by
    have : (n : ℝ) ≤ 2 * X / m := h2
    have : 2 * X / m ≤ 2 * X := div_le_self (by linarith) hm1
    linarith
  rw [abs_of_nonneg (Real.log_nonneg hn1)]
  exact Real.log_le_log (by linarith) hnle

/-- The Gallagher range of window starts. -/
noncomputable def Rg (X : ℝ) (m H : ℕ) : Finset ℤ := Ico (⌊X / m⌋ + 1 - H) (⌊2 * X / m⌋ + 1)

/-- The interior window starts. -/
noncomputable def Ifu (X : ℝ) (m H : ℕ) : Finset ℤ := Ico (⌊X / m⌋ + 1) (⌊2 * X / m⌋ + 1 - H)

lemma Ifu_subset (X : ℝ) (m H : ℕ) : Ifu X m H ⊆ Rg X m H := by
  intro x hx
  unfold Ifu at hx; unfold Rg
  rw [Finset.mem_Ico] at hx ⊢
  omega

lemma card_boundary_le (X : ℝ) (m H : ℕ) : (Rg X m H \ Ifu X m H).card ≤ 2 * H := by
  have hsub : Rg X m H \ Ifu X m H ⊆ Ico (⌊X / m⌋ + 1 - H) (⌊X / m⌋ + 1) ∪
      Ico (⌊2 * X / m⌋ + 1 - H) (⌊2 * X / m⌋ + 1) := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    obtain ⟨h1, h2⟩ := hx
    unfold Rg at h1; unfold Ifu at h2
    rw [Finset.mem_Ico] at h1 h2
    rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
    omega
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Int.card_Ico, Int.card_Ico]
  omega

lemma sum_Rg_le (X : ℝ) (m H : ℕ) (f : ℤ → ℝ) (hf : ∀ x, 0 ≤ f x) (F : ℝ) (hF0 : 0 ≤ F)
    (hF : ∀ x ∈ Rg X m H \ Ifu X m H, f x ≤ F) :
    ∑ x ∈ Rg X m H, f x ≤ ∑ x ∈ Ifu X m H, f x + 2 * H * F := by
  rw [← Finset.sum_sdiff (Ifu_subset X m H), add_comm]
  gcongr
  calc ∑ x ∈ Rg X m H \ Ifu X m H, f x ≤ ∑ x ∈ Rg X m H \ Ifu X m H, F :=
        Finset.sum_le_sum hF
    _ = (Rg X m H \ Ifu X m H).card * F := by simp
    _ ≤ (2 * H : ℕ) * F := by
        apply mul_le_mul_of_nonneg_right _ hF0
        exact_mod_cast card_boundary_le X m H
    _ = 2 * H * F := by push_cast; ring

lemma card_Ifu_real (X : ℝ) (m H : ℕ) (hX : 0 ≤ X) (hm : 1 ≤ m) (hcard : 2 + 2 * (H : ℝ) ≤ X / m) :
    X / m / 2 ≤ ((Ifu X m H).card : ℝ) ∧ ((Ifu X m H).card : ℝ) ≤ X / m + 1 := by
  have h1 : ((⌊X / m⌋ : ℤ) : ℝ) ≤ X / m := Int.floor_le _
  have h2 : X / m < ((⌊X / m⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have h3 : ((⌊2 * X / m⌋ : ℤ) : ℝ) ≤ 2 * X / m := Int.floor_le _
  have h4 : 2 * X / m < ((⌊2 * X / m⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have h22 : 2 * X / m = 2 * (X / m) := by ring
  unfold Ifu
  rw [Int.card_Ico]
  have hnn : (0 : ℤ) ≤ (⌊2 * X / m⌋ + 1 - H) - (⌊X / m⌋ + 1) := by
    have : ((⌊2 * X / m⌋ : ℤ) : ℝ) - ⌊X / m⌋ - H > 0 := by linarith
    have : (⌊2 * X / m⌋ : ℤ) - ⌊X / m⌋ - H > 0 := by exact_mod_cast this
    omega
  have : (((⌊2 * X / m⌋ + 1 - H - (⌊X / m⌋ + 1)).toNat : ℕ) : ℝ)
      = ((⌊2 * X / m⌋ : ℤ) : ℝ) - ⌊X / m⌋ - H := by
    have h := Int.toNat_of_nonneg hnn
    have : (((⌊2 * X / m⌋ + 1 - H - (⌊X / m⌋ + 1)).toNat : ℕ) : ℤ)
        = (⌊2 * X / m⌋ : ℤ) - ⌊X / m⌋ - H := by rw [h]; ring
    exact_mod_cast (congrArg (fun z : ℤ => (z : ℝ)) this)
  rw [this]
  constructor <;> linarith

lemma Ifu_mem_bounds (X : ℝ) (m H : ℕ) (hm : 1 ≤ m) (hH : 1 ≤ H) {x : ℤ} (hx : x ∈ Ifu X m H) :
    X / m < (x : ℝ) ∧ (x : ℝ) < 2 * (X / m) := by
  unfold Ifu at hx
  rw [Finset.mem_Ico] at hx
  have h2 : X / m < ((⌊X / m⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have h3 : ((⌊2 * X / m⌋ : ℤ) : ℝ) ≤ 2 * X / m := Int.floor_le _
  have hx1 : ((⌊X / m⌋ : ℤ) : ℝ) + 1 ≤ x := by exact_mod_cast (by omega : ⌊X / m⌋ + 1 ≤ x)
  have hx2 : (x : ℝ) + 1 ≤ ((⌊2 * X / m⌋ : ℤ) : ℝ) := by
    exact_mod_cast (by omega : x + 1 ≤ ⌊2 * X / m⌋)
  have h22 : 2 * X / m = 2 * (X / m) := by ring
  constructor <;> linarith

lemma interior_one (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ) (X₀ C₀ : ℝ) (hsh : ShortHyp b γ X₀ C₀)
    (X : ℝ) (hX : 0 ≤ X) (m H : ℕ) (hm : 1 ≤ m) (hH : 1 ≤ H)
    (hQ : QuadHyp (delta1Star b γ) (X / m) (a₂ * (m : ℤ) ^ 2) (a₁ * m) a₀) (hX0 : X₀ ≤ X / m)
    (hHδ : (H : ℝ) ≤ (X / m) ^ delta1Star b γ) (hHX : (H : ℝ) ≤ X / m)
    (hcard : 2 + 2 * (H : ℝ) ≤ X / m) (θ : ℝ) :
    ∑ x ∈ Ifu X m H, ‖∑ h ∈ range H,
        zt (hypZ X m) (zw b γ a₂ a₁ a₀ m (fun _ => 1)) (x + h) * e ((θ * m) * h)‖ ^ 2
      ≤ (Ifu X m H).card * ((H : ℝ) ^ 2 * (C₀ * ((X / m) ^ (-cStar b γ) + (H : ℝ)⁻¹))) := by
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  obtain ⟨hc1, hc2⟩ := card_Ifu_real X m H hX hm hcard
  have hA := hsh (X / m) hX0 (a₂ * (m : ℤ) ^ 2) (a₁ * m) a₀ hQ H hH1 hHX (θ * m)
    (⌊X / m⌋ + 1) (⌊2 * X / m⌋ + 1 - H)
    (fun x hx => by
      have := Ifu_mem_bounds X m H hm hH hx
      exact ⟨this.1.le, this.2⟩) hc1
  change (1 / ((Ifu X m H).card : ℝ)) * _ ≤ _ at hA
  rw [Nat.ceil_natCast, min_eq_left hHδ] at hA
  have hcpos : (0 : ℝ) < (Ifu X m H).card := lt_of_lt_of_le (by
    have : 0 < X / m := by linarith
    linarith) hc1
  have hsum : ∑ x ∈ Ifu X m H, ‖∑ h ∈ range H,
        zt (hypZ X m) (zw b γ a₂ a₁ a₀ m (fun _ => 1)) (x + h) * e ((θ * m) * h)‖ ^ 2
      = (H : ℝ) ^ 2 * ∑ x ∈ Ifu X m H, ‖(1 / (H : ℂ)) * ∑ h ∈ range H,
          gDig b γ (quadZ (a₂ * (m : ℤ) ^ 2) (a₁ * m) a₀ (x + h)) * e (θ * m * h)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    obtain ⟨hx1, hx2⟩ : ⌊X / m⌋ < x ∧ x + H ≤ ⌊2 * X / m⌋ + 1 := by
      unfold Ifu at hx; rw [Finset.mem_Ico] at hx; omega
    rw [interior_window b γ a₂ a₁ a₀ X hX m H hm θ x hx1 hx2]
    rw [norm_mul, mul_pow]
    have hn : ‖(1 / (H : ℂ))‖ = 1 / (H : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [hn, div_pow, one_pow]
    field_simp
  rw [hsum]
  have hAcl : ∑ x ∈ Ifu X m H, ‖(1 / (H : ℂ)) * ∑ h ∈ range H,
          gDig b γ (quadZ (a₂ * (m : ℤ) ^ 2) (a₁ * m) a₀ (x + h)) * e (θ * m * h)‖ ^ 2
      ≤ (Ifu X m H).card * (C₀ * ((X / m) ^ (-cStar b γ) + (H : ℝ)⁻¹)) := by
    rw [one_div, inv_mul_le_iff₀ hcpos] at hA
    exact hA
  calc (H : ℝ) ^ 2 * _ ≤ (H : ℝ) ^ 2 * ((Ifu X m H).card * (C₀ * ((X / m) ^ (-cStar b γ) + (H : ℝ)⁻¹))) :=
        mul_le_mul_of_nonneg_left hAcl (by positivity)
    _ = _ := by ring

lemma Ifu_mem_hypZ (X : ℝ) (hX : 0 ≤ X) (m H : ℕ) (hm : 1 ≤ m) {x : ℤ} (hx : x ∈ Ifu X m H)
    {h : ℕ} (hh : h < H) : x + h ∈ hypZ X m := by
  unfold Ifu at hx; rw [Finset.mem_Ico] at hx
  exact mem_hypZ_of hX hm (by omega) (by omega)

lemma window_log_interior (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ) (X : ℝ) (hXp : 0 < X) (m H : ℕ)
    (hm : 1 ≤ m) (hH : 1 ≤ H) (θ : ℝ) {x : ℤ} (hx : x ∈ Ifu X m H) :
    ‖∑ h ∈ range H, zt (hypZ X m) (zw b γ a₂ a₁ a₀ m wlog) (x + h) * e ((θ * m) * h)‖
      ≤ Real.log (2 * X) *
          ‖∑ h ∈ range H, zt (hypZ X m) (zw b γ a₂ a₁ a₀ m (fun _ => 1)) (x + h) *
              e ((θ * m) * h)‖ + H * (H / (X / m)) := by
  have hX : 0 ≤ X := hXp.le
  obtain ⟨hxl, hxu⟩ := Ifu_mem_bounds X m H hm hH hx
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hXm : 0 < X / m := div_pos hXp hm0
  have hx1 : (1 : ℝ) ≤ x := by
    have := hypZ_pos hX hm (Ifu_mem_hypZ X hX m H hm hx (h := 0) (by omega))
    have h1 : (1 : ℤ) ≤ x := by simpa using this
    exact_mod_cast h1
  have hx0 : (0 : ℝ) < x := by linarith
  have hxX : (x : ℝ) ≤ 2 * X := by
    have : (x : ℝ) < 2 * (X / m) := hxu
    have : X / m ≤ X := div_le_self hX hm1
    linarith
  set c : ℕ → ℂ := fun h =>
    zt (hypZ X m) (zw b γ a₂ a₁ a₀ m (fun _ => 1)) (x + h) * e ((θ * m) * h) with hc
  have hcn : ∀ h ∈ range H, ‖c h‖ ≤ 1 := by
    intro h hh
    rw [hc]; simp only
    rw [norm_mul, norm_e, mul_one]
    have := Ifu_mem_hypZ X hX m H hm hx (Finset.mem_range.1 hh)
    unfold zt; rw [if_pos this, norm_zw_one]
  have hLh : ∀ h ∈ range H, zt (hypZ X m) (zw b γ a₂ a₁ a₀ m wlog) (x + h) * e ((θ * m) * h)
      = ((Real.log ((x : ℝ) + h) : ℝ) : ℂ) * c h := by
    intro h hh
    have hmem := Ifu_mem_hypZ X hX m H hm hx (Finset.mem_range.1 hh)
    rw [hc]; simp only
    unfold zt; rw [if_pos hmem, if_pos hmem]
    unfold zw wlog
    have hpos : (0 : ℤ) ≤ x + h := by
      have := hypZ_pos hX hm hmem; omega
    have hnat : (((x + h).toNat : ℕ) : ℝ) = (x : ℝ) + h := by
      have : (((x + h).toNat : ℤ) : ℝ) = (((x + h : ℤ)) : ℝ) := by
        rw [Int.toNat_of_nonneg hpos]
      push_cast at this
      exact_mod_cast this
    rw [hnat]; simp only [one_mul]; ring
  rw [Finset.sum_congr rfl hLh]
  have hsplit : ∑ h ∈ range H, ((Real.log ((x : ℝ) + h) : ℝ) : ℂ) * c h
      = ((Real.log x : ℝ) : ℂ) * ∑ h ∈ range H, c h +
        ∑ h ∈ range H, (((Real.log ((x : ℝ) + h) - Real.log x : ℝ)) : ℂ) * c h := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    push_cast; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1)]
    exact mul_le_mul_of_nonneg_right (Real.log_le_log hx0 hxX) (norm_nonneg _)
  · calc ‖∑ h ∈ range H, (((Real.log ((x : ℝ) + h) - Real.log x : ℝ)) : ℂ) * c h‖
        ≤ ∑ h ∈ range H, ‖(((Real.log ((x : ℝ) + h) - Real.log x : ℝ)) : ℂ) * c h‖ :=
          norm_sum_le _ _
      _ ≤ ∑ h ∈ range H, (H / (X / m) : ℝ) := by
          apply Finset.sum_le_sum; intro h hh
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hhH : (h : ℝ) ≤ H := by exact_mod_cast (Finset.mem_range.1 hh).le
          have hxh : 0 < (x : ℝ) + h := by positivity
          have hd0 : 0 ≤ Real.log ((x : ℝ) + h) - Real.log x :=
            sub_nonneg.2 (Real.log_le_log hx0 (by linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]))
          rw [abs_of_nonneg hd0]
          have hd1 : Real.log ((x : ℝ) + h) - Real.log x ≤ h / x := by
            rw [← Real.log_div hxh.ne' hx0.ne']
            have := Real.log_le_sub_one_of_pos (div_pos hxh hx0)
            have e1 : ((x : ℝ) + h) / x - 1 = h / x := by field_simp; ring
            linarith
          have hd2 : (h : ℝ) / x ≤ H / (X / m) := by
            calc (h : ℝ) / x ≤ H / x := by gcongr
              _ ≤ H / (X / m) := by gcongr
          calc (Real.log ((x : ℝ) + h) - Real.log x) * ‖c h‖
              ≤ (H / (X / m)) * 1 := mul_le_mul (hd1.trans hd2) (hcn h hh) (norm_nonneg _)
                (by positivity)
            _ = _ := mul_one _
      _ = H * (H / (X / m)) := by simp

set_option maxHeartbeats 1600000 in
theorem single_core (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ) (X₀ C₀ : ℝ) (hsh : ShortHyp b γ X₀ C₀)
    (hC₀ : 0 ≤ C₀) (X : ℝ) (hX2 : 2 ≤ X) (m H : ℕ) (hm : 1 ≤ m) (hH : 1 ≤ H) (V θ : ℝ)
    (hV : 3 * (m : ℝ) * H ≤ V)
    (hQ : QuadHyp (delta1Star b γ) (X / m) (a₂ * (m : ℤ) ^ 2) (a₁ * m) a₀) (hX0 : X₀ ≤ X / m)
    (hHδ : (H : ℝ) ≤ (X / m) ^ delta1Star b γ) (hHX : (H : ℝ) ≤ X / m)
    (hcard : 2 + 2 * (H : ℝ) ≤ X / m) :
    singleLHS b γ a₂ a₁ a₀ X V m θ ≤ 80 * (C₀ + 1) *
      ((X / (m : ℝ) ^ 2) * ((X / m) ^ (-cStar b γ) + (H : ℝ)⁻¹) + H / m + (H : ℝ) ^ 2 / X) := by
  have hXp : 0 < X := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hP1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hY : 4 ≤ X / m := by linarith
  set Y := X / (m : ℝ) with hYdef
  set P := (H : ℝ) with hPdef
  set K := Real.log (2 * X) with hK
  set E := Y ^ (-cStar b γ) + P⁻¹ with hE
  have hY0 : 0 < Y := by linarith
  have hK0 : 0 ≤ K := Real.log_nonneg (by linarith)
  have hlogX : 1 / 2 ≤ Real.log X := by
    have := Real.log_two_gt_d9
    have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX2
    linarith
  have hKlog : K ≤ 2 * Real.log X := by
    have : 2 * X ≤ X ^ 2 := by nlinarith
    calc K ≤ Real.log (X ^ 2) := Real.log_le_log (by linarith) this
      _ = 2 * Real.log X := by rw [Real.log_pow]; norm_num
  have hlogX0 : 0 < Real.log X := by linarith
  have hEnn : 0 ≤ E := by
    have : 0 ≤ Y ^ (-cStar b γ) := Real.rpow_nonneg hY0.le _
    have : 0 ≤ P⁻¹ := by positivity
    linarith
  obtain ⟨hc1, hc2⟩ := card_Ifu_real X m H hXp.le hm hcard
  set cd := ((Ifu X m H).card : ℝ) with hcd
  have hcd0 : 0 ≤ cd := Nat.cast_nonneg _
  have hcd2 : cd ≤ 2 * Y := by linarith
  -- trivial window bounds
  have hz1 : ∀ n ∈ hypZ X m, ‖zw b γ a₂ a₁ a₀ m (fun _ => 1) n‖ ≤ 1 :=
    fun n _ => (norm_zw_one b γ a₂ a₁ a₀ m n).le
  have hzl : ∀ n ∈ hypZ X m, ‖zw b γ a₂ a₁ a₀ m wlog n‖ ≤ K :=
    fun n hn => norm_zw_log_le b γ a₂ a₁ a₀ X hXp.le m hm hn
  set W1 : ℤ → ℝ := fun x => ‖∑ h ∈ range H,
      zt (hypZ X m) (zw b γ a₂ a₁ a₀ m (fun _ => 1)) (x + h) * e ((θ * m) * h)‖ with hW1
  set WL : ℤ → ℝ := fun x => ‖∑ h ∈ range H,
      zt (hypZ X m) (zw b γ a₂ a₁ a₀ m wlog) (x + h) * e ((θ * m) * h)‖ with hWL
  have hW1b : ∀ x, W1 x ≤ P * 1 := fun x => window_trivial zero_le_one hz1 H (θ * m) x
  have hWLb : ∀ x, WL x ≤ P * K := fun x => window_trivial hK0 hzl H (θ * m) x
  -- sums
  have hS1 : ∑ x ∈ Rg X m H, W1 x ^ 2 ≤ cd * (P ^ 2 * (C₀ * E)) + 2 * P * P ^ 2 := by
    have := sum_Rg_le X m H (fun x => W1 x ^ 2) (fun x => sq_nonneg _) (P ^ 2) (by positivity)
      (fun x _ => by
        have h0 : 0 ≤ W1 x := norm_nonneg _
        have := hW1b x
        nlinarith)
    have hI := interior_one b γ a₂ a₁ a₀ X₀ C₀ hsh X hXp.le m H hm hH hQ hX0 hHδ hHX hcard θ
    have hPH : (2 * (H : ℝ) * P ^ 2) = 2 * P * P ^ 2 := rfl
    linarith
  have hSI : ∑ x ∈ Ifu X m H, W1 x ^ 2 ≤ cd * (P ^ 2 * (C₀ * E)) :=
    interior_one b γ a₂ a₁ a₀ X₀ C₀ hsh X hXp.le m H hm hH hQ hX0 hHδ hHX hcard θ
  have hSL : ∑ x ∈ Rg X m H, WL x ^ 2 ≤
      2 * K ^ 2 * (cd * (P ^ 2 * (C₀ * E))) + 2 * cd * (P * (P / Y)) ^ 2 + 2 * P * (P * K) ^ 2 := by
    have := sum_Rg_le X m H (fun x => WL x ^ 2) (fun x => sq_nonneg _) ((P * K) ^ 2) (by positivity)
      (fun x _ => by
        have h0 : 0 ≤ WL x := norm_nonneg _
        have := hWLb x
        nlinarith)
    refine this.trans ?_
    have hpt : ∀ x ∈ Ifu X m H, WL x ^ 2 ≤ 2 * K ^ 2 * W1 x ^ 2 + 2 * (P * (P / Y)) ^ 2 := by
      intro x hx
      have h := window_log_interior b γ a₂ a₁ a₀ X hXp m H hm hH θ hx
      have h0 : 0 ≤ WL x := norm_nonneg _
      have h2 : WL x ≤ K * W1 x + P * (P / Y) := h
      have h3 : 0 ≤ K * W1 x := mul_nonneg hK0 (norm_nonneg _)
      nlinarith [sq_nonneg (K * W1 x - P * (P / Y)), mul_pow K (W1 x) 2]
    have hI : ∑ x ∈ Ifu X m H, WL x ^ 2 ≤
        2 * K ^ 2 * (cd * (P ^ 2 * (C₀ * E))) + 2 * cd * (P * (P / Y)) ^ 2 := by
      calc ∑ x ∈ Ifu X m H, WL x ^ 2
          ≤ ∑ x ∈ Ifu X m H, (2 * K ^ 2 * W1 x ^ 2 + 2 * (P * (P / Y)) ^ 2) :=
            Finset.sum_le_sum hpt
        _ = 2 * K ^ 2 * ∑ x ∈ Ifu X m H, W1 x ^ 2 + cd * (2 * (P * (P / Y)) ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [hcd]
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left hSI (by positivity : 0 ≤ 2 * K ^ 2)
            linarith
    linarith
  -- integral splitting
  have hint : ∀ w : ℕ → ℂ, MeasureTheory.IntegrableOn
      (fun α => ‖Am b γ a₂ a₁ a₀ X m w α‖ ^ 2)
      (Set.Icc (θ - 1 / (2 * V)) (θ + 1 / (2 * V))) MeasureTheory.volume := fun w =>
    ((continuous_Am b γ a₂ a₁ a₀ X m w).norm.pow 2).integrableOn_Icc
  have hG1 := Am_gallagher b γ a₂ a₁ a₀ X m H (fun _ => 1) hm hH V θ hV
  have hGL := Am_gallagher b γ a₂ a₁ a₀ X m H wlog hm hH V θ hV
  unfold singleLHS
  rw [MeasureTheory.integral_add (hint _) ((hint _).const_mul _), MeasureTheory.integral_const_mul]
  have hcoef : 0 < 4 / ((m : ℝ) * P ^ 2) := by positivity
  have hInv : ((Real.log X) ^ 2)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  have hInvK : ((Real.log X) ^ 2)⁻¹ * K ^ 2 ≤ 4 := by
    rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    nlinarith
  -- combine
  have hA : ∫ α in Set.Icc (θ - 1 / (2 * V)) (θ + 1 / (2 * V)),
        ‖Am b γ a₂ a₁ a₀ X m (fun _ => 1) α‖ ^ 2
      ≤ 4 / ((m : ℝ) * P ^ 2) * (cd * (P ^ 2 * (C₀ * E)) + 2 * P * P ^ 2) :=
    hG1.trans (mul_le_mul_of_nonneg_left hS1 hcoef.le)
  have hB : ∫ α in Set.Icc (θ - 1 / (2 * V)) (θ + 1 / (2 * V)),
        ‖Am b γ a₂ a₁ a₀ X m wlog α‖ ^ 2
      ≤ 4 / ((m : ℝ) * P ^ 2) * (2 * K ^ 2 * (cd * (P ^ 2 * (C₀ * E))) +
          2 * cd * (P * (P / Y)) ^ 2 + 2 * P * (P * K) ^ 2) :=
    hGL.trans (mul_le_mul_of_nonneg_left hSL hcoef.le)
  have hXY : X = Y * m := (div_mul_cancel₀ X hm0.ne').symm
  have hq : X / (m : ℝ) ^ 2 = Y / m := by rw [hYdef, pow_two, ← div_div]
  clear_value Y
  clear_value P K E cd
  set v := C₀ * E with hv
  have hv0 : 0 ≤ v := mul_nonneg hC₀ hEnn
  have hA' : ∫ α in Set.Icc (θ - 1 / (2 * V)) (θ + 1 / (2 * V)),
        ‖Am b γ a₂ a₁ a₀ X m (fun _ => 1) α‖ ^ 2 ≤ 4 * cd * v / m + 8 * P / m := by
    refine hA.trans (le_of_eq ?_)
    field_simp; ring
  have hB' : ∫ α in Set.Icc (θ - 1 / (2 * V)) (θ + 1 / (2 * V)),
        ‖Am b γ a₂ a₁ a₀ X m wlog α‖ ^ 2 ≤
        8 * K ^ 2 * cd * v / m + 8 * cd * P ^ 2 / (m * Y ^ 2) + 8 * P * K ^ 2 / m := by
    refine hB.trans (le_of_eq ?_)
    field_simp; ring
  have hc'0 : 0 ≤ ((Real.log X) ^ 2)⁻¹ := by positivity
  have hB'' := mul_le_mul_of_nonneg_left hB' hc'0
  have hterm1 : ((Real.log X) ^ 2)⁻¹ * (8 * K ^ 2 * cd * v / m) ≤ 32 * cd * v / m := by
    have : ((Real.log X) ^ 2)⁻¹ * (8 * K ^ 2 * cd * v / m)
        = 8 * (((Real.log X) ^ 2)⁻¹ * K ^ 2) * (cd * v / m) := by ring
    rw [this]
    have h0 : 0 ≤ cd * v / m := by positivity
    calc 8 * (((Real.log X) ^ 2)⁻¹ * K ^ 2) * (cd * v / m) ≤ 8 * 4 * (cd * v / m) := by
          gcongr
      _ = 32 * cd * v / m := by ring
  have hterm2 : ((Real.log X) ^ 2)⁻¹ * (8 * cd * P ^ 2 / (m * Y ^ 2)) ≤ 32 * cd * P ^ 2 / (m * Y ^ 2) := by
    have h0 : 0 ≤ 8 * cd * P ^ 2 / (m * Y ^ 2) := by positivity
    calc ((Real.log X) ^ 2)⁻¹ * (8 * cd * P ^ 2 / (m * Y ^ 2)) ≤ 4 * (8 * cd * P ^ 2 / (m * Y ^ 2)) :=
          mul_le_mul_of_nonneg_right hInv h0
      _ = 32 * cd * P ^ 2 / (m * Y ^ 2) := by ring
  have hterm3 : ((Real.log X) ^ 2)⁻¹ * (8 * P * K ^ 2 / m) ≤ 32 * P / m := by
    have : ((Real.log X) ^ 2)⁻¹ * (8 * P * K ^ 2 / m)
        = 8 * (((Real.log X) ^ 2)⁻¹ * K ^ 2) * (P / m) := by ring
    rw [this]
    have h0 : 0 ≤ P / m := by positivity
    calc 8 * (((Real.log X) ^ 2)⁻¹ * K ^ 2) * (P / m) ≤ 8 * 4 * (P / m) := by gcongr
      _ = 32 * P / m := by ring
  have hsumB : ((Real.log X) ^ 2)⁻¹ * (8 * K ^ 2 * cd * v / m + 8 * cd * P ^ 2 / (m * Y ^ 2) +
      8 * P * K ^ 2 / m) ≤ 32 * cd * v / m + 32 * cd * P ^ 2 / (m * Y ^ 2) + 32 * P / m := by
    rw [mul_add, mul_add]; linarith
  have hcdv : 36 * cd * v / m ≤ 72 * (Y / m) * v := by
    have h1 : cd / m ≤ 2 * Y / m := by gcongr
    have h2 : 36 * v * (cd / m) ≤ 36 * v * (2 * Y / m) := by gcongr
    calc 36 * cd * v / m = 36 * v * (cd / m) := by ring
      _ ≤ 36 * v * (2 * Y / m) := h2
      _ = 72 * (Y / m) * v := by ring
  have hcdP : 32 * cd * P ^ 2 / (m * Y ^ 2) ≤ 64 * P ^ 2 / X := by
    have e1 : 64 * P ^ 2 / X = 64 * P ^ 2 / (m * Y) := by rw [hXY]; ring
    rw [e1]
    have h1 : 32 * cd * P ^ 2 / (m * Y ^ 2) ≤ 32 * (2 * Y) * P ^ 2 / (m * Y ^ 2) := by gcongr
    refine h1.trans (le_of_eq ?_)
    field_simp; ring
  have ha : 0 ≤ (X / (m : ℝ) ^ 2) * E := by rw [hq]; positivity
  have hb' : 0 ≤ P / m := by positivity
  have hc'' : 0 ≤ P ^ 2 / X := by positivity
  rw [hq] at *
  have hfin : (∫ α in Set.Icc (θ - 1 / (2 * V)) (θ + 1 / (2 * V)),
        ‖Am b γ a₂ a₁ a₀ X m (fun _ => 1) α‖ ^ 2) +
      ((Real.log X) ^ 2)⁻¹ * ∫ α in Set.Icc (θ - 1 / (2 * V)) (θ + 1 / (2 * V)),
        ‖Am b γ a₂ a₁ a₀ X m wlog α‖ ^ 2
      ≤ 72 * (Y / m * E) * C₀ + 40 * (P / m) + 64 * (P ^ 2 / X) := by
    have : 72 * (Y / m * E) * C₀ = 72 * (Y / m) * v := by rw [hv]; ring
    rw [this]
    have hadd := add_le_add hA' hB''
    have hcdv' : 4 * cd * v / m + 32 * cd * v / m = 36 * cd * v / m := by ring
    calc _ ≤ 4 * cd * v / m + 8 * P / m + ((Real.log X) ^ 2)⁻¹ * (8 * K ^ 2 * cd * v / m +
          8 * cd * P ^ 2 / (m * Y ^ 2) + 8 * P * K ^ 2 / m) := hadd
      _ ≤ 4 * cd * v / m + 8 * P / m + (32 * cd * v / m + 32 * cd * P ^ 2 / (m * Y ^ 2) +
          32 * P / m) := add_le_add_right hsumB _
      _ = 36 * cd * v / m + 40 * (P / m) + 32 * cd * P ^ 2 / (m * Y ^ 2) := by ring
      _ ≤ _ := by
        have e1 : 64 * (P ^ 2 / X) = 64 * P ^ 2 / X := by ring
        rw [e1]
        have := add_le_add hcdv hcdP
        linarith [this]
  refine hfin.trans ?_
  nlinarith [mul_nonneg hC₀ ha, mul_nonneg hC₀ hb', mul_nonneg hC₀ hc'']

end H4P.SpecD5.TIB
