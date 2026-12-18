import Mathlib
/-!
# Divisor-function second moment (Q9117 persist round, RESIDUAL item 1)

`divisor_sq_sum : Σ_{1 ≤ b ≤ B} τ(b)² ≤ B (Σ_{1 ≤ k ≤ B} 1/k)³`.
This is the coefficient bound that Type II sums with `β = μ_{>V} * 1` (`|β(b)| ≤ τ(b)`) need.
Proof: `τ(b)² = #{(d₁, d₂) : d₁, d₂ | b}`; swap the sums to get `Σ_{d₁,d₂} ⌊B / lcm(d₁, d₂)⌋`;
use `B/lcm = B gcd/(d₁ d₂)` and `gcd ≤ Σ_{g | d₁, g | d₂} g`; reindex `d_i = g e_i`.
-/

namespace H1ADivisor

open Finset
open scoped BigOperators

noncomputable section

/-- Harmonic sum `Σ_{1 ≤ k ≤ B} 1/k`. -/
def Hs (B : ℕ) : ℝ := ∑ k ∈ Icc 1 B, (1 : ℝ) / k

theorem Hs_nonneg (B : ℕ) : 0 ≤ Hs B := sum_nonneg fun _ _ => by positivity

theorem card_divisors_eq (B b : ℕ) (hb : b ∈ Icc 1 B) :
    (b.divisors.card : ℝ) = ∑ d ∈ Icc 1 B, if d ∣ b then (1 : ℝ) else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext d
  have h1 := (mem_Icc.mp hb).1; have h2 := (mem_Icc.mp hb).2
  simp only [Nat.mem_divisors, mem_filter, mem_Icc]
  constructor
  · rintro ⟨hd, _⟩
    have := Nat.le_of_dvd (by omega) hd
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), by omega⟩, hd⟩
  · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩

theorem count_multiples (B k : ℕ) :
    (((Icc 1 B).filter (fun b => k ∣ b)).card : ℝ) ≤ (B : ℝ) / k := by
  have hset : (Icc 1 B).filter (fun b => k ∣ b) = (Ioc 0 B).filter (fun b => k ∣ b) := by
    ext b; simp only [mem_filter, mem_Icc, mem_Ioc]; constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;>
      exact ⟨⟨by omega, h2⟩, h3⟩
  rw [hset, Nat.Ioc_filter_dvd_card_eq_div]
  exact Nat.cast_div_le

/-- `Σ_{d ≤ B, g | d} 1/d ≤ (1/g) Hs B` for `g ≥ 1`. -/
theorem sum_inv_multiples (B g : ℕ) (hg : 1 ≤ g) :
    ∑ d ∈ Icc 1 B, (if g ∣ d then (1 : ℝ) / d else 0) ≤ (1 / (g : ℝ)) * Hs B := by
  rw [← sum_filter]
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  -- reindex d = g * e
  have himg : (Icc 1 B).filter (fun d => g ∣ d) ⊆ ((Icc 1 B).filter (fun e => g * e ≤ B)).image (g * ·) := by
    intro d hd
    obtain ⟨hdI, ⟨e, rfl⟩⟩ := mem_filter.mp hd
    have h1 := (mem_Icc.mp hdI).1; have h2 := (mem_Icc.mp hdI).2
    have he : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · subst h; simp at h1
      · exact h
    refine mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_Icc.mpr ⟨he, ?_⟩, h2⟩, rfl⟩
    calc e ≤ g * e := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ B := h2
  calc ∑ d ∈ (Icc 1 B).filter (fun d => g ∣ d), (1 : ℝ) / d
      ≤ ∑ d ∈ ((Icc 1 B).filter (fun e => g * e ≤ B)).image (g * ·), (1 : ℝ) / d :=
        sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
    _ = ∑ e ∈ (Icc 1 B).filter (fun e => g * e ≤ B), (1 : ℝ) / ((g * e : ℕ) : ℝ) :=
        sum_image fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (by omega) h
    _ = ∑ e ∈ (Icc 1 B).filter (fun e => g * e ≤ B), (1 / (g : ℝ)) * ((1 : ℝ) / e) := by
        refine sum_congr rfl fun e _ => ?_
        push_cast; ring
    _ ≤ ∑ e ∈ Icc 1 B, (1 / (g : ℝ)) * ((1 : ℝ) / e) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (1 / (g : ℝ)) * Hs B := by rw [← mul_sum]; rfl

theorem gcd_le_sum_common (B d₁ d₂ : ℕ) (h1 : d₁ ∈ Icc 1 B) :
    (Nat.gcd d₁ d₂ : ℝ) ≤ ∑ g ∈ Icc 1 B, if g ∣ d₁ ∧ g ∣ d₂ then (g : ℝ) else 0 := by
  have hpos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left _ (mem_Icc.mp h1).1
  have hmem : Nat.gcd d₁ d₂ ∈ Icc 1 B := mem_Icc.mpr ⟨hpos,
    le_trans (Nat.le_of_dvd (mem_Icc.mp h1).1 (Nat.gcd_dvd_left _ _)) (mem_Icc.mp h1).2⟩
  have := single_le_sum (f := fun g => if g ∣ d₁ ∧ g ∣ d₂ then (g : ℝ) else 0)
    (fun g _ => by split_ifs <;> positivity) hmem
  simpa [Nat.gcd_dvd_left, Nat.gcd_dvd_right] using this

/-- **Divisor second moment.** -/
theorem divisor_sq_sum (B : ℕ) :
    ∑ b ∈ Icc 1 B, (b.divisors.card : ℝ) ^ 2 ≤ B * Hs B ^ 3 := by
  -- Step 1: τ(b)² as a double sum, then swap
  have step1 : ∑ b ∈ Icc 1 B, (b.divisors.card : ℝ) ^ 2 =
      ∑ d₁ ∈ Icc 1 B, ∑ d₂ ∈ Icc 1 B,
        (((Icc 1 B).filter (fun b => Nat.lcm d₁ d₂ ∣ b)).card : ℝ) := by
    rw [sum_congr rfl fun b hb => by rw [card_divisors_eq B b hb, sq, sum_mul_sum]]
    rw [sum_comm]
    refine sum_congr rfl fun d₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d₂ _ => ?_
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases h1 : d₁ ∣ b <;> by_cases h2 : d₂ ∣ b <;> simp [h1, h2, Nat.lcm_dvd_iff]
  rw [step1]
  -- Step 2: count multiples of lcm, then B/lcm = B gcd/(d₁ d₂)
  have step2 : ∀ d₁ ∈ Icc 1 B, ∀ d₂ ∈ Icc 1 B,
      (((Icc 1 B).filter (fun b => Nat.lcm d₁ d₂ ∣ b)).card : ℝ) ≤
        B * ∑ g ∈ Icc 1 B, (if g ∣ d₁ ∧ g ∣ d₂ then (g : ℝ) else 0) / ((d₁ : ℝ) * d₂) := by
    intro d₁ h1 d₂ h2
    have hd1 : (0 : ℝ) < d₁ := by exact_mod_cast (mem_Icc.mp h1).1
    have hd2 : (0 : ℝ) < d₂ := by exact_mod_cast (mem_Icc.mp h2).1
    have hl : (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * d₂ / Nat.gcd d₁ d₂ := by
      have := Nat.gcd_mul_lcm d₁ d₂
      have hg : (0 : ℝ) < Nat.gcd d₁ d₂ := by
        exact_mod_cast Nat.gcd_pos_of_pos_left _ (mem_Icc.mp h1).1
      rw [eq_div_iff hg.ne']; rw [mul_comm]; exact_mod_cast this
    calc (((Icc 1 B).filter (fun b => Nat.lcm d₁ d₂ ∣ b)).card : ℝ)
        ≤ (B : ℝ) / Nat.lcm d₁ d₂ := count_multiples B _
      _ = B * (Nat.gcd d₁ d₂ / ((d₁ : ℝ) * d₂)) := by rw [hl]; field_simp
      _ ≤ B * ((∑ g ∈ Icc 1 B, if g ∣ d₁ ∧ g ∣ d₂ then (g : ℝ) else 0) / ((d₁ : ℝ) * d₂)) := by
          gcongr; exact gcd_le_sum_common B d₁ d₂ h1
      _ = _ := by rw [sum_div]
  calc ∑ d₁ ∈ Icc 1 B, ∑ d₂ ∈ Icc 1 B, (((Icc 1 B).filter (fun b => Nat.lcm d₁ d₂ ∣ b)).card : ℝ)
      ≤ ∑ d₁ ∈ Icc 1 B, ∑ d₂ ∈ Icc 1 B,
          B * ∑ g ∈ Icc 1 B, (if g ∣ d₁ ∧ g ∣ d₂ then (g : ℝ) else 0) / ((d₁ : ℝ) * d₂) :=
        sum_le_sum fun d₁ h1 => sum_le_sum fun d₂ h2 => step2 d₁ h1 d₂ h2
    _ = B * ∑ g ∈ Icc 1 B, (g : ℝ) *
          ((∑ d₁ ∈ Icc 1 B, if g ∣ d₁ then (1 : ℝ) / d₁ else 0) *
           (∑ d₂ ∈ Icc 1 B, if g ∣ d₂ then (1 : ℝ) / d₂ else 0)) := by
        rw [mul_sum]
        simp_rw [sum_mul_sum, mul_sum]
        conv_lhs => arg 2; ext d₁; rw [sum_comm]
        conv_lhs => rw [sum_comm]
        refine sum_congr rfl fun g _ => sum_congr rfl fun d₁ _ => sum_congr rfl fun d₂ _ => ?_
        by_cases a1 : g ∣ d₁ <;> by_cases a2 : g ∣ d₂ <;> simp [a1, a2] <;> (try ring) <;> (try simp)
    _ ≤ B * ∑ g ∈ Icc 1 B, (g : ℝ) * (((1 / (g : ℝ)) * Hs B) * ((1 / (g : ℝ)) * Hs B)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg B)
        refine sum_le_sum fun g hg => ?_
        have s := sum_inv_multiples B g (mem_Icc.mp hg).1
        have nn : 0 ≤ ∑ d ∈ Icc 1 B, (if g ∣ d then (1 : ℝ) / d else 0) :=
          sum_nonneg fun d _ => by split_ifs <;> positivity
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg g)
        exact mul_le_mul s s nn (le_trans nn s)
    _ = B * Hs B ^ 3 := by
        congr 1
        have : ∀ g ∈ Icc 1 B, (g : ℝ) * (((1 / (g : ℝ)) * Hs B) * ((1 / (g : ℝ)) * Hs B)) =
            (1 / (g : ℝ)) * Hs B ^ 2 := by
          intro g hg
          have : (0 : ℝ) < g := by exact_mod_cast (mem_Icc.mp hg).1
          field_simp
        rw [sum_congr rfl this, ← sum_mul]
        unfold Hs; ring

end

end H1ADivisor

#print axioms H1ADivisor.divisor_sq_sum
