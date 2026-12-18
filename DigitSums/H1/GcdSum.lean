import Mathlib
import DigitSums.H1.Defs

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

theorem GcdSum_aux_count (a b d : ℕ) (hab : a ≤ b) :
    ((Finset.Ioc a b).filter (fun q => d ∣ q)).card + a / d = b / d := by
  have h0 : Finset.Ioc 0 a ∪ Finset.Ioc a b = Finset.Ioc 0 b :=
    Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hab
  have h1 := Nat.Ioc_filter_dvd_card_eq_div b d
  have h2 := Nat.Ioc_filter_dvd_card_eq_div a d
  rw [← h0, Finset.filter_union, Finset.card_union_of_disjoint] at h1
  · omega
  · exact Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le (le_refl a))

theorem GcdSum_aux_real (Y : ℝ) (hY : 0 < Y) (d : ℕ) (hd : 1 ≤ d) :
    (((Spec.dyadic Y).filter (fun q => d ∣ q)).card : ℝ) ≤ 3 * Y / d ∨
      (((Spec.dyadic Y).filter (fun q => d ∣ q)).card = 0) := by
  unfold Spec.dyadic
  have hab : ⌊Y⌋₊ ≤ ⌊2 * Y⌋₊ := Nat.floor_le_floor (by linarith)
  have hc := GcdSum_aux_count _ _ d hab
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases hd2 : (d : ℝ) ≤ 2 * Y
  · left
    set c := ((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun q => d ∣ q)).card
    have e1 : (⌊Y⌋₊ / d : ℕ) = ⌊Y / d⌋₊ := (Nat.floor_div_natCast Y d).symm
    have e2 : (⌊2 * Y⌋₊ / d : ℕ) = ⌊2 * Y / d⌋₊ := (Nat.floor_div_natCast (2 * Y) d).symm
    rw [e1, e2] at hc
    have hr : (c : ℝ) + ⌊Y / d⌋₊ = ⌊2 * Y / d⌋₊ := by exact_mod_cast hc
    have f1 : (⌊2 * Y / d⌋₊ : ℝ) ≤ 2 * Y / d := Nat.floor_le (by positivity)
    have f2 : Y / d - 1 < (⌊Y / d⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have f3 : (1 : ℝ) ≤ 2 * Y / d := by rw [le_div_iff₀ hdpos]; linarith
    have : 3 * Y / d = Y / d + 2 * Y / d := by ring
    have : 2 * Y / d = 2 * (Y / d) := by ring
    linarith
  · right
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q hq hdq
    rw [Finset.mem_Ioc] at hq
    have hq0 : 0 < q := by omega
    have := Nat.le_of_dvd hq0 hdq
    have h3 : (q : ℝ) ≤ 2 * Y := (Nat.le_floor_iff (by linarith)).1 hq.2 |> fun h => by
      exact_mod_cast (Nat.floor_le (by linarith) |> fun h' => le_trans (by exact_mod_cast hq.2) h')
    have : (d : ℝ) ≤ q := by exact_mod_cast this
    linarith

theorem GcdSum_aux_gcd (q k : ℕ) (hk : 1 ≤ k) :
    (Nat.gcd q k : ℝ) = ∑ d ∈ k.divisors, if d ∣ q then (Nat.totient d : ℝ) else 0 := by
  rw [← Finset.sum_filter]
  have : k.divisors.filter (fun d => d ∣ q) = (Nat.gcd q k).divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h2, h1⟩, by positivity⟩
    · rintro ⟨⟨h2, h1⟩, _⟩; exact ⟨⟨h1, by omega⟩, h2⟩
  rw [this]
  exact_mod_cast (Nat.sum_totient (Nat.gcd q k)).symm

theorem gcd_sum_dyadic (Y : ℝ) (hY : 0 < Y) (k : ℕ) (hk : 1 ≤ k) :
    (∑ q ∈ Spec.dyadic Y, (Nat.gcd q k : ℝ)) ≤ 4 * Y * (k.divisors.card : ℝ) := by
  have step : ∀ d ∈ k.divisors, (∑ q ∈ Spec.dyadic Y, if d ∣ q then (Nat.totient d : ℝ) else 0)
      ≤ 3 * Y := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    have ht : (Nat.totient d : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
    rcases GcdSum_aux_real Y hY d hd1 with h | h
    · calc (((Spec.dyadic Y).filter (fun q => d ∣ q)).card : ℝ) * (Nat.totient d : ℝ)
          ≤ (3 * Y / d) * d := by gcongr
        _ = 3 * Y := by field_simp
    · rw [h]; simp; linarith
  calc (∑ q ∈ Spec.dyadic Y, (Nat.gcd q k : ℝ))
      = ∑ q ∈ Spec.dyadic Y, ∑ d ∈ k.divisors, if d ∣ q then (Nat.totient d : ℝ) else 0 :=
        Finset.sum_congr rfl (fun q _ => GcdSum_aux_gcd q k hk)
    _ = ∑ d ∈ k.divisors, ∑ q ∈ Spec.dyadic Y, if d ∣ q then (Nat.totient d : ℝ) else 0 :=
        Finset.sum_comm
    _ ≤ ∑ d ∈ k.divisors, 3 * Y := Finset.sum_le_sum step
    _ = 3 * Y * (k.divisors.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 4 * Y * (k.divisors.card : ℝ) := by
        have : (0 : ℝ) ≤ k.divisors.card := Nat.cast_nonneg _
        nlinarith

end DigitSums.H1
