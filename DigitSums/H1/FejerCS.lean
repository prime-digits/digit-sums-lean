import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.TypeIIDefs
import DigitSums.H1.FejerMajorant
import DigitSums.H1.RamanujanFormula

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

namespace FejerCSAux

lemma e_add (a b : ℝ) : Spec.e (a + b) = Spec.e a * Spec.e b := by
  unfold Spec.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_conj (y : ℝ) : (starRingEnd ℂ) (Spec.e y) = Spec.e (-y) := by
  unfold Spec.e
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

lemma norm_e (y : ℝ) : ‖Spec.e y‖ = 1 := by
  unfold Spec.e
  rw [Complex.norm_exp]
  simp

lemma sq_cast (z : ℂ) : (((‖z‖ ^ 2 : ℝ)) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [RCLike.mul_conj]; push_cast; rfl

/-- Row count: for fixed `a < K`, the sum over `b` reindexes by `k = a - b`. -/
lemma row (K a : ℕ) (ha : a < K) (f : ℤ → ℂ) :
    ∑ b ∈ range K, f ((a : ℤ) - b) =
      ∑ k ∈ Ioo (-(K : ℤ)) K, if (0 ≤ (a : ℤ) - k ∧ (a : ℤ) - k < K) then f k else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun b => (a : ℤ) - b) (fun k => ((a : ℤ) - k).toNat) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [coe_range, Set.mem_Iio, mem_range, coe_filter, mem_filter, mem_Ioo] at hb ⊢
    omega
  · intro k hk
    simp only [coe_range, Set.mem_Iio, mem_range, coe_filter, mem_filter, mem_Ioo] at hk ⊢
    omega
  · intro b hb
    simp only [coe_range, Set.mem_Iio, mem_range] at hb
    omega
  · intro k hk
    simp only [coe_filter, mem_filter, mem_Ioo] at hk
    omega
  · intro b _; rfl

lemma card_row (K : ℕ) (k : ℤ) (hk : k ∈ Ioo (-(K : ℤ)) K) :
    (((range K).filter (fun a : ℕ => 0 ≤ (a : ℤ) - k ∧ (a : ℤ) - k < K)).card : ℤ)
      = K - |k| := by
  rw [mem_Ioo] at hk
  have hset : (range K).filter (fun a : ℕ => 0 ≤ (a : ℤ) - k ∧ (a : ℤ) - k < K)
      = Ico k.toNat (K - (-k).toNat) := by
    ext a
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hset, Nat.card_Ico]
  rcases le_total 0 k with h | h
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_nonpos h]; omega

lemma count (K : ℕ) (f : ℤ → ℂ) :
    ∑ a ∈ range K, ∑ b ∈ range K, f ((a : ℤ) - b) =
      ∑ k ∈ Ioo (-(K : ℤ)) K, (((K : ℤ) - |k| : ℤ) : ℂ) * f k := by
  rw [Finset.sum_congr rfl (fun a ha => row K a (mem_range.mp ha) f), Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← card_row K k hk, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  push_cast
  ring

/-- Quadratic-form expansion with the Fejér weights. -/
lemma expand {ι : Type*} (J : Finset ι) (c : ι → ℂ) (x : ι → ℝ) (K : ℕ) :
    (((∑ k ∈ Ioo (-(K : ℤ)) K, ((K : ℝ) - |(k : ℝ)|) *
        ‖∑ j ∈ J, c j * Spec.e (k * x j)‖ ^ 2 : ℝ)) : ℂ) =
      ∑ j ∈ J, ∑ j' ∈ J, c j * (starRingEnd ℂ) (c j') *
        (((‖∑ a ∈ range K, Spec.e (a * (x j - x j'))‖ ^ 2 : ℝ)) : ℂ) := by
  have h1 : ∀ k : ℤ, (((‖∑ j ∈ J, c j * Spec.e (k * x j)‖ ^ 2 : ℝ)) : ℂ) =
      ∑ j ∈ J, ∑ j' ∈ J, c j * (starRingEnd ℂ) (c j') * Spec.e (k * (x j - x j')) := by
    intro k
    rw [sq_cast, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [map_mul, e_conj, show (k : ℝ) * (x j - x j') = k * x j + -(k * x j') by ring, e_add]
    ring
  have h2 : ∀ y : ℝ, ∑ k ∈ Ioo (-(K : ℤ)) K, (((K : ℝ) - |(k : ℝ)| : ℝ) : ℂ) * Spec.e (k * y)
      = (((‖∑ a ∈ range K, Spec.e (a * y)‖ ^ 2 : ℝ)) : ℂ) := by
    intro y
    have := count K (fun k => Spec.e (k * y))
    have hw : ∀ k : ℤ, (((K : ℝ) - |(k : ℝ)| : ℝ) : ℂ) = (((K : ℤ) - |k| : ℤ) : ℂ) := by
      intro k; push_cast; rw [← Int.cast_abs, Complex.ofReal_intCast]
    simp_rw [hw]
    rw [← this, sq_cast, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [e_conj, ← e_add]
    congr 1
    push_cast
    ring
  push_cast
  simp_rw [← Complex.ofReal_pow]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [← h2]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring


lemma weight_nonneg (K : ℕ) (k : ℤ) (hk : k ∈ Ioo (-(K : ℤ)) K) : 0 ≤ (K : ℝ) - |(k : ℝ)| := by
  rw [mem_Ioo] at hk
  have h1 : |k| ≤ (K : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  have h2 : ((|k| : ℤ) : ℝ) ≤ ((K : ℤ) : ℝ) := by exact_mod_cast h1
  rw [Int.cast_abs] at h2
  push_cast at h2
  linarith

/-- Positivity comparison: unimodular-bounded coefficients versus all ones. -/
lemma compare {ι : Type*} (J : Finset ι) (c : ι → ℂ) (x : ι → ℝ) (K : ℕ)
    (hc : ∀ j ∈ J, ‖c j‖ ≤ 1) :
    ∑ k ∈ Ioo (-(K : ℤ)) K, ((K : ℝ) - |(k : ℝ)|) * ‖∑ j ∈ J, c j * Spec.e (k * x j)‖ ^ 2 ≤
      ∑ k ∈ Ioo (-(K : ℤ)) K, ((K : ℝ) - |(k : ℝ)|) * ‖∑ j ∈ J, Spec.e (k * x j)‖ ^ 2 := by
  set t : ι → ι → ℝ := fun j j' => ‖∑ a ∈ range K, Spec.e (a * (x j - x j'))‖ ^ 2 with ht
  have hL0 : 0 ≤ ∑ k ∈ Ioo (-(K : ℤ)) K,
      ((K : ℝ) - |(k : ℝ)|) * ‖∑ j ∈ J, c j * Spec.e (k * x j)‖ ^ 2 :=
    Finset.sum_nonneg fun k hk => mul_nonneg (weight_nonneg K k hk) (sq_nonneg _)
  have hR : ∑ k ∈ Ioo (-(K : ℤ)) K, ((K : ℝ) - |(k : ℝ)|) * ‖∑ j ∈ J, Spec.e (k * x j)‖ ^ 2
      = ∑ j ∈ J, ∑ j' ∈ J, t j j' := by
    apply Complex.ofReal_injective
    have := expand J (fun _ => 1) x K
    simp only [one_mul, map_one] at this
    rw [this]
    simp only [ht, Complex.ofReal_sum]
  rw [hR]
  calc _ = ‖(((∑ k ∈ Ioo (-(K : ℤ)) K,
          ((K : ℝ) - |(k : ℝ)|) * ‖∑ j ∈ J, c j * Spec.e (k * x j)‖ ^ 2 : ℝ)) : ℂ)‖ :=
        (Complex.norm_of_nonneg hL0).symm
    _ = ‖∑ j ∈ J, ∑ j' ∈ J, c j * (starRingEnd ℂ) (c j') * ((t j j' : ℝ) : ℂ)‖ := by
        rw [expand]
    _ ≤ ∑ j ∈ J, ∑ j' ∈ J, ‖c j * (starRingEnd ℂ) (c j') * ((t j j' : ℝ) : ℂ)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _)
    _ ≤ ∑ j ∈ J, ∑ j' ∈ J, t j j' := by
        refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun j' hj' => ?_
        have ht0 : 0 ≤ t j j' := sq_nonneg _
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg ht0]
        have h1 := hc j hj
        have h2 := hc j' hj'
        have : ‖c j‖ * ‖c j'‖ ≤ 1 :=
          mul_le_one₀ h1 (norm_nonneg _) h2
        nlinarith [norm_nonneg (c j), norm_nonneg (c j')]

lemma sum_ite_subset {s t : Finset ℕ} (hts : t ⊆ s) (f : ℕ → ℂ) :
    ∑ i ∈ s, (if i ∈ t then f i else 0) = ∑ i ∈ t, f i := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hts]

/-- Unimodular sign. -/
def xi (z : ℂ) : ℂ := (starRingEnd ℂ) z / (‖z‖ : ℂ)

lemma xi_mul (z : ℂ) : xi z * z = (‖z‖ : ℂ) := by
  unfold xi
  by_cases hz : z = 0
  · simp [hz]
  · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
    field_simp
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring

lemma norm_xi_le (z : ℂ) : ‖xi z‖ ≤ 1 := by
  unfold xi
  rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg (norm_nonneg z)]
  exact div_self_le_one _

lemma ramanujan_mul (q p : ℕ) (hq : 1 ≤ q) (hqp : Nat.Coprime q p) (k : ℤ) :
    ramanujan q (k * p) = ramanujan q k := by
  rw [ramanujan_eq q hq, ramanujan_eq q hq]
  congr 1
  ext e
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨he, hq0⟩, hd⟩
    refine ⟨⟨he, hq0⟩, ?_⟩
    have hcop : Nat.Coprime e p := Nat.Coprime.coprime_dvd_left he hqp
    have hic : IsCoprime (e : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    exact hic.dvd_of_dvd_mul_right hd
  · rintro ⟨h1, hd⟩
    exact ⟨h1, Dvd.dvd.mul_right hd _⟩


/-- Units index set `U q = {1 ≤ j < q, (j,q)=1}`. -/
def U (q : ℕ) : Finset ℕ := (Finset.Ico 1 q).filter (fun j : ℕ => Nat.Coprime j q)

/-- Prime-side index set of `Ld`. -/
def Pf (P : ℝ) (d q : ℕ) : Finset ℕ :=
  (Spec.dyadic P).filter (fun p : ℕ => Nat.Coprime p q ∧ Nat.Coprime p d)

def theta (h : ℤ) (s q j : ℕ) : ℝ := (h : ℝ) / s + (j : ℝ) / q

def Sfun (α : ℕ → ℂ) (P : ℝ) (d : ℕ) (h : ℤ) (s q j : ℕ) (y : ℝ) : ℂ :=
  ∑ p ∈ Pf P d q, α p * Spec.e ((p : ℝ) * y * theta h s q j)

def zq (α β : ℕ → ℂ) (P M : ℝ) (d : ℕ) (h : ℤ) (s q j : ℕ) : ℂ :=
  ∑ m ∈ Spec.dyadic M, β m * Sfun α P d h s q j m

def T (α β : ℕ → ℂ) (P M Q : ℝ) (d : ℕ) (h : ℤ) (s : ℕ) (y : ℝ) : ℂ :=
  ∑ q ∈ Spec.dyadic (Q / d), ∑ j ∈ U q, xi (zq α β P M d h s q j) * Sfun α P d h s q j y

lemma Ld_eq (α β : ℕ → ℂ) (P M Q : ℝ) (d : ℕ) (h : ℤ) (s : ℕ) :
    Ld α β P M Q d h s = ∑ q ∈ Spec.dyadic (Q / d), ∑ j ∈ U q, ‖zq α β P M d h s q j‖ := rfl

lemma Ld_cast (α β : ℕ → ℂ) (P M Q : ℝ) (d : ℕ) (h : ℤ) (s : ℕ) :
    ((Ld α β P M Q d h s : ℝ) : ℂ) = ∑ m ∈ Spec.dyadic M, β m * T α β P M Q d h s m := by
  rw [Ld_eq]
  push_cast
  simp_rw [← xi_mul]
  unfold T zq
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
  ring

lemma Ld_nonneg (α β : ℕ → ℂ) (P M Q : ℝ) (d : ℕ) (h : ℤ) (s : ℕ) :
    0 ≤ Ld α β P M Q d h s := by
  rw [Ld_eq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma step1 (α β : ℕ → ℂ) (P M Q : ℝ) (d : ℕ) (h : ℤ) (s : ℕ) :
    (Ld α β P M Q d h s) ^ 2 ≤ (∑ m ∈ Spec.dyadic M, ‖β m‖ ^ 2) *
      ∑ m ∈ Spec.dyadic M, ‖T α β P M Q d h s m‖ ^ 2 := by
  have h0 := Ld_nonneg α β P M Q d h s
  have h1 : Ld α β P M Q d h s ≤ ∑ m ∈ Spec.dyadic M, ‖β m‖ * ‖T α β P M Q d h s m‖ := by
    calc Ld α β P M Q d h s = ‖((Ld α β P M Q d h s : ℝ) : ℂ)‖ :=
          (Complex.norm_of_nonneg h0).symm
      _ = ‖∑ m ∈ Spec.dyadic M, β m * T α β P M Q d h s m‖ := by rw [Ld_cast]
      _ ≤ ∑ m ∈ Spec.dyadic M, ‖β m * T α β P M Q d h s m‖ := norm_sum_le _ _
      _ = _ := by simp_rw [norm_mul]
  calc (Ld α β P M Q d h s) ^ 2
      ≤ (∑ m ∈ Spec.dyadic M, ‖β m‖ * ‖T α β P M Q d h s m‖) ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _


lemma W_nonneg (K : ℕ) (hK : 0 < K) (k : ℤ) (hk : k ∈ Ioo (-(K : ℤ)) K) :
    0 ≤ 1 - |(k : ℝ)| / K := by
  have h1 := weight_nonneg K k hk
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rw [sub_nonneg, div_le_one hK']
  linarith

lemma fejerK_pos (M : ℝ) : 0 < fejerK M := by unfold fejerK; omega

lemma step2 (F : ℝ → ℂ) (M : ℝ) (hM : 1 ≤ M) :
    ∑ m ∈ Spec.dyadic M, ‖F m‖ ^ 2 ≤ 2 * ∑ k ∈ Ioo (-(fejerK M : ℤ)) (fejerK M),
      (1 - |(k : ℝ)| / fejerK M) * ‖F (((⌊3 / 2 * M⌋ + k : ℤ)) : ℝ)‖ ^ 2 := by
  set K := fejerK M with hKdef
  set m0 : ℤ := ⌊3 / 2 * M⌋ with hm0
  have hKpos : 0 < K := fejerK_pos M
  have hKc : (K : ℝ) = 2 * ((⌈M⌉ : ℤ) : ℝ) + 2 := by
    have h1 := Int.natCast_ceil_eq_ceil (show (0 : ℝ) ≤ M by linarith)
    have h2 : (((⌈M⌉₊ : ℕ) : ℤ) : ℝ) = ((⌈M⌉ : ℤ) : ℝ) := by rw [h1]
    rw [hKdef]; unfold fejerK
    push_cast at h2 ⊢
    rw [h2]
  have key : ∀ m ∈ Spec.dyadic M, ((m : ℤ) - m0 ∈ Ioo (-(K : ℤ)) K) ∧
      1 ≤ 2 * (1 - |((((m : ℤ) - m0 : ℤ)) : ℝ)| / K) := by
    intro m hm
    unfold Spec.dyadic at hm
    rw [mem_Ioc] at hm
    have hMm : M < (m : ℝ) := by
      have := Nat.lt_floor_add_one M
      have h3 : ((⌊M⌋₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
      push_cast at h3
      linarith
    have hm2 : (m : ℝ) ≤ 2 * M := by
      have h3 : (m : ℝ) ≤ (⌊2 * M⌋₊ : ℝ) := by exact_mod_cast hm.2
      have := Nat.floor_le (show (0 : ℝ) ≤ 2 * M by linarith)
      linarith
    have hf := fejer_majorant M hM (m : ℤ) ⟨by push_cast; exact hMm, by push_cast; exact hm2⟩
    rw [← hKc] at hf
    have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
    set D := 1 - |(((m : ℤ) : ℝ)) - (m0 : ℝ)| / K with hD
    have hD2 : 1 / 2 ≤ D := by
      by_contra hc
      push_neg at hc
      have : max 0 D < 1 / 2 := max_lt (by norm_num) hc
      linarith
    have hcast : ((((m : ℤ) - m0 : ℤ)) : ℝ) = (((m : ℤ) : ℝ)) - (m0 : ℝ) := by push_cast; ring
    refine ⟨?_, ?_⟩
    · have hab : |(((m : ℤ) : ℝ)) - (m0 : ℝ)| / K ≤ 1 / 2 := by linarith
      rw [div_le_iff₀ hKr] at hab
      have hlt : |((((m : ℤ) - m0 : ℤ)) : ℝ)| < (K : ℝ) := by rw [hcast]; linarith
      rw [← Int.cast_abs] at hlt
      have hlt' : |(m : ℤ) - m0| < (K : ℤ) := by exact_mod_cast hlt
      rw [mem_Ioo]
      exact ⟨by linarith [neg_abs_le ((m : ℤ) - m0)], lt_of_le_of_lt (le_abs_self _) hlt'⟩
    · rw [hcast]; linarith
  have hinj : Set.InjOn (fun m : ℕ => (m : ℤ) - m0) (Spec.dyadic M : Set ℕ) := by
    intro a _ b _ hab
    simp only at hab
    omega
  calc ∑ m ∈ Spec.dyadic M, ‖F m‖ ^ 2
      ≤ ∑ m ∈ Spec.dyadic M, 2 * ((1 - |((((m : ℤ) - m0 : ℤ)) : ℝ)| / K) *
          ‖F (((m0 + ((m : ℤ) - m0) : ℤ)) : ℝ)‖ ^ 2) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hF : F (((m0 + ((m : ℤ) - m0) : ℤ)) : ℝ) = F m := by
          congr 1; push_cast; ring
        rw [hF, ← mul_assoc]
        exact le_mul_of_one_le_left (sq_nonneg _) (key m hm).2
    _ = ∑ k ∈ (Spec.dyadic M).image (fun m : ℕ => (m : ℤ) - m0),
          2 * ((1 - |(k : ℝ)| / K) * ‖F (((m0 + k : ℤ)) : ℝ)‖ ^ 2) :=
        (Finset.sum_image (f := fun k : ℤ => 2 * ((1 - |(k : ℝ)| / K) *
          ‖F (((m0 + k : ℤ)) : ℝ)‖ ^ 2)) hinj).symm
    _ ≤ ∑ k ∈ Ioo (-(K : ℤ)) K, 2 * ((1 - |(k : ℝ)| / K) * ‖F (((m0 + k : ℤ)) : ℝ)‖ ^ 2) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro k hk
          rw [mem_image] at hk
          obtain ⟨m, hm, rfl⟩ := hk
          exact (key m hm).1
        · intro k hk _
          exact mul_nonneg (by norm_num) (mul_nonneg (W_nonneg K hKpos k hk) (sq_nonneg _))
    _ = _ := by rw [Finset.mul_sum]


def Jset (P Q : ℝ) (d : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  (Spec.dyadic (Q / d)).sigma (fun q => ((range q).filter (fun j => Nat.Coprime j q)) ×ˢ
    ((Spec.dyadic P).filter (fun p => Nat.Coprime q p)))

def xpt (h : ℤ) (s : ℕ) (t : Σ _ : ℕ, ℕ × ℕ) : ℝ := (t.2.2 : ℝ) * theta h s t.1 t.2.1

def cpt (α β : ℕ → ℂ) (P M : ℝ) (d : ℕ) (h : ℤ) (s : ℕ) (m0 : ℤ) (t : Σ _ : ℕ, ℕ × ℕ) : ℂ :=
  (if t.2.1 ∈ U t.1 then xi (zq α β P M d h s t.1 t.2.1) else 0) *
    (if t.2.2 ∈ Pf P d t.1 then α t.2.2 else 0) *
    Spec.e ((t.2.2 : ℝ) * (m0 : ℝ) * theta h s t.1 t.2.1)

lemma norm_cpt (α β : ℕ → ℂ) (hα1 : ∀ p, ‖α p‖ ≤ 1) (P M : ℝ) (d : ℕ) (h : ℤ) (s : ℕ)
    (m0 : ℤ) (t : Σ _ : ℕ, ℕ × ℕ) : ‖cpt α β P M d h s m0 t‖ ≤ 1 := by
  unfold cpt
  rw [norm_mul, norm_mul, norm_e, mul_one]
  have h1 : ‖(if t.2.1 ∈ U t.1 then xi (zq α β P M d h s t.1 t.2.1) else 0)‖ ≤ 1 := by
    split_ifs
    · exact norm_xi_le _
    · simp
  have h2 : ‖(if t.2.2 ∈ Pf P d t.1 then α t.2.2 else 0)‖ ≤ 1 := by
    split_ifs
    · exact hα1 _
    · simp
  exact mul_le_one₀ h1 (norm_nonneg _) h2

lemma U_sub (q : ℕ) : U q ⊆ (range q).filter (fun j => Nat.Coprime j q) := by
  intro j hj
  unfold U at hj
  simp only [mem_filter, mem_Ico, mem_range] at hj ⊢
  exact ⟨hj.1.2, hj.2⟩

lemma Pf_sub (P : ℝ) (d q : ℕ) : Pf P d q ⊆ (Spec.dyadic P).filter (fun p => Nat.Coprime q p) := by
  intro p hp
  unfold Pf at hp
  simp only [mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1.symm⟩

lemma R1 (α β : ℕ → ℂ) (P M Q : ℝ) (d : ℕ) (h : ℤ) (s : ℕ) (m0 k : ℤ) :
    T α β P M Q d h s (((m0 + k : ℤ)) : ℝ) =
      ∑ t ∈ Jset P Q d, cpt α β P M d h s m0 t * Spec.e (k * xpt h s t) := by
  unfold Jset T
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_product, ← sum_ite_subset (U_sub q)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hjU : j ∈ U q
  · rw [if_pos hjU]
    unfold Sfun
    rw [Finset.mul_sum, ← sum_ite_subset (Pf_sub P d q)]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [cpt, xpt]
    rw [if_pos hjU]
    split_ifs with hp
    · rw [mul_assoc (xi _) (α p), mul_assoc (xi _), mul_assoc (α p), ← e_add]
      congr 3
      push_cast
      ring
    · simp
  · rw [if_neg hjU]
    symm
    apply Finset.sum_eq_zero
    intro p _
    dsimp only [cpt]
    rw [if_neg hjU]
    simp

lemma R2 (P Q : ℝ) (d : ℕ) (h : ℤ) (s : ℕ) (k : ℤ) :
    fejerInner P (Q / d) h s k = ∑ t ∈ Jset P Q d, Spec.e (k * xpt h s t) := by
  unfold fejerInner Jset
  rw [Finset.sum_sigma]
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq1 : 1 ≤ q := by
    unfold Spec.dyadic at hq
    rw [mem_Ioc] at hq
    omega
  rw [Finset.sum_product, Finset.sum_comm, ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [mem_filter] at hp
  rw [← ramanujan_mul q p hq1 hp.2 k]
  unfold ramanujan
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [xpt]
  rw [← e_add]
  congr 1
  unfold theta
  push_cast
  ring

lemma step3 (α β : ℕ → ℂ) (hα1 : ∀ p, ‖α p‖ ≤ 1) (P M Q : ℝ) (d : ℕ) (h : ℤ) (s : ℕ)
    (m0 : ℤ) :
    ∑ k ∈ Ioo (-(fejerK M : ℤ)) (fejerK M),
      (1 - |(k : ℝ)| / fejerK M) * ‖T α β P M Q d h s (((m0 + k : ℤ)) : ℝ)‖ ^ 2 ≤
    ∑ k ∈ Ioo (-(fejerK M : ℤ)) (fejerK M),
      (1 - |(k : ℝ)| / fejerK M) * ‖fejerInner P (Q / d) h s k‖ ^ 2 := by
  have hK : (0 : ℝ) < fejerK M := by exact_mod_cast fejerK_pos M
  have hW : ∀ (k : ℤ) (X : ℝ), (1 - |(k : ℝ)| / fejerK M) * X =
      (((fejerK M : ℝ) - |(k : ℝ)|) * X) / fejerK M := by
    intro k X; field_simp
  simp_rw [hW, ← Finset.sum_div, R1, R2]
  apply div_le_div_of_nonneg_right _ hK.le
  exact compare _ _ _ _ (fun t _ => norm_cpt α β hα1 P M d h s m0 t)

end FejerCSAux

open FejerCSAux in
theorem fejer_cs (P M Q : ℝ) (hP : 1 ≤ P) (hM : 1 ≤ M) (d : ℕ) (hd : 1 ≤ d) (s : ℕ) (hs : 1 ≤ s)
    (h : ℤ) (α β : ℕ → ℂ) (hα1 : ∀ p, ‖α p‖ ≤ 1) :
    (Ld α β P M Q d h s) ^ 2 ≤ 2 * (∑ m ∈ Spec.dyadic M, ‖β m‖ ^ 2) *
      ∑ k ∈ Finset.Ioo (-(fejerK M : ℤ)) (fejerK M),
        (1 - |(k : ℝ)| / fejerK M) * ‖fejerInner P (Q / d) h s k‖ ^ 2 := by
  have hB : 0 ≤ ∑ m ∈ Spec.dyadic M, ‖β m‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc (Ld α β P M Q d h s) ^ 2
      ≤ (∑ m ∈ Spec.dyadic M, ‖β m‖ ^ 2) *
          ∑ m ∈ Spec.dyadic M, ‖T α β P M Q d h s m‖ ^ 2 := step1 α β P M Q d h s
    _ ≤ (∑ m ∈ Spec.dyadic M, ‖β m‖ ^ 2) * (2 * ∑ k ∈ Ioo (-(fejerK M : ℤ)) (fejerK M),
          (1 - |(k : ℝ)| / fejerK M) *
            ‖T α β P M Q d h s (((⌊3 / 2 * M⌋ + k : ℤ)) : ℝ)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (step2 _ M hM) hB
    _ ≤ (∑ m ∈ Spec.dyadic M, ‖β m‖ ^ 2) * (2 * ∑ k ∈ Ioo (-(fejerK M : ℤ)) (fejerK M),
          (1 - |(k : ℝ)| / fejerK M) * ‖fejerInner P (Q / d) h s k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (step3 α β hα1 P M Q d h s _) (by norm_num)) hB
    _ = _ := by ring

end DigitSums.H1
