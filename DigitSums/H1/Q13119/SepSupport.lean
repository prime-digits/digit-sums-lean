import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.SpecB7LargeBase
import DigitSums.H1.B7LargeBaseWire
import DigitSums.H1.Q13119.Spec
import DigitSums.H1.Q13119.SepElem

open Finset
open scoped BigOperators Classical

noncomputable section

namespace DigitSums.H1.Q13119NS.SepSupport

open SpecB7LargeBase (e Phi digitAt)
open B7LargeBaseWire (dft digitPhaseProd digitPhaseProd_dft norm_Phi_le_one)
open DigitSums.H1.Q13119NS.SepElem

/-- Step: a vanishing-weight digit forces one more factor `b` in the frequency. -/
lemma dvd_step (b m h : ℕ) (hb : 1 ≤ b) (hm : b ^ m ∣ h)
    (hne : Phi b (0 - (h : ℝ) / (b : ℝ) ^ (m + 1)) ≠ 0) : b ^ (m + 1) ∣ h := by
  obtain ⟨h1, rfl⟩ := hm
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hbm : (b : ℝ) ^ m ≠ 0 := pow_ne_zero _ hb0
  have ht : (0 : ℝ) - ((b ^ m * h1 : ℕ) : ℝ) / (b : ℝ) ^ (m + 1) = -((h1 : ℝ) / b) := by
    push_cast; rw [pow_succ]; field_simp; ring
  rw [ht] at hne
  by_contra hnd
  apply hne
  have hnd1 : ¬ b ∣ h1 := fun hh => hnd (by rw [pow_succ]; exact mul_dvd_mul_left _ hh)
  apply Phi_eq_zero
  · exact ⟨-(h1 : ℤ), by push_cast; field_simp⟩
  · rintro ⟨z, hz⟩
    apply hnd1
    have : (h1 : ℝ) = -(z : ℝ) * b := by
      field_simp at hz; linarith
    have h2 : (h1 : ℤ) = -z * b := by exact_mod_cast this
    exact Int.natCast_dvd_natCast.mp ⟨-z, by rw [h2]; ring⟩


/-- Top digit: `b` even, `Φ_b(1/2 - h'/b) ≠ 0` forces `h' ≡ b/2 (mod b)`. -/
lemma top_digit (b h' : ℕ) (hbe : Even b) (hb : 2 ≤ b)
    (hne : Phi b (1 / 2 - (h' : ℝ) / b) ≠ 0) : (b : ℤ) ∣ (h' : ℤ) - ((b / 2 : ℕ) : ℤ) := by
  obtain ⟨c, hc⟩ := hbe
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hc2 : b / 2 = c := by omega
  by_contra hnd
  apply hne
  apply Phi_eq_zero
  · refine ⟨(c : ℤ) - h', ?_⟩
    have : (b : ℝ) = c + c := by exact_mod_cast hc
    push_cast
    field_simp
    rw [this]; ring
  · rintro ⟨z, hz⟩
    apply hnd
    have hbR : (b : ℝ) = c + c := by exact_mod_cast hc
    have h1 : (h' : ℝ) = c - z * b := by
      field_simp at hz
      rw [hbR] at hz ⊢
      linarith
    have h2 : (h' : ℤ) = c - z * b := by exact_mod_cast h1
    rw [hc2]
    exact ⟨-z, by rw [h2]; ring⟩

/-- **(A) 2-adic support.**  `b` even, `α = 1/2`, `J ⊆ [0,L)` nonempty with top position `j0 = max J`,
`k = j0 + 1`: every nonzero coefficient of the block phase on `ℤ/b^Lℤ` sits at `h = b^{L-k} h'` with
`h' ≡ b/2 (mod b)`; i.e. the frequency is `h/b^L = h'/b^k`. -/
theorem blockPhase_dft_support (b L : ℕ) (hb : 2 ≤ b) (hbe : Even b) (J : Finset ℕ)
    (hJ : J ⊆ range L) (hne : J.Nonempty) (h : ℕ)
    (hnz : dft (b ^ L) (DigitSums.H1.Q13119NS.Spec.blockPhase b (1 / 2) J) h ≠ 0) :
    ∃ h' : ℕ, h = b ^ (L - (J.max' hne + 1)) * h' ∧
      (b : ℤ) ∣ (h' : ℤ) - ((b / 2 : ℕ) : ℤ) := by
  have hfun : DigitSums.H1.Q13119NS.Spec.blockPhase b (1 / 2) J =
      digitPhaseProd b L (fun j => if j ∈ J then (1 / 2 : ℝ) else 0) := by
    funext n; exact blockPhase_eq_digitPhaseProd b L (1 / 2) J hJ n
  rw [hfun, digitPhaseProd_dft b hb] at hnz
  have hfac : ∀ j ∈ range L, Phi b ((if j ∈ J then (1 / 2 : ℝ) else 0) - (h : ℝ) / (b : ℝ) ^ (L - j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hnz
  set j0 := J.max' hne with hj0
  have hj0J : j0 ∈ J := Finset.max'_mem J hne
  have hj0L : j0 < L := mem_range.mp (hJ hj0J)
  have hgt : ∀ j, j0 < j → j ∉ J := fun j hj hjJ => by
    have := Finset.le_max' J j hjJ
    omega
  have key : ∀ m, m ≤ L - (j0 + 1) → b ^ m ∣ h := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hdm := ih (by omega)
      have hjL : L - (m + 1) < L := by omega
      have hf := hfac (L - (m + 1)) (mem_range.mpr hjL)
      have hjn : L - (m + 1) ∉ J := hgt _ (by omega)
      rw [if_neg hjn] at hf
      have hexp : L - (L - (m + 1)) = m + 1 := by omega
      rw [hexp] at hf
      exact dvd_step b m h (by omega) hdm hf
  obtain ⟨h', hh'⟩ := key (L - (j0 + 1)) le_rfl
  refine ⟨h', hh', ?_⟩
  have hf := hfac j0 (mem_range.mpr hj0L)
  rw [if_pos hj0J] at hf
  have hexp : L - j0 = (L - (j0 + 1)) + 1 := by omega
  rw [hexp, hh'] at hf
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have ht : (1 / 2 : ℝ) - ((b ^ (L - (j0 + 1)) * h' : ℕ) : ℝ) / (b : ℝ) ^ (L - (j0 + 1) + 1)
      = 1 / 2 - (h' : ℝ) / b := by
    push_cast; rw [pow_succ]; field_simp
  rw [ht] at hf
  exact top_digit b h' hbe hb hf


/-- `‖N/M‖ ≥ 1/M` when `M ∤ N` (`M > 0`). -/
lemma dnint_ge_of_not_dvd {N M : ℤ} (hM : 0 < M) (hdvd : ¬ M ∣ N) :
    1 / (M : ℝ) ≤ DigitSums.H1.Spec.dnint ((N : ℝ) / M) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  unfold DigitSums.H1.Spec.dnint
  set r := round ((N : ℝ) / M)
  have hne : N - r * M ≠ 0 := by
    intro h; apply hdvd; exact ⟨r, by linarith⟩
  have h1 : (1 : ℝ) ≤ |((N - r * M : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  have h2 : (N : ℝ) / M - r = ((N - r * M : ℤ) : ℝ) / M := by
    push_cast; field_simp
  rw [h2, abs_div, abs_of_pos hMR]
  exact div_le_div_of_nonneg_right h1 hMR.le

/-- If `b = 2c`, `h' ≡ c (mod b)`, `k ≥ 1` and `b^k ∣ j h'` then `2^k ∣ j`. -/
lemma two_pow_dvd (b h' j k : ℕ) (hbe : Even b) (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hh : (b : ℤ) ∣ (h' : ℤ) - ((b / 2 : ℕ) : ℤ))
    (hd : ((b : ℤ) ^ k) ∣ (j : ℤ) * h') : 2 ^ k ∣ j := by
  obtain ⟨c, hc⟩ := hbe
  have hc2 : b / 2 = c := by omega
  rw [hc2] at hh
  obtain ⟨s, hs⟩ := hh
  have hbz : (b : ℤ) = 2 * c := by rw [hc]; push_cast; ring
  have hh' : (h' : ℤ) = c * (1 + 2 * s) := by rw [hbz] at hs; linarith
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hcpos : (c : ℤ) ≠ 0 := by
    have : 0 < c := by omega
    exact_mod_cast this.ne'
  have h1 : (2 : ℤ) ^ (k' + 1) * (c : ℤ) ^ (k' + 1) ∣ (c : ℤ) * ((j : ℤ) * (1 + 2 * s)) := by
    rw [← mul_pow, ← hbz]
    have : (j : ℤ) * h' = (c : ℤ) * ((j : ℤ) * (1 + 2 * s)) := by rw [hh']; ring
    rw [← this]; exact hd
  have h2 : (2 : ℤ) ^ (k' + 1) * (c : ℤ) ^ k' ∣ (j : ℤ) * (1 + 2 * s) := by
    have : (c : ℤ) * ((2 : ℤ) ^ (k' + 1) * (c : ℤ) ^ k') ∣ (c : ℤ) * ((j : ℤ) * (1 + 2 * s)) := by
      have e1 : (c : ℤ) * ((2 : ℤ) ^ (k' + 1) * (c : ℤ) ^ k') = (2 : ℤ) ^ (k' + 1) * (c : ℤ) ^ (k' + 1) := by ring
      rw [e1]; exact h1
    exact (mul_dvd_mul_iff_left hcpos).mp this
  have h3 : (2 : ℤ) ^ (k' + 1) ∣ (j : ℤ) * (1 + 2 * s) := dvd_trans (dvd_mul_right _ _) h2
  have hcop : IsCoprime ((2 : ℤ) ^ (k' + 1)) (1 + 2 * s) := by
    apply IsCoprime.pow_left
    exact ⟨-s, 1, by ring⟩
  have h4 : (2 : ℤ) ^ (k' + 1) ∣ (j : ℤ) := hcop.dvd_of_dvd_mul_right h3
  exact_mod_cast h4

/-- **(A') Heights.**  A frequency `h'/b^k` with `h' ≡ b/2 (mod b)` (`b` even, `k ≥ 1`) has
`h_N ≥ min(2^k, N/b^k)`. -/
theorem height_of_support (b h' k : ℕ) (hbe : Even b) (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hh : (b : ℤ) ∣ (h' : ℤ) - ((b / 2 : ℕ) : ℤ)) (N : ℝ) (hN : 0 ≤ N) :
    DigitSums.H1.Spec.heightAtLeast N ((h' : ℝ) / (b : ℝ) ^ k) (min ((2 : ℝ) ^ k) (N / (b : ℝ) ^ k)) := by
  intro j hj
  have hbpos : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  have hd0 : 0 ≤ DigitSums.H1.Spec.dnint ((j : ℝ) * ((h' : ℝ) / (b : ℝ) ^ k)) := abs_nonneg _
  by_cases h2 : 2 ^ k ∣ j
  · have : 2 ^ k ≤ j := Nat.le_of_dvd (by omega) h2
    have h3 : ((2 : ℝ) ^ k) ≤ j := by exact_mod_cast this
    have := min_le_left ((2 : ℝ) ^ k) (N / (b : ℝ) ^ k)
    nlinarith [mul_nonneg hN hd0]
  · have hnd : ¬ (((b : ℤ) ^ k) ∣ (j : ℤ) * h') := fun hd => h2 (two_pow_dvd b h' j k hbe hb hk hh hd)
    have hM : (0 : ℤ) < (b : ℤ) ^ k := by positivity
    have key := dnint_ge_of_not_dvd hM hnd
    have e1 : (((j : ℤ) * h' : ℤ) : ℝ) / (((b : ℤ) ^ k : ℤ) : ℝ) = (j : ℝ) * ((h' : ℝ) / (b : ℝ) ^ k) := by
      push_cast; ring
    rw [e1] at key
    have key' : N / (b : ℝ) ^ k ≤ N * DigitSums.H1.Spec.dnint ((j : ℝ) * ((h' : ℝ) / (b : ℝ) ^ k)) := by
      have : (((b : ℤ) ^ k : ℤ) : ℝ) = (b : ℝ) ^ k := by push_cast; ring
      rw [this] at key
      calc N / (b : ℝ) ^ k = N * (1 / (b : ℝ) ^ k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left key hN
    have := min_le_right ((2 : ℝ) ^ k) (N / (b : ℝ) ^ k)
    have hj0 : (0 : ℝ) ≤ j := by positivity
    linarith


/-- **(A'') Very small heights are absent** (the alternative assertion of `thm:separated-blocks`):
for even `b`, `α = 1/2`, `J ⊆ [0,L)` nonempty with `k = 1 + max J`, every `h` with nonzero coefficient
`F̂(h)` on `ℤ/b^Lℤ` satisfies `h_N(h/b^L) ≥ min(2^k, N/b^k)`. -/
theorem blockPhase_height (b L : ℕ) (hb : 2 ≤ b) (hbe : Even b) (J : Finset ℕ)
    (hJ : J ⊆ range L) (hne : J.Nonempty) (h : ℕ)
    (hnz : dft (b ^ L) (DigitSums.H1.Q13119NS.Spec.blockPhase b (1 / 2) J) h ≠ 0) (N : ℝ) (hN : 0 ≤ N) :
    DigitSums.H1.Spec.heightAtLeast N ((h : ℝ) / (b : ℝ) ^ L)
      (min ((2 : ℝ) ^ (J.max' hne + 1)) (N / (b : ℝ) ^ (J.max' hne + 1))) := by
  obtain ⟨h', hh', hd⟩ := blockPhase_dft_support b L hb hbe J hJ hne h hnz
  have hjL : J.max' hne < L := mem_range.mp (hJ (Finset.max'_mem J hne))
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hfrac : (h : ℝ) / (b : ℝ) ^ L = (h' : ℝ) / (b : ℝ) ^ (J.max' hne + 1) := by
    have aux : ∀ m k : ℕ, ((b ^ m * h' : ℕ) : ℝ) / (b : ℝ) ^ (m + k) = (h' : ℝ) / (b : ℝ) ^ k := by
      intro m k
      push_cast
      rw [pow_add]
      field_simp
    have hk : L - (J.max' hne + 1) + (J.max' hne + 1) = L := Nat.sub_add_cancel (by omega)
    have := aux (L - (J.max' hne + 1)) (J.max' hne + 1)
    rw [hk] at this
    rw [hh']
    exact this
  rw [hfrac]
  exact height_of_support b h' _ hbe hb (by omega) hd N hN

end DigitSums.H1.Q13119NS.SepSupport
