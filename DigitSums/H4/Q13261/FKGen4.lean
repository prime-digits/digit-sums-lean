import Mathlib
import DigitSums.H4.Q13261.FKFinal
import DigitSums.H4.Q13261.FKGen1
import DigitSums.H4.Q13261.FKGen2

namespace Q13313

open MeasureTheory Finset

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

lemma gx_nonneg_lt (N : ℕ) [NeZero N] (j : Fin N) : 0 ≤ gx N j ∧ gx N j < 1 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  unfold gx
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hN]; exact_mod_cast j.2

lemma psi_val (N : ℕ) [NeZero N] (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ((psi N x : Fin N) : ℕ) = ⌊(N : ℝ) * x⌋₊ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h0 : 0 ≤ (N : ℝ) * x := by have := hx.1; positivity
  have h1 : (N : ℝ) * x < N := by nlinarith [hx.2]
  have hf : ⌊(N : ℝ) * x⌋₊ < N := (Nat.floor_lt h0).mpr h1
  simp only [psi, clip]; omega

lemma floor_regrid (H K N : ℕ) [NeZero N] (hN : N = H * (K + 1)) (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ⌊(H : ℝ) * gx N (psi N x)⌋₊ = ⌊(H : ℝ) * x⌋₊ := by
  have hH : (H : ℝ) ≠ 0 := by
    rintro h0
    have : H = 0 := by exact_mod_cast h0
    have := NeZero.pos N; subst hN; simp_all
  have hK : ((K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hNc : (N : ℝ) = H * ((K + 1 : ℕ) : ℝ) := by rw [hN]; push_cast; ring
  have hxn : (0 : ℝ) ≤ (N : ℝ) * x := by have := hx.1; positivity
  unfold gx
  rw [psi_val N x hx]
  have e1 : (H : ℝ) * ((⌊(N : ℝ) * x⌋₊ : ℝ) / N) = (⌊(N : ℝ) * x⌋₊ : ℝ) / ((K + 1 : ℕ) : ℝ) := by
    rw [hNc]; field_simp
  have e2 : (H : ℝ) * x = ((N : ℝ) * x) / ((K + 1 : ℕ) : ℝ) := by
    rw [hNc]; field_simp
  rw [e1, e2, Nat.floor_div_natCast, Nat.floor_div_natCast, Nat.floor_natCast]

lemma arcMass_gen (hs : μ (Set.Ico (0 : ℝ) 1)ᶜ = 0) (H K N : ℕ) [NeZero H] [NeZero N]
    (hN : N = H * (K + 1)) (k : Fin H) :
    arcMass (arcIdx H (gx N) (gx_nonneg_lt N)) (gm μ N) k =
      μ.real (Set.Ico ((k : ℝ) / H) (((k : ℝ) + 1) / H)) := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast NeZero.pos H
  set S : Finset (Fin N) := univ.filter (fun i => arcIdx H (gx N) (gx_nonneg_lt N) i = k) with hS
  have h1 : arcMass (arcIdx H (gx N) (gx_nonneg_lt N)) (gm μ N) k = ∑ i ∈ S, (μ.map (psi N)).real {i} := by
    unfold arcMass
    refine sum_congr rfl fun i _ => ?_
    simp only [gm, Measure.real, Measure.map_apply (measurable_psi N) (measurableSet_singleton i)]
  rw [h1, sum_measureReal_singleton]
  simp only [Measure.real, Measure.map_apply (measurable_psi N) S.measurableSet]
  congr 1
  rw [← measure_inter_conull hs]
  congr 1
  have hKH : ∀ x : ℝ, x ∈ Set.Ico (0 : ℝ) 1 → (psi N x ∈ S ↔ ⌊(H : ℝ) * x⌋₊ = k) := by
    intro x hx
    rw [hS, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rw [← floor_regrid H K N hN x hx]
    constructor
    · intro h; have := congrArg Fin.val h; simpa [arcIdx] using this
    · intro h; apply Fin.ext; simpa [arcIdx] using h
  have hk : (k : ℕ) < H := k.2
  have hkr : ((k : ℕ) : ℝ) + 1 ≤ H := by exact_mod_cast hk
  ext x
  rw [Set.mem_inter_iff, Set.mem_preimage, Finset.mem_coe]
  constructor
  · rintro ⟨h, hx⟩
    have h2 := (hKH x hx).mp h
    have := (Nat.floor_eq_iff (by have := hx.1; positivity)).mp h2
    rw [Set.mem_Ico, div_le_iff₀ hHpos, lt_div_iff₀ hHpos]
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · intro hx
    rw [Set.mem_Ico, div_le_iff₀ hHpos, lt_div_iff₀ hHpos] at hx
    have hx0 : 0 ≤ x := by
      have : (0 : ℝ) ≤ (k : ℝ) / H := by positivity
      have := (div_le_iff₀ hHpos).mpr hx.1
      linarith [(div_nonneg (Nat.cast_nonneg (k : ℕ)) hHpos.le : (0 : ℝ) ≤ (k : ℝ) / H)]
    have hx1 : x < 1 := by nlinarith
    have hxm : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx0, hx1⟩
    refine ⟨(hKH x hxm).mpr ?_, hxm⟩
    rw [Nat.floor_eq_iff (by positivity)]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

end Q13313
