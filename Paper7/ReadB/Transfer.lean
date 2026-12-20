/-
  ReadB/Transfer.lean — paper §2: the log-sum inequality (data processing for a two-cell
  partition) and lem:transfer, for laws on a finite set given as vectors of reals.
-/
import ReadB.Entropy

open Finset Real

namespace ReadB

variable {Ω : Type*}

/-- **Log-sum inequality.** `P(S) log(P(S)/Q(S)) ≤ ∑_{ω∈S} P ω log(P ω / Q ω)`. -/
theorem log_sum_le (s : Finset Ω) (P Q : Ω → ℝ) (hP : ∀ ω ∈ s, 0 ≤ P ω)
    (hQ : ∀ ω ∈ s, 0 ≤ Q ω) (hPQ : ∀ ω ∈ s, 0 < P ω → 0 < Q ω) :
    (∑ ω ∈ s, P ω) * Real.log ((∑ ω ∈ s, P ω) / ∑ ω ∈ s, Q ω)
      ≤ ∑ ω ∈ s, P ω * Real.log (P ω / Q ω) := by
  set a := ∑ ω ∈ s, P ω with ha
  set b := ∑ ω ∈ s, Q ω with hb
  have ha0 : 0 ≤ a := sum_nonneg hP
  rcases ha0.eq_or_lt with h0 | hapos
  · -- all P ω = 0
    have hall : ∀ ω ∈ s, P ω = 0 := (sum_eq_zero_iff_of_nonneg hP).1 h0.symm
    rw [← h0, zero_mul]
    rw [sum_eq_zero fun ω hω => by rw [hall ω hω, zero_mul]]
  obtain ⟨ω₀, hω₀, hPω₀⟩ : ∃ ω ∈ s, 0 < P ω := by
    by_contra hcon
    push Not at hcon
    have : a ≤ 0 := sum_nonpos fun ω hω => hcon ω hω
    linarith
  have hbpos : 0 < b :=
    lt_of_lt_of_le (hPQ ω₀ hω₀ hPω₀) (single_le_sum (fun ω hω => hQ ω hω) hω₀)
  have hg := gibbs s (fun ω => P ω / a) (fun ω => Q ω / b)
    (fun ω hω => div_nonneg (hP ω hω) ha0) (by rw [← sum_div, div_self hapos.ne'])
    (fun ω hω => div_nonneg (hQ ω hω) hbpos.le) (by rw [← sum_div, div_self hbpos.ne'])
    (fun ω hω h => div_pos (hPQ ω hω (by
      by_contra hc; push Not at hc
      have : P ω = 0 := le_antisymm hc (hP ω hω)
      rw [this, zero_div] at h; exact lt_irrefl _ h)) hbpos)
  have hterm : ∀ ω ∈ s, P ω / a * Real.log (P ω / a / (Q ω / b))
      = (P ω * Real.log (P ω / Q ω) - P ω * Real.log (a / b)) / a := by
    intro ω hω
    rcases (hP ω hω).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hq := hPQ ω hω hpos
      rw [show P ω / a / (Q ω / b) = (P ω / Q ω) / (a / b) by field_simp,
        Real.log_div (div_pos hpos hq).ne' (div_pos hapos hbpos).ne']
      field_simp
  rw [sum_congr rfl hterm, ← sum_div, sum_sub_distrib, ← sum_mul] at hg
  have := (div_nonneg_iff.1 hg)
  rcases this with ⟨h1, -⟩ | ⟨-, h2⟩
  · linarith
  · linarith

/-- **lem:transfer.** For laws `P, Q` on `s` (with `Q > 0` wherever `P > 0`) and an event `E`
with `Q(E) < 1`: `P(E) log(1/Q(E)) ≤ KL(P‖Q) + log 2`. -/
theorem transfer [DecidableEq Ω] (s E : Finset Ω) (hE : E ⊆ s) (P Q : Ω → ℝ)
    (hP : ∀ ω ∈ s, 0 ≤ P ω) (hP1 : ∑ ω ∈ s, P ω = 1)
    (hQ : ∀ ω ∈ s, 0 ≤ Q ω) (hQ1 : ∑ ω ∈ s, Q ω = 1)
    (hPQ : ∀ ω ∈ s, 0 < P ω → 0 < Q ω) (hq : ∑ ω ∈ E, Q ω < 1) :
    (∑ ω ∈ E, P ω) * Real.log (1 / ∑ ω ∈ E, Q ω)
      ≤ ∑ ω ∈ s, P ω * Real.log (P ω / Q ω) + Real.log 2 := by
  set p := ∑ ω ∈ E, P ω with hp
  set q := ∑ ω ∈ E, Q ω with hqdef
  have hKL0 := gibbs s P Q hP hP1 hQ hQ1.le hPQ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp0 : 0 ≤ p := sum_nonneg fun ω hω => hP ω (hE hω)
  have hq0 : 0 ≤ q := sum_nonneg fun ω hω => hQ ω (hE hω)
  rcases hp0.eq_or_lt with h0 | hppos
  · rw [← h0, zero_mul]; linarith
  -- p > 0 ⇒ q > 0
  have hqpos : 0 < q := by
    obtain ⟨ω₀, hω₀, hPω₀⟩ : ∃ ω ∈ E, 0 < P ω := by
      by_contra hcon; push Not at hcon
      have : p ≤ 0 := sum_nonpos fun ω hω => hcon ω hω
      linarith
    exact lt_of_lt_of_le (hPQ ω₀ (hE hω₀) hPω₀)
      (single_le_sum (fun ω hω => hQ ω (hE hω)) hω₀)
  -- complements
  have hpc : ∑ ω ∈ s \ E, P ω = 1 - p := by rw [← hP1, ← sum_sdiff hE]; ring
  have hqc : ∑ ω ∈ s \ E, Q ω = 1 - q := by rw [← hQ1, ← sum_sdiff hE]; ring
  have hsplit : ∑ ω ∈ s, P ω * Real.log (P ω / Q ω)
      = ∑ ω ∈ E, P ω * Real.log (P ω / Q ω) + ∑ ω ∈ s \ E, P ω * Real.log (P ω / Q ω) := by
    rw [add_comm, sum_sdiff hE]
  have hLE := log_sum_le E P Q (fun ω hω => hP ω (hE hω)) (fun ω hω => hQ ω (hE hω))
    (fun ω hω => hPQ ω (hE hω))
  have hLC := log_sum_le (s \ E) P Q (fun ω hω => hP ω (sdiff_subset hω))
    (fun ω hω => hQ ω (sdiff_subset hω)) (fun ω hω => hPQ ω (sdiff_subset hω))
  rw [← hp, ← hqdef] at hLE
  rw [hpc, hqc] at hLC
  -- p log(p/q) = p log p + p log(1/q)
  have h1 : p * Real.log (p / q) = p * Real.log p + p * Real.log (1 / q) := by
    rw [Real.log_div hppos.ne' hqpos.ne', one_div, Real.log_inv]; ring
  -- (1-p) log((1-p)/(1-q)) ≥ (1-p) log(1-p)
  have hp1 : p ≤ 1 := by
    have : ∑ ω ∈ s \ E, P ω ≥ 0 := sum_nonneg fun ω hω => hP ω (sdiff_subset hω)
    linarith
  have h2 : (1 - p) * Real.log (1 - p) ≤ (1 - p) * Real.log ((1 - p) / (1 - q)) := by
    rcases (show 0 ≤ 1 - p by linarith).eq_or_lt with h | h
    · rw [← h]; simp
    · apply mul_le_mul_of_nonneg_left _ h.le
      rw [Real.log_div h.ne' (by linarith)]
      have : Real.log (1 - q) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      linarith
  -- p log p + (1-p) log(1-p) = -h(p) ≥ -log 2
  have h3 : -Real.log 2 ≤ p * Real.log p + (1 - p) * Real.log (1 - p) := by
    have := binEntropy_le_log_two (p := p)
    rw [binEntropy, Real.log_inv, Real.log_inv] at this
    linarith
  linarith

end ReadB
