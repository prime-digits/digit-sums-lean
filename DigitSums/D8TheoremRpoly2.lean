import DigitSums.D8TheoremRpoly
import DigitSums.D8Analytic5

/-!
# D8 §4: Theorem R^poly, the large frequencies (work package D8-R2)

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`,
Section `sec:few`, Theorem `thm:wg14-poly`, Lemma `lem:wg14-W` and the paragraph "Large
frequencies, `‖2α‖ ≥ η`" of the proof.

* Part 1 (Lemma `lem:wg14-W`, in the form used): the carry chain weighted by `e(-α C)`,
  `PhiA α n k c M x = e(-α Σ_{1 ≤ m < M} c_{k+m}(x))`, has Wiener norm on `ℤ/2^L` at most
  `(L²)^{Tr+1}` (`W_PhiA_le`), by the run-by-run decomposition of `D8Analytic5` (written there for
  the sign `(-1)^…`, `α = 1/2`; the proofs are the same with `e(-α ·)`). This is the bound
  `(2(L+2)²)^r` of the paper up to the constant (`(L²)^r` instead), and without the factor
  `1[0 ≤ m < n]`, which is handled by summing `m` over the interval `[1, n-1]` in P1 instead.
* Part 2: `c_j(m) = 1[(m mod 2^j) > (n mod 2^j)]` is the borrow chain (`carry_eq_ind`), so
  `C(m) = Σ_{1 ≤ j < L} c_j(m)` is the exponent of `PhiA α n 0 0 L`.
* Part 3: `S(α) = e(-α s(n)) Σ_h Φ̂_α(h) Σ_{m ≤ n-1} Λ(m) e(2α s(m) + hm/2^L)` and P1
  (`norm_Sn_le`).
* Part 4: at `‖2α‖ ≥ 2η` (twice the paper's `η`): `|S(α)| ≤ K₁ 2^L L^{-A-1}` (`norm_Sn_large`)
  and `|M(α)| ≤ 2^L L^{-A-1} + 2` (`norm_Sodd_large`, through the existing carry-class bound
  `D5EveryGRH2.norm_Sodd_middle` in place of Lemma `lem:wg14-dec0`; it has exponent
  `⌊(L-1)/2⌋`, which is why the threshold is `2η`); `largeFreq_of_P1` (from P1 only).
* Part 5: `thmRpoly_of_published_small` — Theorem R^poly and `D8Coverage.ThmRpoly` from P1, P5,
  P6, FL, P7 and the one remaining named hypothesis `SmallFreqStep2` (the small frequencies
  `‖2α‖ < 2η`, not formalized).
-/

set_option autoImplicit false

namespace DigitSums.D8TheoremRpoly2

open Finset Real ArithmeticFunction DigitSums
open DigitSums.D8Analytic5 (W_nonneg W_congr W_sum W_add W_smul W_mul_le W_one Dj Fl W_Dj W_Fl
  cf_locked cf_active sum_cf_split Tr coef inversion)
open DigitSums.D8Coverage (InRange NonExc Ttot)

/-! ## Part 1: the weighted borrow chain and its Wiener norm -/

/-- `Φ_α(k, c, M)(x) = e(-α Σ_{1 ≤ m < M} c_{k+m})`, the borrow chain `D8Coverage.cf` started at
position `k` with borrow `c`. -/
noncomputable def PhiA (α : ℝ) (n k c M x : ℕ) : ℂ :=
  ee (-(α * ((∑ m ∈ Ico 1 M, D8Coverage.cf n x k c m : ℕ) : ℝ)))

theorem PhiA_split {α : ℝ} (n x k c ℓ M : ℕ) (hℓ : ℓ + 1 ≤ M) :
    PhiA α n k c M x = ee (-(α * ((∑ m ∈ Ico 1 (ℓ + 1), D8Coverage.cf n x k c m : ℕ) : ℝ))) *
      PhiA α n (k + ℓ) (D8Coverage.cf n x k c ℓ) (M - ℓ) x := by
  unfold PhiA; rw [sum_cf_split n x k c ℓ M hℓ, ← ee_add]; congr 1; push_cast; ring

theorem PhiA_le_one {α : ℝ} (n k c M x : ℕ) (hM : M ≤ 1) : PhiA α n k c M x = 1 := by
  unfold PhiA; rw [Ico_eq_empty_of_le hM]; simp

/-- The phase of the run factor when the first deviation is at `k + j`. -/
noncomputable def sigA (α : ℝ) (e ℓ j : ℕ) : ℂ :=
  ee (-(α * ((∑ m ∈ Ico 1 (ℓ + 1), if m ≤ j then e else 1 - e : ℕ) : ℝ)))

theorem norm_sigA (α : ℝ) (e ℓ j : ℕ) : ‖sigA α e ℓ j‖ = 1 := norm_ee _

/-- **Run decomposition.** On a run `[k, k+ℓ)` of `n` of digit `e`, entered with borrow `e`,
the chain splits by the position of the first digit of `x` that differs from `e`. -/
theorem run_decompA (α : ℝ) {n k e ℓ M : ℕ} (he : e ≤ 1) (h : ∀ i < ℓ, bit n (k + i) = e)
    (hℓ : ℓ + 1 ≤ M) (x : ℕ) :
    PhiA α n k e M x = ∑ j ∈ range ℓ, sigA α e ℓ j * (Dj k e j x * PhiA α n (k + ℓ) (1 - e) (M - ℓ) x) +
      sigA α e ℓ ℓ * (Fl k e ℓ x * PhiA α n (k + ℓ) e (M - ℓ) x) := by
  rw [PhiA_split n x k e ℓ M hℓ]
  have hcf := cf_active (x := x) he h
  by_cases hI : ∀ i < ℓ, bit x (k + i) = e
  · have hS : ∑ m ∈ Ico 1 (ℓ + 1), D8Coverage.cf n x k e m =
        ∑ m ∈ Ico 1 (ℓ + 1), if m ≤ ℓ then e else 1 - e := by
      refine sum_congr rfl (fun m hm => ?_)
      have hm' := mem_Ico.1 hm
      rw [hcf m (by omega), if_pos (fun i hi => hI i (by omega)), if_pos (by omega)]
    have hD : ∀ j ∈ range ℓ, Dj k e j x = 0 := by
      intro j hj; unfold Dj; rw [if_neg]; rintro ⟨_, h2⟩; exact h2 (hI j (mem_range.1 hj))
    have hz : ∑ j ∈ range ℓ, sigA α e ℓ j * (Dj k e j x * PhiA α n (k + ℓ) (1 - e) (M - ℓ) x) = 0 :=
      sum_eq_zero (fun j hj => by rw [hD j hj]; ring)
    rw [hS, hcf ℓ le_rfl, if_pos hI, hz]
    unfold Fl sigA; rw [if_pos hI]; ring
  · have hex : ∃ j, j < ℓ ∧ bit x (k + j) ≠ e := by
      by_contra hne; push Not at hne; exact hI hne
    classical
    have hK := Nat.find_spec hex
    have hKmin' : ∀ i < Nat.find hex, ¬ (i < ℓ ∧ bit x (k + i) ≠ e) :=
      fun i hi => Nat.find_min hex hi
    set K := Nat.find hex
    have hKmin : ∀ i < K, bit x (k + i) = e := fun i hi => by
      have := hKmin' i hi; push Not at this; exact this (by omega)
    have hIm : ∀ m ≤ ℓ, ((∀ i < m, bit x (k + i) = e) ↔ m ≤ K) := by
      intro m _; constructor
      · intro hall; by_contra hc; push Not at hc; exact hK.2 (hall K hc)
      · intro hmK i hi; exact hKmin i (by omega)
    have hS : ∑ m ∈ Ico 1 (ℓ + 1), D8Coverage.cf n x k e m =
        ∑ m ∈ Ico 1 (ℓ + 1), if m ≤ K then e else 1 - e := by
      refine sum_congr rfl (fun m hm => ?_)
      have hm' := mem_Ico.1 hm
      rw [hcf m (by omega)]
      by_cases hmK : m ≤ K
      · rw [if_pos ((hIm m (by omega)).2 hmK), if_pos hmK]
      · rw [if_neg (fun h' => hmK ((hIm m (by omega)).1 h')), if_neg hmK]
    have hD : ∀ j ∈ range ℓ, Dj k e j x = if j = K then 1 else 0 := by
      intro j _; unfold Dj
      by_cases hjK : j = K
      · subst hjK; rw [if_pos rfl, if_pos ⟨hKmin, hK.2⟩]
      · rw [if_neg hjK, if_neg]; rintro ⟨h1, h2⟩
        rcases lt_or_gt_of_ne hjK with hlt | hgt
        · exact h2 (hKmin j hlt)
        · exact hK.2 (h1 K hgt)
    have hsum : ∑ j ∈ range ℓ, sigA α e ℓ j * (Dj k e j x * PhiA α n (k + ℓ) (1 - e) (M - ℓ) x) =
        ∑ j ∈ range ℓ, sigA α e ℓ j * ((if j = K then 1 else 0) * PhiA α n (k + ℓ) (1 - e) (M - ℓ) x) :=
      sum_congr rfl (fun j hj => by rw [hD j hj])
    have hsing : ∑ j ∈ range ℓ, sigA α e ℓ j *
        ((if j = K then 1 else 0) * PhiA α n (k + ℓ) (1 - e) (M - ℓ) x) =
        sigA α e ℓ K * PhiA α n (k + ℓ) (1 - e) (M - ℓ) x := by
      rw [sum_eq_single K]
      · rw [if_pos rfl, one_mul]
      · intro j _ hjK; rw [if_neg hjK]; ring
      · intro hK'; exact absurd (mem_range.2 hK.1) hK'
    rw [hS, hcf ℓ le_rfl, if_neg hI, hsum, hsing]
    unfold Fl sigA; rw [if_neg hI]; ring



/-- A run entered with the borrow `e = n_k` (the "active" state): the run factor has Wiener
norm at most `(ℓ + 1) L ≤ L²`. -/
theorem W_run_activeA (α : ℝ) {n k e ℓ M L : ℕ} (he : e ≤ 1) (h : ∀ i < ℓ, bit n (k + i) = e)
    (hℓ : ℓ + 1 ≤ M) (hkM : k + M ≤ L) (B : ℝ)
    (hB0 : D8Analytic5.W (2 ^ L) (PhiA α n (k + ℓ) e (M - ℓ)) ≤ B)
    (hB1 : D8Analytic5.W (2 ^ L) (PhiA α n (k + ℓ) (1 - e) (M - ℓ)) ≤ B) :
    D8Analytic5.W (2 ^ L) (PhiA α n k e M) ≤ (L : ℝ) ^ 2 * B := by
  have hN : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hB : 0 ≤ B := (W_nonneg _ _).trans hB0
  have hfun : PhiA α n k e M = fun x =>
      ∑ j ∈ range ℓ, sigA α e ℓ j * (Dj k e j x * PhiA α n (k + ℓ) (1 - e) (M - ℓ) x) +
      sigA α e ℓ ℓ * (Fl k e ℓ x * PhiA α n (k + ℓ) e (M - ℓ) x) := funext (run_decompA α he h hℓ)
  rw [hfun]
  have hD : ∀ j ∈ range ℓ, D8Analytic5.W (2 ^ L)
      (fun x => sigA α e ℓ j * (Dj k e j x * PhiA α n (k + ℓ) (1 - e) (M - ℓ) x)) ≤ L * B := by
    intro j hj
    rw [W_smul, norm_sigA, one_mul]
    refine (W_mul_le _ hN _ _).trans ?_
    have := W_Dj (L := L) (k := k) (j := j) he (by have := mem_range.1 hj; omega)
    exact mul_le_mul this hB1 (W_nonneg _ _) (by positivity)
  have hF : D8Analytic5.W (2 ^ L) (fun x => sigA α e ℓ ℓ * (Fl k e ℓ x * PhiA α n (k + ℓ) e (M - ℓ) x)) ≤
      L * B := by
    rw [W_smul, norm_sigA, one_mul]
    refine (W_mul_le _ hN _ _).trans ?_
    exact mul_le_mul (W_Fl (L := L) he (by omega)) hB0 (W_nonneg _ _) (by positivity)
  have hl : ((ℓ : ℝ) + 1) ≤ L := by exact_mod_cast (by omega : ℓ + 1 ≤ L)
  have hsum := W_sum (range ℓ) (2 ^ L)
    (fun j x => sigA α e ℓ j * (Dj k e j x * PhiA α n (k + ℓ) (1 - e) (M - ℓ) x))
  calc D8Analytic5.W (2 ^ L) _ ≤ D8Analytic5.W (2 ^ L) (fun x => ∑ j ∈ range ℓ,
          sigA α e ℓ j * (Dj k e j x * PhiA α n (k + ℓ) (1 - e) (M - ℓ) x)) +
        D8Analytic5.W (2 ^ L) (fun x => sigA α e ℓ ℓ * (Fl k e ℓ x * PhiA α n (k + ℓ) e (M - ℓ) x)) :=
        W_add _ _ _
    _ ≤ ∑ j ∈ range ℓ, (L : ℝ) * B + L * B := add_le_add (hsum.trans (sum_le_sum hD)) hF
    _ = ((ℓ : ℝ) + 1) * (L * B) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ L * (L * B) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = (L : ℝ) ^ 2 * B := by ring

/-- A run entered with the borrow `c ≠ n_k` (the absorbing state): the borrow stays `c`. -/
theorem W_run_lockedA (α : ℝ) {n k c ℓ M L : ℕ} (h : ∀ i < ℓ, bit n (k + i) ≠ c) (hℓ : ℓ + 1 ≤ M) :
    D8Analytic5.W (2 ^ L) (PhiA α n k c M) = D8Analytic5.W (2 ^ L) (PhiA α n (k + ℓ) c (M - ℓ)) := by
  have hfun : PhiA α n k c M = fun x =>
      ee (-(α * ((∑ m ∈ Ico 1 (ℓ + 1), c : ℕ) : ℝ))) * PhiA α n (k + ℓ) c (M - ℓ) x := by
    funext x
    rw [PhiA_split n x k c ℓ M hℓ, cf_locked h ℓ le_rfl,
      sum_congr rfl (fun m hm => cf_locked (x := x) h m (by have := mem_Ico.1 hm; omega))]
  rw [hfun, W_smul, norm_ee, one_mul]


/-- **Wiener norm of the borrow chain.** For `1 ≤ L`, `c ≤ 1`, `k + M ≤ L`:
`‖Φ(k, c, M)‖_{A(ℤ/2^L)} ≤ (L²)^{T+1}`, `T` the number of transitions of `n` that `Φ` reads. -/
theorem W_PhiA_le (α : ℝ) (n L : ℕ) (hL : 1 ≤ L) : ∀ M k c, c ≤ 1 → k + M ≤ L →
    D8Analytic5.W (2 ^ L) (PhiA α n k c M) ≤ ((L : ℝ) ^ 2) ^ (Tr n k M + 1) := by
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro k c hc hkM
  by_cases hM : M ≤ 1
  · rw [W_congr _ (g := fun _ => 1) (fun x _ => PhiA_le_one n k c M x hM)]
    exact (W_one L).trans (one_le_pow₀ hL2)
  push Not at hM
  classical
  set e := bit n k with he_def
  have he : e ≤ 1 := bit_le_one n k
  have hex : ∃ ℓ, 1 ≤ ℓ ∧ (ℓ = M - 1 ∨ bit n (k + ℓ) ≠ e) := ⟨M - 1, by omega, Or.inl rfl⟩
  have hspec := Nat.find_spec hex
  have hmin : ∀ i < Nat.find hex, ¬ (1 ≤ i ∧ (i = M - 1 ∨ bit n (k + i) ≠ e)) :=
    fun i hi => Nat.find_min hex hi
  have hℓM : Nat.find hex ≤ M - 1 := Nat.find_min' hex ⟨by omega, Or.inl rfl⟩
  set ℓ := Nat.find hex
  have hrun : ∀ i < ℓ, bit n (k + i) = e := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; simp [he_def]
    · have := hmin i hi
      by_contra hne
      exact this ⟨hpos, Or.inr hne⟩
  have hℓ1 : ℓ + 1 ≤ M := by omega
  have hrest : ∀ c', c' ≤ 1 → D8Analytic5.W (2 ^ L) (PhiA α n (k + ℓ) c' (M - ℓ)) ≤
      if ℓ = M - 1 then 1 else ((L : ℝ) ^ 2) ^ (Tr n (k + ℓ) (M - ℓ) + 1) := by
    intro c' hc'
    split_ifs with hl
    · rw [W_congr _ (g := fun _ => 1) (fun x _ => PhiA_le_one n _ c' _ x (by omega))]
      exact W_one L
    · exact ih (M - ℓ) (by omega) (k + ℓ) c' hc' (by omega)
  have hBnn : 0 ≤ (if ℓ = M - 1 then (1 : ℝ) else ((L : ℝ) ^ 2) ^ (Tr n (k + ℓ) (M - ℓ) + 1)) := by
    split_ifs <;> positivity
  have hstep : D8Analytic5.W (2 ^ L) (PhiA α n k c M) ≤ (L : ℝ) ^ 2 *
      (if ℓ = M - 1 then 1 else ((L : ℝ) ^ 2) ^ (Tr n (k + ℓ) (M - ℓ) + 1)) := by
    by_cases hce : c = e
    · rw [hce]; exact W_run_activeA α he hrun hℓ1 hkM _ (hrest e he) (hrest (1 - e) (by omega))
    · rw [W_run_lockedA α (fun i hi => by rw [hrun i hi]; exact Ne.symm hce) hℓ1]
      exact (hrest c hc).trans (le_mul_of_one_le_left hBnn hL2)
  refine hstep.trans ?_
  split_ifs with hl
  · rw [mul_one]; exact le_self_pow₀ hL2 (by omega)
  · have hb : bit n (k + ℓ) ≠ e := by
      rcases hspec.2 with h' | h'
      · exact absurd h' hl
      · exact h'
    have h1 : bit n (k + ℓ - 1) = e := by
      have := hrun (ℓ - 1) (by omega); rwa [show k + (ℓ - 1) = k + ℓ - 1 by omega] at this
    have hT : Tr n (k + ℓ) (M - ℓ) + 1 ≤ Tr n k M := by
      unfold Tr
      have hsub : insert (k + ℓ - 1) ((Ico (k + ℓ) (k + ℓ + (M - ℓ) - 2)).filter
          (fun j => bit n j ≠ bit n (j + 1))) ⊆
          (Ico k (k + M - 2)).filter (fun j => bit n j ≠ bit n (j + 1)) := by
        intro j hj
        rw [mem_insert] at hj
        rcases hj with rfl | hj
        · rw [mem_filter, mem_Ico]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [show k + ℓ - 1 + 1 = k + ℓ by omega, h1]; exact Ne.symm hb
        · rw [mem_filter, mem_Ico] at hj ⊢; exact ⟨⟨by omega, by omega⟩, hj.2⟩
      have hnot : k + ℓ - 1 ∉ (Ico (k + ℓ) (k + ℓ + (M - ℓ) - 2)).filter
          (fun j => bit n j ≠ bit n (j + 1)) := by
        rw [mem_filter, mem_Ico]; omega
      have := card_le_card hsub
      rw [card_insert_of_notMem hnot] at this
      exact this
    rw [← pow_succ']
    exact pow_le_pow_right₀ hL2 (by omega)



/-! ## Part 2: the carries `c_j(m) = 1[(m mod 2^j) > (n mod 2^j)]` are the borrow chain -/

theorem carry_eq_ind (n x : ℕ) : ∀ j, carry n x j = if n % 2 ^ j < x % 2 ^ j then 1 else 0
  | 0 => by simp [Nat.mod_one]
  | j + 1 => by
    have ih := carry_eq_ind n x j
    have hn : n % 2 ^ (j + 1) = n % 2 ^ j + 2 ^ j * bit n j := by
      unfold bit; rw [pow_succ, Nat.mod_mul]
    have hx : x % 2 ^ (j + 1) = x % 2 ^ j + 2 ^ j * bit x j := by
      unfold bit; rw [pow_succ, Nat.mod_mul]
    have hbn := bit_le_one n j
    have hbx := bit_le_one x j
    have hn' : n % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
    have hx' : x % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by positivity)
    simp only [carry]
    rw [ih, hn, hx]
    generalize n % 2 ^ j = a at *
    generalize x % 2 ^ j = b at *
    generalize bit n j = bn at *
    generalize bit x j = bx at *
    generalize 2 ^ j = P at *
    interval_cases bn <;> interval_cases bx <;> split_ifs <;> omega

theorem cf_zero_eq (n x m : ℕ) :
    D8Coverage.cf n x 0 0 m = if n % 2 ^ m < x % 2 ^ m then 1 else 0 := by
  have := D8Coverage.carry_eq_cf (n := n) (x := x) (k := 0) (c₀ := 0) rfl m
  rw [zero_add] at this
  rw [← this, carry_eq_ind]

theorem carryC_eq (n L x : ℕ) :
    D8TheoremRpoly.carryC n L x = ∑ m ∈ Ico 1 L, D8Coverage.cf n x 0 0 m := by
  unfold D8TheoremRpoly.carryC
  rw [card_eq_sum_ones, sum_filter]
  exact sum_congr rfl (fun m _ => by rw [cf_zero_eq])

/-- `e(α D(m)) = e(-α s(n)) e(2α s(m)) Φ_α(m)` for `m ≤ n < 2^L` (from `eq:wg14-D`). -/
theorem ee_D_eq {n L m : ℕ} (hL : 1 ≤ L) (hn : n < 2 ^ L) (hm : m ≤ n) (α : ℝ) :
    ee (α * ((s m : ℝ) - s (n - m))) =
      ee (-(α * s n)) * (ee (2 * α * s m) * PhiA α n 0 0 L m) := by
  have h := D8TheoremRpoly.eqD hL hn hm
  have hR : ((s m : ℝ) - s (n - m)) = 2 * s m - s n - D8TheoremRpoly.carryC n L m := by
    exact_mod_cast h
  unfold PhiA
  rw [← carryC_eq, ← ee_add, ← ee_add, hR]
  congr 1; ring

/-! ## Part 3: the prime sum at a large frequency, from P1 -/

/-- **The transfer to P1** (proof of `thm:wg14-poly`, "Large frequencies": `S(α) =
e(-α s(n)) Σ_h Φ̂_α(h) Σ_m Λ(m) e(2α s(m) + hm/2^L)`, and P1 with `Lemma lem:wg14-W`):
`|S(α)| ≤ ‖Φ_α‖_A K₁ (log(n-1))^4 (n-1)^{1 - c₁ ‖2α‖²}`. -/
theorem norm_Sn_le {c₁ K₁ : ℝ} (hP1 : P1K c₁ K₁) {n L : ℕ} (hL : 1 ≤ L) (hn : n < 2 ^ L)
    (hn3 : 3 ≤ n) (α : ℝ) :
    ‖DigitSums.Sn n α‖ ≤ D8Analytic5.W (2 ^ L) (PhiA α n 0 0 L) *
      (K₁ * Real.log (n - 1 : ℕ) ^ 4 * ((n - 1 : ℕ) : ℝ) ^ (1 - c₁ * dnorm (2 * α) ^ 2)) := by
  have hN : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  set B := K₁ * Real.log (n - 1 : ℕ) ^ 4 * ((n - 1 : ℕ) : ℝ) ^ (1 - c₁ * dnorm (2 * α) ^ 2)
  set c := coef (2 ^ L) (PhiA α n 0 0 L)
  have hrange : range n = insert 0 (Icc 1 (n - 1)) := by
    ext u; simp only [mem_range, mem_insert, mem_Icc]; omega
  have h1 : DigitSums.Sn n α = ee (-(α * s n)) * ∑ h ∈ range (2 ^ L), c h *
      ∑ u ∈ Icc 1 (n - 1), (Λ u : ℂ) * ee (2 * α * s u + ((h : ℝ) / 2 ^ L) * u) := by
    unfold DigitSums.Sn
    rw [hrange, sum_insert (by simp), ArithmeticFunction.map_zero]
    push_cast
    rw [zero_mul, zero_add]
    have hu : ∀ u ∈ Icc 1 (n - 1), (Λ u : ℂ) * ee (α * ((s u : ℝ) - s (n - u))) =
        ee (-(α * s n)) * ∑ h ∈ range (2 ^ L), c h *
          ((Λ u : ℂ) * ee (2 * α * s u + ((h : ℝ) / 2 ^ L) * u)) := by
      intro u hu
      have hu' := mem_Icc.1 hu
      rw [ee_D_eq hL hn (by omega) α]
      have hinv := inversion (2 ^ L) hN (PhiA α n 0 0 L) u (by omega)
      rw [← hinv]
      simp only [mul_sum]
      refine sum_congr rfl (fun h _ => ?_)
      rw [ee_add]
      have : DigitSums.ClassicalIneq.eC ((h : ℝ) * u / ((2 ^ L : ℕ) : ℝ)) =
          ee ((h : ℝ) / 2 ^ L * u) := by
        unfold DigitSums.ClassicalIneq.eC ee; push_cast; ring_nf
      rw [this]; ring
    rw [sum_congr rfl hu, ← mul_sum, sum_comm]
    congr 1
    exact sum_congr rfl (fun h _ => by rw [mul_sum])
  rw [h1, norm_mul, norm_ee, one_mul]
  refine (norm_sum_le _ _).trans ?_
  unfold D8Analytic5.W
  rw [sum_mul]
  refine sum_le_sum (fun h _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have := hP1 (2 * α) ((h : ℝ) / 2 ^ L) (n - 1) (by omega)
  have e : ∀ u : ℕ, 2 * α * (s u : ℝ) = 2 * α * s u := fun u => rfl
  simpa only [B, mul_assoc] using this

/-! ## Part 4: the arithmetic of the large-frequency range -/

open DigitSums.D8TheoremRpoly (etaR)

theorem etaR_sq {c₁ A : ℝ} (hc₁ : 0 < c₁) (hA : 0 ≤ A) {L : ℕ} (hL : 1 ≤ L) (r : ℕ) :
    etaR c₁ A L r ^ 2 = (3 * r + A + 6) * Real.log L / (c₁ * L * Real.log 2) := by
  unfold etaR
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  rw [Real.sq_sqrt]
  apply div_nonneg
  · exact mul_nonneg (by positivity) (Real.log_nonneg hL')
  · exact mul_nonneg (mul_nonneg hc₁.le (by linarith)) (Real.log_nonneg (by norm_num))

/-- `η → 0`: for `r ≤ L^{1/4} + 1`, `η(L, r) ≤ ε` for large `L`. -/
theorem eta_small {c₁ A ε : ℝ} (hc₁ : 0 < c₁) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ r : ℕ, (r : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 4) + 1 → etaR c₁ A L r ≤ ε := by
  set X : ℝ := 4 * (A + 12) / (c₁ * Real.log 2 * ε ^ 2) with hX
  refine ⟨⌈X ^ 2⌉₊ + 1, fun L hL r hr => ?_⟩
  have hL1 : 1 ≤ L := by omega
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hLX : X ^ 2 ≤ L := by
    have := Nat.le_ceil (X ^ 2)
    have : ((⌈X ^ 2⌉₊ : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : ⌈X ^ 2⌉₊ ≤ L)
    linarith
  set q : ℝ := (L : ℝ) ^ ((1 : ℝ) / 4) with hq
  have hq1 : 1 ≤ q := Real.one_le_rpow hLr (by norm_num)
  have hq4 : q ^ 4 = L := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hlog : Real.log L ≤ 4 * q := by
    have := Real.log_le_rpow_div (x := (L : ℝ)) (by linarith) (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← hq] at this; linarith
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hLr
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnum : (3 * (r : ℝ) + A + 6) * Real.log L ≤ 4 * (A + 12) * q ^ 2 := by
    have h1 : 3 * (r : ℝ) + A + 6 ≤ (A + 12) * q := by nlinarith
    calc (3 * (r : ℝ) + A + 6) * Real.log L ≤ ((A + 12) * q) * (4 * q) :=
          mul_le_mul h1 hlog hlog0 (by positivity)
      _ = 4 * (A + 12) * q ^ 2 := by ring
  -- q² ≥ X
  have hq2X : X ≤ q ^ 2 := by
    have hX0 : 0 ≤ X := by rw [hX]; positivity
    have : X ^ 2 ≤ (q ^ 2) ^ 2 := by rw [← pow_mul, hq4]; exact hLX
    exact (pow_le_pow_iff_left₀ hX0 (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 this
  have hsq := etaR_sq hc₁ hA hL1 r
  have hη0 : 0 ≤ etaR c₁ A L r := Real.sqrt_nonneg _
  have key : etaR c₁ A L r ^ 2 ≤ ε ^ 2 := by
    rw [hsq, div_le_iff₀ (by positivity)]
    have hLq : (L : ℝ) = q ^ 2 * q ^ 2 := by rw [← hq4]; ring
    have hXq : 4 * (A + 12) ≤ c₁ * Real.log 2 * ε ^ 2 * q ^ 2 := by
      rw [hX, div_le_iff₀ (by positivity)] at hq2X; linarith
    calc (3 * (r : ℝ) + A + 6) * Real.log L ≤ 4 * (A + 12) * q ^ 2 := hnum
      _ ≤ (c₁ * Real.log 2 * ε ^ 2 * q ^ 2) * q ^ 2 :=
          mul_le_mul_of_nonneg_right hXq (by positivity)
      _ = ε ^ 2 * (c₁ * L * Real.log 2) := by rw [hLq]; ring
  nlinarith [sq_nonneg (etaR c₁ A L r - ε)]

theorem Tr_le_Ttot (n L : ℕ) : Tr n 0 L ≤ Ttot n L := by
  unfold Tr Ttot D8Coverage.Tj
  apply card_le_card
  intro j hj
  simp only [mem_filter, mem_Ico, mem_range] at hj ⊢
  refine ⟨by omega, by positivity, ?_, hj.2⟩
  have : j + 1 < L := by omega
  exact_mod_cast this

/-- **The prime sum at a large frequency** (proof of `thm:wg14-poly`, "Large frequencies"): for
`‖2α‖ ≥ 2η` (twice the paper's `η`), `|S(α)| ≤ K₁ 2^L L^{-A-1}`. -/
theorem norm_Sn_large {c₁ K₁ : ℝ} (hP1 : P1K c₁ K₁) (hc₁ : 0 < c₁) (hc₁1 : c₁ < 1)
    (hK₁ : 0 ≤ K₁) {A : ℝ} (hA : 1 ≤ A) {n L : ℕ} (hL4 : 4 ≤ L) (hn : InRange n L) (α : ℝ)
    (hη : 2 * etaR c₁ A L (Ttot n L + 1) ≤ dnorm (2 * α))
    (hηs : etaR c₁ A L (Ttot n L + 1) ≤ 1 / 16) :
    ‖DigitSums.Sn n α‖ ≤ K₁ * 2 ^ L * (L : ℝ) ^ (-A - 1) := by
  set T := Ttot n L
  set η := etaR c₁ A L (T + 1) with hηdef
  set d := dnorm (2 * α)
  have hL1 : 1 ≤ L := by omega
  have hLr : (4 : ℝ) ≤ L := by exact_mod_cast hL4
  have hLpos : (0 : ℝ) < L := by linarith
  have hη0 : 0 ≤ η := Real.sqrt_nonneg _
  -- the Wiener norm
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hW : D8Analytic5.W (2 ^ L) (PhiA α n 0 0 L) ≤ (L : ℝ) ^ (2 * (T + 1)) := by
    refine (W_PhiA_le α n L hL1 L 0 0 (by norm_num) (by omega)).trans ?_
    rw [pow_mul]
    exact pow_le_pow_right₀ hL2 (by have := Tr_le_Ttot n L; omega)
  -- `n ≥ 3`
  have hn8 : 8 ≤ n := by
    have : 2 ^ 3 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans (by simpa using this) hn.1
  have hS := norm_Sn_le hP1 hL1 hn.2 (by omega) α
  set x : ℝ := ((n - 1 : ℕ) : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by rw [hx]; exact_mod_cast (by omega : 1 ≤ n - 1)
  have hxL : x ≤ 2 ^ L := by
    rw [hx]; exact_mod_cast (by have := hn.2; omega : n - 1 ≤ 2 ^ L)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log x ≤ L := by
    have h1 : Real.log x ≤ Real.log ((2 : ℝ) ^ L) := Real.log_le_log (by linarith) hxL
    rw [Real.log_pow] at h1
    have : (L : ℝ) * Real.log 2 ≤ L * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) hLpos.le
    linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog4 : Real.log x ^ 4 ≤ (L : ℝ) ^ 4 := pow_le_pow_left₀ hlog0 hlog 4
  -- the exponent
  set b : ℝ := 1 - c₁ * (2 * η) ^ 2 with hb
  have hb0 : 0 ≤ b := by
    have : (2 * η) ^ 2 ≤ 1 / 64 := by nlinarith
    have : c₁ * (2 * η) ^ 2 ≤ 1 := by nlinarith
    linarith
  have hd : (2 * η) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by linarith) hη 2
  have hexp1 : x ^ (1 - c₁ * d ^ 2) ≤ x ^ b :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by nlinarith)
  have hexp2 : x ^ b ≤ ((2 : ℝ) ^ L) ^ b := Real.rpow_le_rpow (by linarith) hxL hb0
  have hsq := etaR_sq (A := A) hc₁ (by linarith) hL1 (T + 1)
  rw [← hηdef] at hsq
  set Y : ℝ := 4 * (3 * ((T + 1 : ℕ) : ℝ) + A + 6) with hY
  have hexp3 : ((2 : ℝ) ^ L) ^ b = 2 ^ L * (L : ℝ) ^ (-Y) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos hLpos, Real.log_pow]
    have hkey : (L : ℝ) * Real.log 2 * b = L * Real.log 2 + Real.log L * (-Y) := by
      have : c₁ * (2 * η) ^ 2 * (L * Real.log 2) = Y * Real.log L := by
        rw [show (2 * η) ^ 2 = 4 * η ^ 2 by ring, hsq, hY]
        field_simp
      rw [hb]; nlinarith [this]
    rw [hkey, Real.exp_add]
    congr 1
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  -- combine
  have hB : K₁ * Real.log x ^ 4 * x ^ (1 - c₁ * d ^ 2) ≤
      K₁ * (L : ℝ) ^ 4 * (2 ^ L * (L : ℝ) ^ (-Y)) := by
    have := hexp1.trans (hexp2.trans hexp3.le)
    have h0 : 0 ≤ x ^ (1 - c₁ * d ^ 2) := Real.rpow_nonneg (by linarith) _
    exact mul_le_mul (mul_le_mul_of_nonneg_left hlog4 hK₁) this h0 (by positivity)
  have hB0 : 0 ≤ K₁ * Real.log x ^ 4 * x ^ (1 - c₁ * d ^ 2) := by
    have h0 : 0 ≤ x ^ (1 - c₁ * d ^ 2) := Real.rpow_nonneg (by linarith) _
    positivity
  refine hS.trans ((mul_le_mul hW hB hB0 (by positivity)).trans ?_)
  -- exponents of `L`
  have hcomb : (L : ℝ) ^ (2 * (T + 1)) * (L : ℝ) ^ 4 * (L : ℝ) ^ (-Y) ≤ (L : ℝ) ^ (-A - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    rw [hY]; push_cast; nlinarith
  calc (L : ℝ) ^ (2 * (T + 1)) * (K₁ * (L : ℝ) ^ 4 * (2 ^ L * (L : ℝ) ^ (-Y)))
      = K₁ * 2 ^ L * ((L : ℝ) ^ (2 * (T + 1)) * (L : ℝ) ^ 4 * (L : ℝ) ^ (-Y)) := by ring
    _ ≤ K₁ * 2 ^ L * (L : ℝ) ^ (-A - 1) := mul_le_mul_of_nonneg_left hcomb (by positivity)

/-- `S_{n,odd}` has period `1` in `α`. -/
theorem Sodd_sub_int (n : ℕ) (α : ℝ) (k : ℤ) :
    D5EveryGRH.Sodd n (α - k) = D5EveryGRH.Sodd n α := by
  unfold D5EveryGRH.Sodd
  congr 1
  refine sum_congr rfl (fun u _ => ?_)
  have : (α - k) * ((s u : ℝ) - s (n - u)) =
      α * ((s u : ℝ) - s (n - u)) + (((-k * ((s u : ℤ) - s (n - u))) : ℤ) : ℝ) := by
    push_cast; ring
  rw [this, ee_add, (ee_eq_one_iff _).2 ⟨_, rfl⟩, mul_one]

/-- If `‖2α‖ ≥ 2η` then the representative `α' = α - round α ∈ [-1/2, 1/2]` has
`η ≤ |α'| ≤ 1/2 - η`. -/
theorem abs_rep_bounds {α η : ℝ} (h : 2 * η ≤ dnorm (2 * α)) :
    η ≤ |α - round α| ∧ |α - round α| ≤ 1 / 2 - η := by
  set a := α - round α with ha
  have ha2 : |a| ≤ 1 / 2 := abs_sub_round α
  have hd : dnorm (2 * a) = dnorm (2 * α) := by
    have : 2 * a = 2 * α - ((2 * round α : ℤ) : ℝ) := by rw [ha]; push_cast; ring
    rw [this]; unfold dnorm; rw [round_sub_intCast]; push_cast; ring_nf
  rw [← hd] at h
  have h0 := dnorm_le_int (2 * a) 0
  have h1 := dnorm_le_int (2 * a) 1
  have h2 := dnorm_le_int (2 * a) (-1)
  push_cast at h0 h1 h2
  constructor
  · rw [sub_zero, abs_mul, abs_two] at h0; linarith
  · rcases le_total 0 a with hpos | hneg
    · rw [abs_of_nonneg hpos]
      rw [abs_of_nonpos (by linarith [(abs_le.1 ha2).2])] at h1
      linarith
    · rw [abs_of_nonpos hneg]
      rw [abs_of_nonneg (by linarith [(abs_le.1 ha2).1])] at h2
      linarith

/-- **The odd model at a large frequency** (in place of Lemma `lem:wg14-dec0`, through the
carry-class bound `D5EveryGRH2.norm_Sodd_middle`, which needs no condition on the runs): for
`‖2α‖ ≥ 2η`, `|M(α)| ≤ 2^L L^{-A-1} + 2`. -/
theorem norm_Sodd_large {c₁ : ℝ} (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1) {A : ℝ} (hA : 1 ≤ A)
    {n L : ℕ} (hL4 : 4 ≤ L) (hn : InRange n L) (α : ℝ)
    (hη : 2 * etaR c₁ A L (Ttot n L + 1) ≤ dnorm (2 * α))
    (hηs : etaR c₁ A L (Ttot n L + 1) ≤ 1 / 16) :
    ‖D5EveryGRH.Sodd n α‖ ≤ 2 ^ L * (L : ℝ) ^ (-A - 1) + 2 := by
  set T := Ttot n L
  set η := etaR c₁ A L (T + 1) with hηdef
  have hL1 : 1 ≤ L := by omega
  have hLr : (4 : ℝ) ≤ L := by exact_mod_cast hL4
  have hLpos : (0 : ℝ) < L := by linarith
  have hη0 : 0 ≤ η := Real.sqrt_nonneg _
  have hsz := D8TheoremRpoly.size_eq_of_inRange hn hL1
  obtain ⟨hb1, hb2⟩ := abs_rep_bounds hη
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < π := Real.pi_pos
  have hM := D5EveryGRH2.norm_Sodd_middle (n := n) (by omega) hη0 (by nlinarith) hb1 hb2
  rw [Sodd_sub_int, hsz] at hM
  refine hM.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
  set x : ℝ := π ^ 2 * η ^ 2 / 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    have : η ^ 2 ≤ 1 / 256 := by nlinarith
    have : π ^ 2 ≤ 10 := by nlinarith
    rw [hx]; nlinarith
  set k := (L - 1) / 2
  have hk : (L : ℝ) / 4 ≤ k := by
    have : L ≤ 2 * k + 2 := by omega
    have : (L : ℝ) ≤ 2 * k + 2 := by exact_mod_cast this
    linarith
  have hpow : (1 - x) ^ k ≤ Real.exp (-(x * k)) := by
    calc (1 - x) ^ k ≤ Real.exp (-x) ^ k :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) k
      _ = Real.exp (-(x * k)) := by rw [← Real.exp_nat_mul]; ring_nf
  refine hpow.trans ?_
  rw [Real.rpow_def_of_pos hLpos]
  apply Real.exp_le_exp.2
  -- x k ≥ (A + 1) log L
  have hsq := etaR_sq (A := A) hc₁ (by linarith) hL1 (T + 1)
  rw [← hηdef] at hsq
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hT0 : (0 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  -- η² L c₁ log 2 = (3r + A + 6) log L
  have hηL : η ^ 2 * (c₁ * L * Real.log 2) = (3 * ((T + 1 : ℕ) : ℝ) + A + 6) * Real.log L := by
    rw [hsq]; field_simp
  have hpi2 : 9 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  -- x k ≥ π² η² L / 8
  have h1 : π ^ 2 * η ^ 2 * L / 8 ≤ x * k := by
    rw [hx]; nlinarith [mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ π ^ 2 * η ^ 2 / 2)]
  -- η² L ≥ (A + 1) log L (since c₁ ≤ 1, log 2 < 0.7, r ≥ 0)
  have h2 : (A + 1) * Real.log L ≤ η ^ 2 * L := by
    have hc : c₁ * Real.log 2 ≤ 0.7 := by
      have := mul_le_of_le_one_left hl2.le hc₁1
      linarith
    have e1 : η ^ 2 * (c₁ * L * Real.log 2) ≤ η ^ 2 * L * 0.7 := by
      have h0 : 0 ≤ η ^ 2 * L := by positivity
      have := mul_le_mul_of_nonneg_left hc h0
      calc η ^ 2 * (c₁ * L * Real.log 2) = η ^ 2 * L * (c₁ * Real.log 2) := by ring
        _ ≤ η ^ 2 * L * 0.7 := this
    have e2 : (A + 1) * Real.log L ≤ (3 * ((T + 1 : ℕ) : ℝ) + A + 6) * Real.log L :=
      mul_le_mul_of_nonneg_right (by linarith) hlogL
    have h0 : 0 ≤ η ^ 2 * L := by positivity
    linarith
  have h0 : 0 ≤ η ^ 2 * L := by positivity
  have h3 : η ^ 2 * L ≤ π ^ 2 * η ^ 2 * L / 8 := by
    have := mul_le_mul_of_nonneg_right hpi2 h0
    nlinarith
  nlinarith

/-- For fixed `A`, `2 ≤ 2^L L^{-A-1}` for large `L`. -/
theorem two_le_eventually (A : ℝ) (hA : 0 ≤ A) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, 2 ≤ (2 : ℝ) ^ L * (L : ℝ) ^ (-A - 1) := by
  set k : ℕ := ⌈A⌉₊ + 1
  have hk : A + 1 ≤ k := by
    have := Nat.le_ceil A; simp only [k]; push_cast; linarith
  have ev := (tendsto_order.1 (tendsto_pow_const_div_const_pow_of_one_lt k
    (by norm_num : (1 : ℝ) < 2))).2 (1 / 2) (by norm_num)
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨max L₀ 1, fun L hL => ?_⟩
  have h := hL₀ L (le_of_max_le_left hL)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (le_of_max_le_right hL)
  have hLpos : (0 : ℝ) < L := by linarith
  rw [div_lt_iff₀ (by positivity)] at h
  have hpow : (L : ℝ) ^ (A + 1) ≤ (L : ℝ) ^ k := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL1 hk
  have hpos : 0 < (L : ℝ) ^ (A + 1) := Real.rpow_pos_of_pos hLpos _
  rw [show -A - 1 = -(A + 1) by ring, Real.rpow_neg hLpos.le, ← div_eq_mul_inv,
    le_div_iff₀ hpos]
  linarith

/-- The large-frequency range with the threshold `‖2α‖ ≥ 2η` (twice the paper's `η`; the
factor `2` is needed because the odd model is bounded here through `norm_Sodd_middle`, whose
exponent is `⌊(L-1)/2⌋` with `(1 + |cos 2πα|)/2`, instead of Lemma `lem:wg14-dec0`). -/
def LargeFreqBound2 (κ c₁ C : ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → (Ttot n L : ℝ) ≤ (L : ℝ) ^ κ →
    ∀ α : ℝ, 2 * etaR c₁ A L (Ttot n L + 1) ≤ dnorm (2 * α) →
      ‖DigitSums.Sn n α - D5EveryGRH.Sodd n α‖ ≤ C * 2 ^ L * (L : ℝ) ^ (-A - 1)

/-- **The large frequencies of Theorem R^poly from P1** (D8 §4, proof of `thm:wg14-poly`,
paragraph "Large frequencies, `‖2α‖ ≥ η`", with `2η` in place of `η`): for every `κ ≤ 1/4`,
`|S(α) - M(α)| ≤ (K₁ + 6) 2^L L^{-A-1}`. Uses P1 only (no other input). -/
theorem largeFreq_of_P1 {c₁ K₁ : ℝ} (hP1 : P1K c₁ K₁) (hc₁ : 0 < c₁) (hc₁1 : c₁ < 1)
    (hK₁ : 1 ≤ K₁) {κ : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 4) : LargeFreqBound2 κ c₁ (K₁ + 6) := by
  intro A hA
  obtain ⟨L₁, hL₁⟩ := eta_small (A := A) hc₁ (by linarith) (by norm_num : (0 : ℝ) < 1 / 16)
  obtain ⟨L₂, hL₂⟩ := two_le_eventually A (by linarith)
  refine ⟨max (max L₁ L₂) 4, fun L hL n hn hT α hα => ?_⟩
  have hL1' : L₁ ≤ L := le_trans (le_max_left _ _) (le_of_max_le_left hL)
  have hL2' : L₂ ≤ L := le_trans (le_max_right _ _) (le_of_max_le_left hL)
  have hL4 : 4 ≤ L := le_of_max_le_right hL
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hr : ((Ttot n L + 1 : ℕ) : ℝ) ≤ (L : ℝ) ^ ((1 : ℝ) / 4) + 1 := by
    have := Real.rpow_le_rpow_of_exponent_le hLr hκ4
    push_cast; linarith
  have hηs := hL₁ L hL1' _ hr
  have hS := norm_Sn_large hP1 hc₁ hc₁1 (by linarith) hA hL4 hn α hα hηs
  have hO := norm_Sodd_large hc₁ hc₁1.le hA hL4 hn α hα hηs
  have h2 := hL₂ L hL2'
  have hpos : 0 ≤ (2 : ℝ) ^ L * (L : ℝ) ^ (-A - 1) := by positivity
  calc ‖DigitSums.Sn n α - D5EveryGRH.Sodd n α‖
      ≤ ‖DigitSums.Sn n α‖ + ‖D5EveryGRH.Sodd n α‖ := norm_sub_le _ _
    _ ≤ K₁ * 2 ^ L * (L : ℝ) ^ (-A - 1) + (2 ^ L * (L : ℝ) ^ (-A - 1) + 2) := add_le_add hS hO
    _ ≤ (K₁ + 6) * 2 ^ L * (L : ℝ) ^ (-A - 1) := by nlinarith

/-! ## Part 5: Theorem R^poly from P1, P5, P6, FL, P7 and the small frequencies -/

/-- The small-frequency range `‖2α‖ < 2η` (the complement of `LargeFreqBound2`). -/
def SmallFreqBound2 (κ c₁ C : ℝ) : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, InRange n L → (Ttot n L : ℝ) ≤ (L : ℝ) ^ κ →
    ∀ α : ℝ, dnorm (2 * α) < 2 * etaR c₁ A L (Ttot n L + 1) →
      ‖DigitSums.Sn n α - D5EveryGRH.Sodd n α‖ ≤ C * 2 ^ L * (L : ℝ) ^ (-A - 1)

/-- **The small-frequency step** of the proof of `thm:wg14-poly` (paragraphs "from `Λ` to `Λ̃_W`"
and "from `Λ̃_W` to `M`"), with the threshold `2η`, for the constants of P1, P6, FL, P7, with
`κ = min(c₂/20, 1/4)`. NOT formalized: the one remaining named hypothesis. -/
def SmallFreqStep2 : Prop :=
  ∀ c₁ K₁ c₂ C₆ C₇ : ℝ, 0 < c₁ → c₁ < 1 → 1 ≤ K₁ → P1K c₁ K₁ → 0 < c₂ → 1 ≤ C₆ →
    D8TheoremRpoly.P6K c₂ C₆ → 0 ≤ C₇ → D8TheoremRpoly.FLK C₇ → D8TheoremRpoly.P7 → D1Main.P5 →
    SmallFreqBound2 (min (c₂ / 20) (1 / 4)) c₁ (K₁ + 6)

theorem pointwise_of_bands2 {κ c₁ C : ℝ} (hC : 0 ≤ C) (hl : LargeFreqBound2 κ c₁ C)
    (hs : SmallFreqBound2 κ c₁ C) : D8TheoremRpoly.RpolyPointwise κ := by
  refine ⟨C, hC, fun A hA => ?_⟩
  obtain ⟨L₁, h1⟩ := hl A hA
  obtain ⟨L₂, h2⟩ := hs A hA
  refine ⟨max L₁ L₂, fun L hL n hn hT α => ?_⟩
  rcases le_or_gt (2 * etaR c₁ A L (Ttot n L + 1)) (dnorm (2 * α)) with h | h
  · exact h1 L (le_of_max_le_left hL) n hn hT α h
  · exact h2 L (le_of_max_le_right hL) n hn hT α h

/-- **Theorem R^poly** (D8 §4, `thm:wg14-poly`) from the published inputs P1, P5, P6, FL, P7 and
the small-frequency step: `κ = min(c₂/20, 1/4) > 0`, the theorem as printed (`TheoremRpoly κ`)
and the Row 1 input `D8Coverage.ThmRpoly κ`. The large frequencies are proved here from P1
(`largeFreq_of_P1`). -/
theorem thmRpoly_of_published_small (h1 : P1) (h5 : D1Main.P5) (h6 : D8TheoremRpoly.P6)
    (hFL : D8TheoremRpoly.FL) (h7 : D8TheoremRpoly.P7) (hS : SmallFreqStep2) :
    ∃ κ : ℝ, 0 < κ ∧ D8TheoremRpoly.TheoremRpoly κ ∧ D8Coverage.ThmRpoly κ := by
  obtain ⟨c₁, K₁, hc₁, hc₁1, hK₁, hP1⟩ := h1
  obtain ⟨c₂, C₆, hc₂, hC₆, hP6⟩ := h6
  obtain ⟨C₇, hC₇, hFLK⟩ := hFL
  have hκ : 0 < min (c₂ / 20) (1 / 4 : ℝ) := lt_min (by positivity) (by norm_num)
  refine ⟨min (c₂ / 20) (1 / 4), hκ, ?_⟩
  have hpw := pointwise_of_bands2 (by linarith)
    (largeFreq_of_P1 hP1 hc₁ hc₁1 hK₁ hκ (min_le_right _ _))
    (hS c₁ K₁ c₂ C₆ C₇ hc₁ hc₁1 hK₁ hP1 hc₂ hC₆ hP6 hC₇ hFLK h7 h5)
  have hA := D8TheoremRpoly.asymp_of_pointwise hpw
  have h2 := D8TheoremRpoly.second_of_asymp hA
  refine ⟨⟨hA, h2⟩, ?_⟩
  obtain ⟨L₀, hL₀⟩ := h2
  exact ⟨L₀, fun L hL n hn hne hT => (hL₀ L hL n hn hne hT).2.1⟩

end DigitSums.D8TheoremRpoly2

#print axioms DigitSums.D8TheoremRpoly2.W_PhiA_le
#print axioms DigitSums.D8TheoremRpoly2.carry_eq_ind
#print axioms DigitSums.D8TheoremRpoly2.norm_Sn_le
#print axioms DigitSums.D8TheoremRpoly2.norm_Sn_large
#print axioms DigitSums.D8TheoremRpoly2.norm_Sodd_large
#print axioms DigitSums.D8TheoremRpoly2.largeFreq_of_P1
#print axioms DigitSums.D8TheoremRpoly2.thmRpoly_of_published_small
