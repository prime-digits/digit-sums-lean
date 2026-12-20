import DigitSums.H1.D1220.B2IITermSplit

/-!
# D1220.B2 — `Node_IITermEndpoint` from `Node_IICellTriv`

Paper 1 v4.3 l.2037–2038: "its bad specializations and endpoint cells cost the same by
[Shiu1980]".  The non-interior cylinders of `T`, restricted to `[L,R)`, are bounded cellwise at
depth `l = collar` by `μ_z = Σ_{f on z} |c_f| ≤ j^{c_T}`, and only the (at most two) top cells
`⌊L/b^{j-l}⌋`, `⌊(R-1)/b^{j-l}⌋` carry them.  So `Σ_z μ_z M_z ≤ 2 b^l j^{c_T} b^{j-2l}
≤ 2 j^{c_T} N b^{-κ n/2}`, and `Node_IICellTriv` gives `≪ N n^{-A}`.  (For `j ≤ l`, i.e. `n = 1`,
every cylinder meeting `[L,R)` is interior.)
-/

namespace D1220.B2

open SpecB1B5 Finset
open scoped BigOperators Classical
open D1220.B3 (TwCyl termEval TermWF collar)

theorem interior_of_not_straddle {B L R m : ℕ} (hB : 0 < B) (hLm : L ≤ m) (hmR : m < R)
    (h1 : m / B ≠ L / B) (h2 : m / B ≠ (R - 1) / B) :
    L ≤ m / B * B ∧ (m / B + 1) * B ≤ R := by
  have a1 : L / B ≤ m / B := Nat.div_le_div_right hLm
  have a2 : m / B ≤ (R - 1) / B := Nat.div_le_div_right (by omega)
  have a3 : L / B + 1 ≤ m / B := by omega
  have a4 : m / B + 1 ≤ (R - 1) / B := by omega
  constructor
  · have := Nat.lt_div_mul_add (a := L) hB
    have := Nat.mul_le_mul_right B a3
    rw [add_mul, one_mul] at this
    omega
  · have := Nat.mul_le_mul_right B a4
    have := Nat.div_mul_le_self (R - 1) B
    omega

theorem list_filter_filter_sum_le {β : Type*} (T : List β) (g : β → ℝ) (hg : ∀ p, 0 ≤ g p)
    (P Q : β → Bool) : (((T.filter P).filter Q).map g).sum ≤ ((T.filter Q).map g).sum := by
  induction T with
  | nil => simp
  | cons a T ih =>
    by_cases hP : P a <;> by_cases hQ : Q a <;>
      simp only [List.filter_cons, hP, hQ, List.map_cons, List.sum_cons,
        Bool.false_eq_true, ↓reduceIte, ite_true, ite_false] <;> linarith [hg a]

/-- The coefficient mass of `T` on the cell `(τ, ρ)`. -/
noncomputable def cellSum (T : List (ℂ × TwCyl)) (τ ρ : ℕ) : ℝ :=
  ((T.filter (fun p => decide (p.2.top = τ ∧ p.2.rz = ρ))).map (fun p => ‖p.1‖)).sum

theorem cellSum_nonneg (T : List (ℂ × TwCyl)) (τ ρ : ℕ) : 0 ≤ cellSum T τ ρ :=
  List.sum_nonneg fun x hx => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx; exact norm_nonneg _

/-- On a cell all of whose cylinders are excluded by `P`, `termEval` of the `P`-part vanishes. -/
theorem norm_termEval_filter_le (b j l : ℕ) (T : List (ℂ × TwCyl)) (P : TwCyl → Prop)
    [DecidablePred P] (m : ℕ) :
    ‖termEval b j l (T.filter (fun p => decide (P p.2))) m‖ ≤
      if (∃ p ∈ T, P p.2 ∧ p.2.top = m / b ^ (j - l) ∧ p.2.rz = m % b ^ l) then
        cellSum T (m / b ^ (j - l)) (m % b ^ l) else 0 := by
  refine (D1220.B3.norm_termEval_le_cell b j l _ m).trans ?_
  split_ifs with h
  · exact list_filter_filter_sum_le T _ (fun p => norm_nonneg _) _ _
  · have : ((T.filter (fun p => decide (P p.2))).filter
        (fun p => decide (p.2.top = m / b ^ (j - l) ∧ p.2.rz = m % b ^ l))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp hq
      rw [List.mem_filter] at hp
      exact h ⟨p, hp.1, by simpa using hp.2, by simpa using hq⟩
    rw [this]; simp

/-- **`Node_IITermEndpoint` from `Node_IICellTriv`.** -/
theorem node_IITermEndpoint_of_cell (s : SW) (hC : Node_IICellTriv s) : Node_IITermEndpoint s := by
  intro b r C0 ε A Kc cT hb hr hC0 hε hε1 hA
  obtain ⟨C5, BC, hBC⟩ := hC b r C0 ε hb hr hC0 hε hε1
  have hκ := D1220.B3.kappaQ1_pos hb hε
  set κ := D1220.B3.kappaQ1 b ε with hκdef
  obtain ⟨K', hK', hKb⟩ := D1220.B3.poly_mul_bpow_le' b hb (|C5| + |cT|) (κ / 2) A (by linarith)
  refine ⟨BC, fun B hB => ?_⟩
  obtain ⟨CC, hCC, hCb⟩ := hBC B hB
  refine ⟨2 * CC * K' + 1, by positivity, ?_⟩
  intro n j hn L R hsh T hT
  have ⟨hj1, hjn, hjε, hLj, hLR, hRj⟩ := hsh
  set l := collar b ε j with hl
  set Bc := b ^ (j - l) with hBc
  have hBc0 : 0 < Bc := pow_pos (by omega) _
  set I := Ico L R with hI
  set Tend := T.filter (fun p => decide (¬ p.2.Interior b j l L R)) with hTend
  set N : ℝ := ((b ^ n : ℕ) : ℝ) with hN
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hNA : 0 ≤ N * (n : ℝ) ^ (-A) := by positivity
  -- the restriction to `[L,R)`
  set Eb : ℕ → ℂ := fun m => if m ∈ I then termEval b j l Tend m else 0 with hEb
  have hcong : ∀ Φ ∈ Fam s b r B C0 ε n, Φ (termEval b j l Tend) I = Φ Eb I := fun Φ hΦ =>
    (fam_good hΦ).congr _ _ _ fun m hm => by simp [hEb, hm]
  -- pointwise: only straddling cells
  have hpt : ∀ m ∈ I, ‖termEval b j l Tend m‖ ≤
      if (m / Bc = L / Bc ∨ m / Bc = (R - 1) / Bc) then cellSum T (m / Bc) (m % b ^ l) else 0 := by
    intro m hm
    rw [hI, Finset.mem_Ico] at hm
    refine (norm_termEval_filter_le b j l T (fun f => ¬ f.Interior b j l L R) m).trans ?_
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso
      obtain ⟨p, -, hp, htop, -⟩ := h1
      push Not at h2
      apply hp
      have := interior_of_not_straddle hBc0 hm.1 hm.2 h2.1 h2.2
      unfold TwCyl.Interior
      rw [htop]; exact this
    · exact cellSum_nonneg _ _ _
    · exact le_rfl
  by_cases hjl : j ≤ l
  · -- every cylinder meeting `[L,R)` is interior
    have hB1 : Bc = 1 := by rw [hBc, Nat.sub_eq_zero_of_le hjl, pow_zero]
    have hz : ∀ m ∈ I, termEval b j l Tend m = 0 := by
      intro m hm
      rw [hI, Finset.mem_Ico] at hm
      have h := norm_termEval_filter_le b j l T (fun f => ¬ f.Interior b j l L R) m
      rw [if_neg] at h
      · exact norm_le_zero_iff.1 h
      · rintro ⟨p, -, hp, htop, -⟩
        apply hp
        unfold TwCyl.Interior
        rw [htop, ← hBc, hB1, Nat.div_one, mul_one, mul_one]
        exact ⟨hm.1, hm.2⟩
    rw [bothLE_iff]
    intro Φ hΦ
    rw [(fam_good hΦ).congr _ (fun _ => 0) _ hz, (fam_good hΦ).zero]
    positivity
  push Not at hjl
  -- `2 l ≤ j`
  have hcl := D1220.B3.collar_le hb hε j
  have h2l : 2 * l ≤ j := by
    by_contra hc
    push Not at hc
    have h1 : (2 * l : ℝ) ≥ j + 1 := by exact_mod_cast hc
    have h3 : (l : ℝ) + 1 ≤ j := by exact_mod_cast hjl
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have : ε * j ≤ j / 100 := by nlinarith
    linarith
  -- the cell bound
  set μz : ℕ → ℕ → ℝ := fun τ ρ =>
    if (τ = L / Bc ∨ τ = (R - 1) / Bc) then cellSum T τ ρ else 0 with hμz
  have hμ0 : ∀ τ ρ, 0 ≤ μz τ ρ := fun τ ρ => by
    simp only [hμz]; split_ifs
    · exact cellSum_nonneg _ _ _
    · exact le_rfl
  have hbad : D1220.B3.CellBad b j l μz Eb := by
    refine ⟨hμ0, fun m _ _ => ?_⟩
    simp only [hEb]
    split_ifs with hm
    · exact hpt m hm
    · rw [norm_zero]; exact hμ0 _ _
  have hcollar : l ≤ collar b ε j := le_rfl
  have hmain := hCb n j hn l h2l hcollar μz Eb hbad L R hsh
  -- the mass
  have hcell : ∀ τ ρ, cellSum T τ ρ ≤ (j : ℝ) ^ cT := fun τ ρ => hT.2 τ ρ
  have hsumρ : ∀ τ, ∑ ρ ∈ range (b ^ l), cellSum T τ ρ ≤ ((b ^ l : ℕ) : ℝ) * (j : ℝ) ^ cT := by
    intro τ
    refine (Finset.sum_le_sum fun ρ _ => hcell τ ρ).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  set Mz : ℝ := ((b ^ (j - 2 * l) : ℕ) : ℝ) with hMz
  have hMz0 : 0 ≤ Mz := by positivity
  have hmass : D1220.B3.cellMass b j l μz ≤ 2 * (((b ^ l : ℕ) : ℝ) * (j : ℝ) ^ cT) * Mz := by
    unfold D1220.B3.cellMass
    have hle : ∀ τ ∈ range (b ^ l), ∑ ρ ∈ range (b ^ l), μz τ ρ * Mz ≤
        ((if τ = L / Bc then (((b ^ l : ℕ) : ℝ) * (j : ℝ) ^ cT) else 0) +
          (if τ = (R - 1) / Bc then (((b ^ l : ℕ) : ℝ) * (j : ℝ) ^ cT) else 0)) * Mz := by
      intro τ _
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ hMz0
      simp only [hμz]
      have hp : 0 ≤ ((b ^ l : ℕ) : ℝ) * (j : ℝ) ^ cT := by positivity
      by_cases h1 : τ = L / Bc
      · simp only [h1, true_or, if_true]
        have := hsumρ (L / Bc)
        split_ifs <;> linarith
      · by_cases h2 : τ = (R - 1) / Bc
        · simp only [h2, or_true, if_true]
          have := hsumρ ((R - 1) / Bc)
          split_ifs <;> linarith
        · simp [h1, h2]
    refine (Finset.sum_le_sum hle).trans ?_
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    have hp : 0 ≤ ((b ^ l : ℕ) : ℝ) * (j : ℝ) ^ cT := by positivity
    apply mul_le_mul_of_nonneg_right _ hMz0
    split_ifs <;> linarith
  -- arithmetic
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  have hjhalf : (n : ℝ) / 2 ≤ j := by nlinarith
  have hlκ : κ * j ≤ l := Nat.le_ceil _
  have hbl : ((b ^ l : ℕ) : ℝ) * Mz ≤ N * (b : ℝ) ^ (-(κ / 2 * n)) := by
    have e1 : ((b ^ l : ℕ) : ℝ) * Mz = (b : ℝ) ^ (((j - l : ℕ) : ℕ) : ℝ) := by
      rw [hMz, ← Nat.cast_mul, ← pow_add, Real.rpow_natCast, Nat.cast_pow]
      congr 1; omega
    have e2 : N * (b : ℝ) ^ (-(κ / 2 * n)) = (b : ℝ) ^ ((n : ℝ) + -(κ / 2 * n)) := by
      rw [Real.rpow_add hb0, hN, Nat.cast_pow, Real.rpow_natCast]
    rw [e1, e2]
    apply Real.rpow_le_rpow_of_exponent_le hb1.le
    rw [Nat.cast_sub hjl.le]
    have : (j : ℝ) ≤ n := by exact_mod_cast hjn
    nlinarith
  have hjc : (j : ℝ) ^ cT ≤ (n : ℝ) ^ |cT| := rpow_le_abs hj1 hjn cT
  have hnC : (n : ℝ) ^ C5 ≤ (n : ℝ) ^ |C5| := rpow_le_abs' hn C5
  have hpoly : (n : ℝ) ^ (|C5| + |cT|) * (b : ℝ) ^ (-(κ / 2 * n)) ≤ K' * (n : ℝ) ^ (-A) :=
    hKb n hn
  have hsplitpow : (n : ℝ) ^ (|C5| + |cT|) = (n : ℝ) ^ |C5| * (n : ℝ) ^ |cT| :=
    Real.rpow_add hn0 _ _
  have hfinal : CC * (n : ℝ) ^ C5 * D1220.B3.cellMass b j l μz ≤
      (2 * CC * K' + 1) * N * (n : ℝ) ^ (-A) := by
    have hE0 : 0 ≤ (b : ℝ) ^ (-(κ / 2 * n)) := by positivity
    calc CC * (n : ℝ) ^ C5 * D1220.B3.cellMass b j l μz
        ≤ CC * (n : ℝ) ^ |C5| * (2 * (((b ^ l : ℕ) : ℝ) * (j : ℝ) ^ cT) * Mz) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hnC hCC.le) hmass
            (by unfold D1220.B3.cellMass; exact Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => mul_nonneg (hμ0 _ _) hMz0) (by positivity)
      _ = 2 * CC * ((n : ℝ) ^ |C5| * (j : ℝ) ^ cT) * (((b ^ l : ℕ) : ℝ) * Mz) := by ring
      _ ≤ 2 * CC * ((n : ℝ) ^ |C5| * (n : ℝ) ^ |cT|) * (N * (b : ℝ) ^ (-(κ / 2 * n))) := by
          apply mul_le_mul _ hbl (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hjc (by positivity))
            (by positivity)
      _ = 2 * CC * N * ((n : ℝ) ^ (|C5| + |cT|) * (b : ℝ) ^ (-(κ / 2 * n))) := by
          rw [hsplitpow]; ring
      _ ≤ 2 * CC * N * (K' * (n : ℝ) ^ (-A)) :=
          mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ ≤ (2 * CC * K' + 1) * N * (n : ℝ) ^ (-A) := by nlinarith
  rw [bothLE_iff]
  intro Φ hΦ
  rw [hcong Φ hΦ]
  exact ((bothLE_iff s b r B C0 ε n Eb I _).1 hmain Φ hΦ).trans hfinal

end D1220.B2
