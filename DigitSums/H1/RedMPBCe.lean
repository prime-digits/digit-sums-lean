import Mathlib
import DigitSums.H1.RedMPBCd

/-!
# `prop:both`, B-17: the chain of the bounds for one `g`

`chain`: `main_split` with the weight `w (C/s)` and the five square sums bounded through the B-6
transfer by `c · B_•`.
-/

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

namespace DigitSums.H1.RedM

namespace B17C

open B17 B16

lemma gcd_val_intCast (q : ℕ) [NeZero q] (x : ℤ) :
    Nat.gcd ((x : ZMod q).val) q = Int.gcd x q := by
  have h1 : (((x : ZMod q).val : ℕ) : ℤ) = x % q := ZMod.val_intCast x
  rw [← Int.gcd_natCast_natCast, h1]
  exact Int.gcd_emod x q

/-- **The chain.** -/
theorem chain (Ω : Finset ShiftIdx) (w : ShiftIdx → ℝ) (hw : ∀ ω ∈ Ω, 0 ≤ w ω)
    (s : ShiftIdx → ℝ) (L C : ℝ) (hL : 0 < L) (hC : 0 ≤ C) (hs : ∀ ω ∈ Ω, L ≤ s ω)
    (Mw : ℝ) (hMw : ∑ ω ∈ Ω, w ω ≤ Mw)
    (W0 J0 : ℕ) (FX FY : ShiftIdx → ℤ × ℤ × ℤ → ℝ) (BX BY : ℝ) (hBX0 : 0 ≤ BX) (hBY0 : 0 ≤ BY)
    (hBX : ∀ ω ∈ Ω, ∀ n : ℤ, |FX ω (0, n, 0)| ≤ BX)
    (hBY : ∀ ω ∈ Ω, ∀ z : ℤ, |FY ω (z, 0, 0)| ≤ BY)
    (c BJX BJY BZX BZY BBX BBY : ℝ)
    (hJX : ∑ i ∈ Ω.sigma (fun _ => Icc (-(W0 : ℤ)) W0 ×ˢ Icc (-(W0 : ℤ)) W0 ×ˢ nz J0),
      w i.1 * (C / s i.1) * FX i.1 i.2 ^ 2 ≤ c * BJX)
    (hJY : ∑ i ∈ Ω.sigma (fun _ => Icc (-(W0 : ℤ)) W0 ×ˢ Icc (-(W0 : ℤ)) W0 ×ˢ nz J0),
      w i.1 * (C / s i.1) * FY i.1 i.2 ^ 2 ≤ c * BJY)
    (hZY : ∑ i ∈ Ω.sigma (fun _ => ({0} : Finset ℤ) ×ˢ nz W0 ×ˢ ({0} : Finset ℤ)),
      w i.1 * (C / s i.1) * FY i.1 i.2 ^ 2 ≤ c * BZY)
    (hZX : ∑ i ∈ Ω.sigma (fun _ => nz W0 ×ˢ ({0} : Finset ℤ) ×ˢ ({0} : Finset ℤ)),
      w i.1 * (C / s i.1) * FX i.1 i.2 ^ 2 ≤ c * BZX)
    (hBBX : ∑ i ∈ Ω.sigma (fun _ => nz W0 ×ˢ nz W0 ×ˢ ({0} : Finset ℤ)),
      w i.1 * (C / s i.1) * FX i.1 i.2 ^ 2 ≤ c * BBX)
    (hBBY : ∑ i ∈ Ω.sigma (fun _ => nz W0 ×ˢ nz W0 ×ˢ ({0} : Finset ℤ)),
      w i.1 * (C / s i.1) * FY i.1 i.2 ^ 2 ≤ c * BBY) :
    ∑ i ∈ Ω.sigma (fun _ => T0 W0 J0), w i.1 * (C / s i.1) * |FX i.1 i.2| * |FY i.1 i.2|
      ≤ Real.sqrt (c * BJX) * Real.sqrt (c * BJY) + BX * BY * (C / L * Mw)
        + BX * Real.sqrt (2 * W0 * (C / L * Mw)) * Real.sqrt (c * BZY)
        + BY * Real.sqrt (2 * W0 * (C / L * Mw)) * Real.sqrt (c * BZX)
        + Real.sqrt (c * BBX) * Real.sqrt (c * BBY) := by
  have hw' : ∀ ω ∈ Ω, 0 ≤ w ω * (C / s ω) := fun ω hω =>
    mul_nonneg (hw ω hω) (div_nonneg hC (hL.le.trans (hs ω hω)))
  have h := main_split Ω (fun ω => w ω * (C / s ω)) hw' W0 J0 FX FY BX BY hBX0 hBY0 hBX hBY
  have hM : ∑ ω ∈ Ω, w ω * (C / s ω) ≤ C / L * Mw := by
    calc ∑ ω ∈ Ω, w ω * (C / s ω) ≤ ∑ ω ∈ Ω, w ω * (C / L) := by
          refine sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left ?_ (hw ω hω)
          exact div_le_div_of_nonneg_left hC hL (hs ω hω)
      _ = C / L * ∑ ω ∈ Ω, w ω := by rw [← sum_mul]; ring
      _ ≤ C / L * Mw := mul_le_mul_of_nonneg_left hMw (div_nonneg hC hL.le)
  refine h.trans ?_
  have s1 := Real.sqrt_le_sqrt (h := hJX)
  have s2 := Real.sqrt_le_sqrt (h := hJY)
  have s3 := Real.sqrt_le_sqrt (h := hZY)
  have s4 := Real.sqrt_le_sqrt (h := hZX)
  have s5 := Real.sqrt_le_sqrt (h := hBBX)
  have s6 := Real.sqrt_le_sqrt (h := hBBY)
  have hW2 : 0 ≤ 2 * (W0 : ℝ) := by positivity
  have s7 := Real.sqrt_le_sqrt (h := mul_le_mul_of_nonneg_left hM hW2)
  have hsum0 : 0 ≤ ∑ ω ∈ Ω, w ω * (C / s ω) := sum_nonneg hw'
  gcongr

lemma sample_mem {g : ℕ} (hg : 0 < g) {S : Finset ℕ} {ω : ShiftIdx}
    (hω : ω ∈ shiftSamples g (pvSet g S) bezU bezW) :
    ω.1.1 ∈ psSet g S ∧ ω.1.2 ∈ psSet g S ∧ Nat.Coprime ω.1.1 ω.1.2 ∧
      ω.2 ∈ retainedSet g ω.1.1 ω.1.2 (bezU ω.1.1 ω.1.2) (bezW ω.1.1 ω.1.2) := by
  unfold shiftSamples at hω
  obtain ⟨h1, h2⟩ := mem_sigma.1 hω
  obtain ⟨a1, a2, a3⟩ := (mem_pvSet hg).1 h1
  exact ⟨(mem_psSet hg).2 a1, (mem_psSet hg).2 a2, a3, h2⟩

lemma pos_of_one_le_mul {g k : ℕ} (h : 1 ≤ g * k) : 0 < k := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0; simp at h
  · exact h0

lemma int_gcd_mul_coprime (x y : ℤ) (m : ℕ) (hy : Int.gcd y m = 1) :
    Int.gcd (x * y) m = Int.gcd x m := by
  have hc : Nat.Coprime y.natAbs m := by
    have := hy; unfold Int.gcd at this; simpa using this
  unfold Int.gcd
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.Coprime.gcd_mul_right_cancel _ hc

lemma gcd_b_one (b : ℕ → ℕ) (hb : ∀ q, Nat.Coprime (b q) q) (m : ℕ) :
    Int.gcd ((b m : ℕ) : ℤ) m = 1 := by
  rw [Int.gcd_natCast_natCast]; exact hb m

lemma sW_ge {g : ℕ} (hg : 0 < g) {D Q B : ℝ} (hQ : 0 ≤ Q) (hB : 0 < B) {ω : ShiftIdx}
    (hω : ω ∈ shiftSamples g (pvSet g (goodQ D Q)) bezU bezW) :
    g * (Q / g) ^ 2 / B ≤ sW g B ω := by
  obtain ⟨h1, h2, -, -⟩ := sample_mem hg hω
  have w1 := pv_window hg hQ h1
  have w2 := pv_window hg hQ h2
  unfold sW
  have hg' : (0 : ℝ) ≤ g := by positivity
  have hP : 0 ≤ Q / g := by positivity
  rw [div_le_div_iff_of_pos_right hB]
  push_cast
  rw [sq, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left w1.1.le hg') w2.1.le hP (by positivity)

lemma sW_le {g : ℕ} (hg : 0 < g) {D Q B : ℝ} (hQ : 0 ≤ Q) (hB : 0 < B) {ω : ShiftIdx}
    (hω : ω ∈ shiftSamples g (pvSet g (goodQ D Q)) bezU bezW) :
    sW g B ω ≤ 4 * (g * (Q / g) ^ 2 / B) := by
  obtain ⟨h1, h2, -, -⟩ := sample_mem hg hω
  have w1 := pv_window hg hQ h1
  have w2 := pv_window hg hQ h2
  unfold sW
  have hg' : (0 : ℝ) ≤ g := by positivity
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hB]
  push_cast
  calc (g : ℝ) * ω.1.1 * ω.1.2 ≤ g * (2 * (Q / g)) * (2 * (Q / g)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left w1.2 hg') w2.2 (by positivity) (by positivity)
    _ = 4 * (g * (Q / g) ^ 2) := by ring

/-- **The `X` side of the transfer.** -/
theorem sideX {g : ℕ} (hg : 0 < g) (D Q : ℝ) (hQ : 0 < Q) (b : ℕ → ℕ)
    (hb : ∀ q, Nat.Coprime (b q) q) (C B : ℝ) (hC : 0 ≤ C) (hB : 0 < B) (Xn : Finset ℕ) (α : ℝ)
    (T : Finset (ℤ × ℤ × ℤ)) (Btot : ℝ)
    (hBt : ∑ k ∈ psSet g (goodQ D Q),
        ∑ r ∈ univ.filter (fun r : ZMod (qk1 g k) => Nat.gcd r.val (qk1 g k) ∈ ({1} : Finset ℕ)),
          ∑ t ∈ T, ‖SXg (qk1 g k) (unitsZ Xn (g * k))
            (b11cX (fun _ => (1 : ℝ)) α (k : ℤ) t.2.1) r t.1 t.2.2‖ ^ 2 ≤ Btot) :
    ∑ i ∈ (shiftSamples g (pvSet g (goodQ D Q)) bezU bezW).sigma (fun _ => T),
        shiftWeight g (Q / g) bezU bezW i.1 * (C / sW g B i.1) * FXf g Xn α b bezU i.1 i.2 ^ 2
      ≤ C / (g * (Q / g) ^ 2 / B) * (2 * 3 ^ g.primeFactors.card * (1 / (Q / g)) / Q) * Btot := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hP : 0 < Q / g := div_pos hQ hg'
  set Ω := shiftSamples g (pvSet g (goodQ D Q)) bezU bezW with hΩ
  refine side_generic Ω (shiftWeight g (Q / g) bezU bezW) ?_ (fun ω => ω.1.1)
    (psSet g (goodQ D Q)) (fun ω hω => (sample_mem hg hω).1) (qk1 g)
    (fun ω => shiftU bezU ω * (b (g * ω.1.1) : ℤ)) (sW g B) (g * (Q / g) ^ 2 / B) C
    (2 * 3 ^ g.primeFactors.card * (1 / (Q / g))) Q (by positivity) hC
    (fun ω hω => sW_ge hg hQ.le hB hω) hQ ?_ (by positivity) ?_ (fun _ => {1}) ?_ T
    (fun k r t => ‖SXg (qk1 g k) (unitsZ Xn (g * k))
            (b11cX (fun _ => (1 : ℝ)) α (k : ℤ) t.2.1) r t.1 t.2.2‖) Btot hBt
  · intro ω _; unfold shiftWeight; positivity
  · intro k hk
    have := gp_facts hg hQ.le hk
    rw [qk1_eq g k hg (pos_of_one_le_mul this.1)]
    exact this.2.2.le
  · intro k hk F hF
    have hk0 : 0 < k := pos_of_one_le_mul (gp_facts hg hQ.le hk).1
    have w := pv_window hg hQ.le hk
    refine b6_hmd_u g hg (Q / g) hP (pvSet g (goodQ D Q)) ?_ bezU bezW ?_ b k w.1 w.2
      (hb _) (qk1 g k) (qk1_eq g k hg hk0) F hF
    · intro pv hpv
      obtain ⟨-, a2, -⟩ := (mem_pvSet hg).1 hpv
      exact pv_window hg hQ.le ((mem_psSet hg).2 a2)
    · intro pv hpv
      exact bez_eq _ _ ((mem_pvSet hg).1 hpv).2.2
  · intro ω hω
    obtain ⟨h1, -, -, h4⟩ := sample_mem hg hω
    have hk0 : 0 < ω.1.1 := pos_of_one_le_mul (gp_facts hg hQ.le h1).1
    have hv0 : 0 < ω.1.2 := pos_of_one_le_mul (gp_facts hg hQ.le (sample_mem hg hω).2.1).1
    have r := (retained_props g ω.1.1 ω.1.2 hg hv0 _ _ ω.2 h4).2.2.1
    simp only [mem_singleton]
    rw [gcd_val_intCast, qk1_eq g _ hg hk0]
    rw [int_gcd_mul_coprime _ _ _ (gcd_b_one b hb (g * ω.1.1))]
    unfold shiftU
    push_cast
    exact r

/-- **The `Y` side of the transfer.** -/
theorem sideY {g : ℕ} (hg : 0 < g) (D Q : ℝ) (hQ : 0 < Q) (b : ℕ → ℕ)
    (hb : ∀ q, Nat.Coprime (b q) q) (C B : ℝ) (hC : 0 ≤ C) (hB : 0 < B) (Xn : Finset ℕ) (α : ℝ)
    (T : Finset (ℤ × ℤ × ℤ)) (Btot : ℝ)
    (hBt : ∑ k ∈ psSet g (goodQ D Q),
        ∑ r ∈ univ.filter (fun r : ZMod (qk1 g k) => Nat.gcd r.val (qk1 g k) ∈ twoG (qk1 g k)),
          ∑ t ∈ T, ‖SXg (qk1 g k) (unitsZ Xn (g * k))
            (b11cY (fun _ => (1 : ℝ)) α (k : ℤ) t.1) r t.2.1 t.2.2‖ ^ 2 ≤ Btot) :
    ∑ i ∈ (shiftSamples g (pvSet g (goodQ D Q)) bezU bezW).sigma (fun _ => T),
        shiftWeight g (Q / g) bezU bezW i.1 * (C / sW g B i.1) * FYf g Xn α b bezW i.1 i.2 ^ 2
      ≤ C / (g * (Q / g) ^ 2 / B) * (2 * 3 ^ g.primeFactors.card * (1 / (Q / g)) / Q) * Btot := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hP : 0 < Q / g := div_pos hQ hg'
  set Ω := shiftSamples g (pvSet g (goodQ D Q)) bezU bezW with hΩ
  refine side_generic Ω (shiftWeight g (Q / g) bezU bezW) ?_ (fun ω => ω.1.2)
    (psSet g (goodQ D Q)) (fun ω hω => (sample_mem hg hω).2.1) (qk1 g)
    (fun ω => shiftW bezW ω * (b (g * ω.1.2) : ℤ)) (sW g B) (g * (Q / g) ^ 2 / B) C
    (2 * 3 ^ g.primeFactors.card * (1 / (Q / g))) Q (by positivity) hC
    (fun ω hω => sW_ge hg hQ.le hB hω) hQ ?_ (by positivity) ?_ (fun k => twoG (qk1 g k)) ?_ T
    (fun k r t => ‖SXg (qk1 g k) (unitsZ Xn (g * k))
            (b11cY (fun _ => (1 : ℝ)) α (k : ℤ) t.1) r t.2.1 t.2.2‖) Btot hBt
  · intro ω _; unfold shiftWeight; positivity
  · intro k hk
    have := gp_facts hg hQ.le hk
    rw [qk1_eq g k hg (pos_of_one_le_mul this.1)]
    exact this.2.2.le
  · intro k hk F hF
    have hk0 : 0 < k := pos_of_one_le_mul (gp_facts hg hQ.le hk).1
    have w := pv_window hg hQ.le hk
    refine b6_hmd_w g hg (Q / g) hP (pvSet g (goodQ D Q)) ?_ bezU bezW ?_ b k w.1 w.2
      (hb _) (qk1 g k) (qk1_eq g k hg hk0) F hF
    · intro pv hpv
      obtain ⟨a1, -, -⟩ := (mem_pvSet hg).1 hpv
      exact pv_window hg hQ.le ((mem_psSet hg).2 a1)
    · intro pv hpv
      exact bez_eq _ _ ((mem_pvSet hg).1 hpv).2.2
  · intro ω hω
    obtain ⟨h1, h2, -, h4⟩ := sample_mem hg hω
    have hv0 : 0 < ω.1.2 := pos_of_one_le_mul (gp_facts hg hQ.le h2).1
    obtain ⟨e, he⟩ := (retained_props g ω.1.1 ω.1.2 hg hv0 _ _ ω.2 h4).2.2.2.1
    show Nat.gcd _ _ ∈ twoG (qk1 g ω.1.2)
    rw [gcd_val_intCast, qk1_eq g _ hg hv0]
    rw [int_gcd_mul_coprime _ _ _ (gcd_b_one b hb (g * ω.1.2))]
    have e2 : Int.gcd (shiftW bezW ω) ((g * ω.1.2 : ℕ) : ℤ) = 2 ^ e := by
      unfold shiftW; push_cast; exact he
    rw [e2]
    refine mem_twoG _ _ (by positivity) ?_
    rw [← e2]
    exact Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right _ _)

/-! ### The class sums, per `k` -/

lemma H_le (A : ℝ) (hA : 0 ≤ A) : ((⌊2 * A⌋₊ - (⌊A⌋₊ + 1) : ℕ) : ℝ) ≤ A := by
  rcases le_total (⌊A⌋₊ + 1) ⌊2 * A⌋₊ with h | h
  · rw [Nat.cast_sub h]; push_cast
    have h1 := Nat.floor_le (by linarith : 0 ≤ 2 * A)
    have h2 := Nat.lt_floor_add_one A
    linarith
  · rw [Nat.sub_eq_zero_of_le h]; simpa using hA

lemma len_le (A : ℝ) (hA : 0 ≤ A) : ((⌊2 * A⌋₊ + 1 - (⌊A⌋₊ + 1) : ℕ) : ℝ) ≤ A + 1 := by
  have e : ⌊2 * A⌋₊ + 1 - (⌊A⌋₊ + 1) = (⌊2 * A⌋₊ - (⌊A⌋₊ + 1)) + 1 ∨
      ⌊2 * A⌋₊ + 1 - (⌊A⌋₊ + 1) = 0 := by omega
  rcases e with e | e
  · rw [e]; push_cast; linarith [H_le A hA]
  · rw [e]; simp; linarith

lemma q_div_ge {D Q : ℝ} (hQ : 0 ≤ Q) {q e q' : ℕ} (hq : q ∈ goodQ D Q) (j : ℕ) (he : e = 2 ^ j)
    (hqe : q = e * q') : Q / (2 * D ^ 2) ≤ q' := by
  have hgood := (mem_filter.1 hq).2
  have hd := dyadic_bounds hQ (goodQ_sub D Q hq)
  have h2 := two_pow_le_of_not_sqBad D q j hgood (by rw [← he, hqe]; exact Dvd.intro q' rfl)
  rw [← he] at h2
  have he0 : (0 : ℝ) < e := by rw [he]; positivity
  have hqr : (q : ℝ) = e * q' := by rw [hqe]; push_cast; ring
  have hD : 0 < 2 * D ^ 2 := lt_of_lt_of_le he0 (by exact_mod_cast h2)
  rw [div_le_iff₀ hD]
  calc Q ≤ q := hd.1.le
    _ = e * q' := hqr
    _ ≤ 2 * D ^ 2 * q' := mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (Nat.cast_nonneg _)
    _ = q' * (2 * D ^ 2) := by ring

/-- The class multiplicity `μ`. -/
def muA (A D Q : ℝ) : ℕ := ⌊2 * A / (Q / (2 * D ^ 2))⌋₊ + 1

lemma mu_bound {A D Q : ℝ} (hA : 0 ≤ A) (hQ : 0 < Q) {q e q' : ℕ} (hq : q ∈ goodQ D Q)
    (j : ℕ) (he : e = 2 ^ j) (hqe : q = e * q') (r : ZMod q') :
    ((unitsZ (Spec.dy A) q).filter (fun y : ℤ => ((y : ZMod q'))⁻¹ = r)).card ≤ muA A D Q := by
  have hq0 : q ≠ 0 := by
    have := (dyadic_bounds hQ.le (goodQ_sub D Q hq)).1
    intro h; rw [h] at this; push_cast at this; linarith
  have hq'0 : q' ≠ 0 := by rintro rfl; rw [mul_zero] at hqe; exact hq0 hqe
  haveI : NeZero q' := ⟨hq'0⟩
  haveI : NeZero q := ⟨hq0⟩
  have hU := units_of_dvd q e q' hqe _ (unitsZ_unit (Spec.dy A) q)
  have h := class_mult q' (unitsZ (Spec.dy A) q) _ _ (unitsZ_interval A hA q) hU r
  unfold muA
  refine h.trans (Nat.add_le_add_right ?_ 1)
  apply Nat.le_floor
  have hq'r : Q / (2 * D ^ 2) ≤ q' := q_div_ge hQ.le hq j he hqe
  have hlo : 0 < Q / (2 * D ^ 2) := by
    have : (0 : ℝ) < 2 * D ^ 2 := by
      have h2 := two_pow_le_of_not_sqBad D q j (mem_filter.1 hq).2
        (by rw [← he, hqe]; exact Dvd.intro q' rfl)
      exact lt_of_lt_of_le (by positivity) h2
    positivity
  calc (((2 * (⌊2 * A⌋₊ - (⌊A⌋₊ + 1)) / q' : ℕ)) : ℝ)
      ≤ ((2 * (⌊2 * A⌋₊ - (⌊A⌋₊ + 1)) : ℕ) : ℝ) / q' := Nat.cast_div_le
    _ ≤ 2 * A / (Q / (2 * D ^ 2)) := by
        push_cast
        exact div_le_div₀ (by positivity) (by linarith [H_le A hA]) hlo hq'r

lemma nat_div_term (T J0 W0 q : ℕ) (Q : ℝ) (hQ : 0 < Q) (hq : Q ≤ q) :
    ((T * (2 * (J0 * W0) / q + 1) : ℕ) : ℝ) ≤ T * (2 * (J0 * W0) / Q + 1) := by
  push_cast
  have h1 : (((2 * (J0 * W0) / q : ℕ)) : ℝ) ≤ ((2 * (J0 * W0) : ℕ) : ℝ) / q := Nat.cast_div_le
  have h2 : ((2 * (J0 * W0) : ℕ) : ℝ) / q ≤ ((2 * (J0 * W0) : ℕ) : ℝ) / Q :=
    div_le_div_of_nonneg_left (by positivity) hQ hq
  push_cast at h1 h2
  gcongr
  linarith

/-- The per-`k` bound of the `j ≠ 0` class sums. -/
def RJk (A Q τ0 : ℝ) (μ W0 J0 T : ℕ) : ℝ :=
  (2 * W0 + 1) * ((μ : ℝ) ^ 2 * (A + 1) *
    (4 * Q * (T * (2 * (J0 * W0) / Q + 1)) * A * τ0 + 2 * A * J0 * τ0 + 8 * Q * J0))

lemma tau_of {τ0 Nτ : ℝ} (hτ : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ Nτ → (n.divisors.card : ℝ) ≤ τ0)
    (n : ℕ) (hn : 1 ≤ n) (hnN : (n : ℝ) ≤ Nτ) : 2 * n.divisors.card ≤ ⌊2 * τ0⌋₊ := by
  apply Nat.le_floor; push_cast; linarith [hτ n hn hnN]

/-- **`j ≠ 0`, `X` side, summed over `k`.** -/
theorem sumJ_X {g : ℕ} (hg : 0 < g) {D Q : ℝ} (hQ : 0 < Q) {A : ℝ} (hA : 0 ≤ A) (α : ℝ)
    (W0 J0 : ℕ) (hWQ : (W0 : ℝ) < Q) (τ0 Nτ : ℝ) (h1τ : 1 ≤ τ0)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ Nτ → (n.divisors.card : ℝ) ≤ τ0)
    (hNτQ : 2 * Q ≤ Nτ) (hNτJ : ((J0 * W0 : ℕ) : ℝ) ≤ Nτ) :
    ∑ k ∈ psSet g (goodQ D Q),
        ∑ r ∈ univ.filter (fun r : ZMod (qk1 g k) => Nat.gcd r.val (qk1 g k) ∈ ({1} : Finset ℕ)),
          ∑ t ∈ Icc (-(W0 : ℤ)) W0 ×ˢ Icc (-(W0 : ℤ)) W0 ×ˢ nz J0,
            ‖SXg (qk1 g k) (unitsZ (Spec.dy A) (g * k))
              (b11cX (fun _ => (1 : ℝ)) α (k : ℤ) t.2.1) r t.1 t.2.2‖ ^ 2
      ≤ (psSet g (goodQ D Q)).card * (τ0 * RJk A Q τ0 (muA A D Q) W0 J0 ⌊2 * τ0⌋₊) := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨h1, h2, h3⟩ := gp_facts hg hQ.le hk
  have hk0 := pos_of_one_le_mul h1
  have hqe := qk1_eq g k hg hk0
  have hgk : g * k ∈ goodQ D Q := (mem_psSet hg).1 hk
  have hYI := unitsZ_interval A hA (g * k)
  have hU : ∀ y ∈ unitsZ (Spec.dy A) (g * k), IsUnit (y : ZMod (qk1 g k)) := by
    rw [hqe]; exact unitsZ_unit _ _
  have hW := classJ_X (qk1 g k) {1} (by simp) (by simp) (unitsZ (Spec.dy A) (g * k)) _ _ hYI
    hU (fun n => b11cX (fun _ => (1 : ℝ)) α (k : ℤ) n)
    (fun n y y' => norm_b11cX_le _ (fun _ => ⟨zero_le_one, le_rfl⟩) α k n y y') (muA A D Q)
    (by
      intro e he q' hq' r
      rw [mem_singleton] at he
      rw [hqe] at hq'
      exact mu_bound hA hQ hgk 0 (by rw [he]; rfl) hq' r)
    W0 J0 ⌊2 * τ0⌋₊ (by rw [hqe]; have : (W0 : ℝ) < (g * k : ℕ) := hWQ.trans h3; exact_mod_cast this)
    (fun n hn hnJ => tau_of hτ n hn (le_trans (by exact_mod_cast hnJ) hNτJ)) τ0
    (by
      intro e he
      rw [mem_singleton] at he; subst he
      rw [Nat.div_one, hqe]
      exact hτ _ h1 (by linarith))
  refine hW.trans ?_
  have hY : ((unitsZ (Spec.dy A) (g * k)).card : ℝ) ≤ A + 1 :=
    (by exact_mod_cast card_unitsZ_le _ _ : ((unitsZ (Spec.dy A) (g * k)).card : ℝ) ≤ (Spec.dy A).card).trans
      (card_dy_le A hA)
  have hH := H_le A hA
  have hnd := nat_div_term ⌊2 * τ0⌋₊ J0 W0 (g * k) Q hQ h3.le
  rw [hqe]
  have hG : (({1} : Finset ℕ).card : ℝ) = 1 := by simp
  rw [hG, one_mul]
  unfold RJk
  have hτ0 : 0 ≤ τ0 := by linarith
  calc (2 * (W0 : ℝ) + 1) * ((muA A D Q : ℝ) ^ 2 * (unitsZ (Spec.dy A) (g * k)).card *
        (2 * ((g * k : ℕ) : ℝ) * ((⌊2 * τ0⌋₊ * (2 * (J0 * W0) / (g * k) + 1) : ℕ) : ℝ) *
            ((⌊2 * A⌋₊ - (⌊A⌋₊ + 1) : ℕ) : ℝ) * τ0
          + 2 * ((⌊2 * A⌋₊ - (⌊A⌋₊ + 1) : ℕ) : ℝ) * J0 * τ0 + 4 * ((g * k : ℕ) : ℝ) * J0))
      ≤ (2 * (W0 : ℝ) + 1) * ((muA A D Q : ℝ) ^ 2 * (A + 1) *
        (2 * (2 * Q) * (⌊2 * τ0⌋₊ * (2 * (J0 * W0) / Q + 1)) * A * τ0
          + 2 * A * J0 * τ0 + 4 * (2 * Q) * J0)) := by
        gcongr
    _ = (2 * (W0 : ℝ) + 1) * ((muA A D Q : ℝ) ^ 2 * (A + 1) *
        (4 * Q * (⌊2 * τ0⌋₊ * (2 * (J0 * W0) / Q + 1)) * A * τ0
          + 2 * A * J0 * τ0 + 8 * Q * J0)) := by ring
    _ ≤ τ0 * ((2 * (W0 : ℝ) + 1) * ((muA A D Q : ℝ) ^ 2 * (A + 1) *
        (4 * Q * (⌊2 * τ0⌋₊ * (2 * (J0 * W0) / Q + 1)) * A * τ0
          + 2 * A * J0 * τ0 + 8 * Q * J0))) := le_mul_of_one_le_left (by positivity) h1τ

lemma twoG_card_le {τ0 Nτ : ℝ} (hτ : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ Nτ → (n.divisors.card : ℝ) ≤ τ0)
    (q : ℕ) (hq : 1 ≤ q) (hqN : (q : ℝ) ≤ Nτ) : ((twoG q).card : ℝ) ≤ τ0 :=
  (by exact_mod_cast twoG_card q : ((twoG q).card : ℝ) ≤ q.divisors.card).trans (hτ q hq hqN)

lemma tau_div_le {τ0 Nτ : ℝ} (hτ : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ Nτ → (n.divisors.card : ℝ) ≤ τ0)
    (q e : ℕ) (hq : 1 ≤ q) (hqN : (q : ℝ) ≤ Nτ) (he : e ∣ q) (he0 : 0 < e) :
    ((q / e).divisors.card : ℝ) ≤ τ0 := by
  refine hτ _ ?_ ?_
  · exact Nat.div_pos (Nat.le_of_dvd hq he) he0
  · exact le_trans (by exact_mod_cast Nat.div_le_self q e) hqN

/-- **`j ≠ 0`, `Y` side, summed over `k`.** -/
theorem sumJ_Y {g : ℕ} (hg : 0 < g) {D Q : ℝ} (hQ : 0 < Q) {A : ℝ} (hA : 0 ≤ A) (α : ℝ)
    (W0 J0 : ℕ) (hWQ : (W0 : ℝ) < Q) (τ0 Nτ : ℝ) (h1τ : 1 ≤ τ0)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ Nτ → (n.divisors.card : ℝ) ≤ τ0)
    (hNτQ : 2 * Q ≤ Nτ) (hNτJ : ((J0 * W0 : ℕ) : ℝ) ≤ Nτ) :
    ∑ k ∈ psSet g (goodQ D Q),
        ∑ r ∈ univ.filter (fun r : ZMod (qk1 g k) => Nat.gcd r.val (qk1 g k) ∈ twoG (qk1 g k)),
          ∑ t ∈ Icc (-(W0 : ℤ)) W0 ×ˢ Icc (-(W0 : ℤ)) W0 ×ˢ nz J0,
            ‖SXg (qk1 g k) (unitsZ (Spec.dy A) (g * k))
              (b11cY (fun _ => (1 : ℝ)) α (k : ℤ) t.1) r t.2.1 t.2.2‖ ^ 2
      ≤ (psSet g (goodQ D Q)).card * (τ0 * RJk A Q τ0 (muA A D Q) W0 J0 ⌊2 * τ0⌋₊) := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨h1, h2, h3⟩ := gp_facts hg hQ.le hk
  have hk0 := pos_of_one_le_mul h1
  have hqe := qk1_eq g k hg hk0
  have hgk : g * k ∈ goodQ D Q := (mem_psSet hg).1 hk
  have hYI := unitsZ_interval A hA (g * k)
  have hU : ∀ y ∈ unitsZ (Spec.dy A) (g * k), IsUnit (y : ZMod (qk1 g k)) := by
    rw [hqe]; exact unitsZ_unit _ _
  have hW := classJ_Y (qk1 g k) (twoG (qk1 g k)) (twoG_dvd _) (twoG_pos _)
    (unitsZ (Spec.dy A) (g * k)) _ _ hYI
    hU (fun z => b11cY (fun _ => (1 : ℝ)) α (k : ℤ) z)
    (fun z y y' => norm_b11cY_le _ (fun _ => ⟨zero_le_one, le_rfl⟩) α k z y y') (muA A D Q)
    (by
      intro e he q' hq' r
      obtain ⟨j, hj⟩ := twoG_pow _ _ he
      rw [hqe] at hq'
      exact mu_bound hA hQ hgk j hj.symm hq' r)
    W0 J0 ⌊2 * τ0⌋₊ (by rw [hqe]; have : (W0 : ℝ) < (g * k : ℕ) := hWQ.trans h3; exact_mod_cast this)
    (fun n hn hnJ => tau_of hτ n hn (le_trans (by exact_mod_cast hnJ) hNτJ)) τ0
    (by
      intro e he
      rw [hqe] at he ⊢
      exact tau_div_le hτ _ e h1 (by linarith) (twoG_dvd _ _ he) (twoG_pos _ _ he))
  refine hW.trans ?_
  have hY : ((unitsZ (Spec.dy A) (g * k)).card : ℝ) ≤ A + 1 :=
    (by exact_mod_cast card_unitsZ_le _ _ : ((unitsZ (Spec.dy A) (g * k)).card : ℝ) ≤ (Spec.dy A).card).trans
      (card_dy_le A hA)
  have hH := H_le A hA
  have hnd := nat_div_term ⌊2 * τ0⌋₊ J0 W0 (g * k) Q hQ h3.le
  have hG : ((twoG (qk1 g k)).card : ℝ) ≤ τ0 := by
    rw [hqe]; exact twoG_card_le hτ _ h1 (by linarith)
  rw [hqe]
  rw [hqe] at hG
  unfold RJk
  have hτ0 : 0 ≤ τ0 := by linarith
  calc (2 * (W0 : ℝ) + 1) * (((twoG (g * k)).card : ℝ) * (muA A D Q : ℝ) ^ 2 * (unitsZ (Spec.dy A) (g * k)).card *
        (2 * ((g * k : ℕ) : ℝ) * ((⌊2 * τ0⌋₊ * (2 * (J0 * W0) / (g * k) + 1) : ℕ) : ℝ) *
            ((⌊2 * A⌋₊ - (⌊A⌋₊ + 1) : ℕ) : ℝ) * τ0
          + 2 * ((⌊2 * A⌋₊ - (⌊A⌋₊ + 1) : ℕ) : ℝ) * J0 * τ0 + 4 * ((g * k : ℕ) : ℝ) * J0))
      ≤ (2 * (W0 : ℝ) + 1) * (τ0 * (muA A D Q : ℝ) ^ 2 * (A + 1) *
        (2 * (2 * Q) * (⌊2 * τ0⌋₊ * (2 * (J0 * W0) / Q + 1)) * A * τ0
          + 2 * A * J0 * τ0 + 4 * (2 * Q) * J0)) := by
        gcongr
    _ = τ0 * ((2 * (W0 : ℝ) + 1) * ((muA A D Q : ℝ) ^ 2 * (A + 1) *
        (4 * Q * (⌊2 * τ0⌋₊ * (2 * (J0 * W0) / Q + 1)) * A * τ0
          + 2 * A * J0 * τ0 + 8 * Q * J0))) := by ring

/-- The per-`k` bound of the zero-lift class sums. -/
def RZk (A Q D τ0 : ℝ) (μ W0 : ℕ) : ℝ :=
  2 * W0 * τ0 * (τ0 * (τ0 * τ0 * (3 + 2 * Real.log (2 * Q))) ^ 4 * (A + 1) ^ 4 / (Q / (2 * D ^ 2))
    + (τ0 * τ0 * (3 + 2 * Real.log (2 * Q))) ^ 2 * (2 * Q) * (μ * (A + 1)))

lemma qdiv_facts {D Q : ℝ} (hQ : 1 ≤ Q) {q e : ℕ} (hq : q ∈ goodQ D Q) (j : ℕ) (he : e = 2 ^ j)
    (hdvd : e ∣ q) :
    Real.log ((q / e : ℕ) : ℝ) ≤ Real.log (2 * Q) ∧ Q / (2 * D ^ 2) ≤ ((q / e : ℕ) : ℝ) := by
  have hd := dyadic_bounds (by linarith) (goodQ_sub D Q hq)
  have he0 : 0 < e := by rw [he]; positivity
  have hqe : q = e * (q / e) := (Nat.mul_div_cancel' hdvd).symm
  have hq1 : 1 ≤ q / e := by
    have hq0 : 0 < q := by
      have : (0 : ℝ) < q := by linarith [hd.1]
      exact_mod_cast this
    exact Nat.div_pos (Nat.le_of_dvd hq0 hdvd) he0
  refine ⟨Real.log_le_log (by exact_mod_cast hq1) ?_, q_div_ge (by linarith) hq j he hqe⟩
  exact le_trans (by exact_mod_cast Nat.div_le_self q e) hd.2

/-- **Zero lifts, `X` side (`n = 0`, `z ≠ 0`), summed over `k`.** -/
theorem sumZ_X (hW : WeilKloosterman) {g : ℕ} (hg : 0 < g) {D Q : ℝ} (hQ : 1 ≤ Q) {A : ℝ}
    (hA : 0 ≤ A) (α : ℝ) (W0 : ℕ) (τ0 Nτ : ℝ) (h1τ : 1 ≤ τ0)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ Nτ → (n.divisors.card : ℝ) ≤ τ0) (hNτQ : 2 * Q ≤ Nτ)
    (hD : 0 < D) :
    ∑ k ∈ psSet g (goodQ D Q),
        ∑ r ∈ univ.filter (fun r : ZMod (qk1 g k) => Nat.gcd r.val (qk1 g k) ∈ ({1} : Finset ℕ)),
          ∑ t ∈ nz W0 ×ˢ ({0} : Finset ℤ) ×ˢ ({0} : Finset ℤ),
            ‖SXg (qk1 g k) (unitsZ (Spec.dy A) (g * k))
              (b11cX (fun _ => (1 : ℝ)) α (k : ℤ) t.2.1) r t.1 t.2.2‖ ^ 2
      ≤ (psSet g (goodQ D Q)).card * (τ0 * RZk A Q D τ0 (muA A D Q) W0) := by
  have hQ0 : 0 < Q := by linarith
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨h1, h2, h3⟩ := gp_facts hg hQ0.le hk
  have hk0 := pos_of_one_le_mul h1
  have hqe := qk1_eq g k hg hk0
  have hgk : g * k ∈ goodQ D Q := (mem_psSet hg).1 hk
  rw [unitsZ_dy_eq_cbox A hA]
  have hW := classZ_X hW (qk1 g k) {1} (by simp) (by simp) (g * k) (⌊A⌋₊ + 1) ⌊2 * A⌋₊
    (by omega) (by rw [hqe]) α (k : ℤ) τ0 τ0 (Real.log (2 * Q)) (Q / (2 * D ^ 2))
    (by positivity) (Real.log_nonneg (by linarith)) (hτ _ h1 (by linarith))
    (by
      intro e he
      rw [mem_singleton] at he; subst he
      rw [Nat.div_one, hqe]
      have f := qdiv_facts hQ hgk 0 rfl (one_dvd _)
      rw [pow_zero, Nat.div_one] at f
      exact ⟨hτ _ h1 (by linarith), f⟩)
    (muA A D Q)
    (by
      intro e he q' hq' r
      rw [mem_singleton] at he
      rw [hqe] at hq'
      rw [← unitsZ_dy_eq_cbox A hA]
      exact mu_bound hA hQ0 hgk 0 (by rw [he]; rfl) hq' r) W0
  refine hW.trans ?_
  have hG : (({1} : Finset ℕ).card : ℝ) = 1 := by simp
  rw [hG, one_mul, hqe]
  have hlen := len_le A hA
  unfold RZk
  have hτ0 : 0 ≤ τ0 := by linarith
  have hl : 0 ≤ 3 + 2 * Real.log (2 * Q) := by linarith [Real.log_nonneg (by linarith : (1:ℝ) ≤ 2 * Q)]
  calc 2 * (W0 : ℝ) * τ0 * (τ0 * (τ0 * τ0 * (3 + 2 * Real.log (2 * Q))) ^ 4 *
          ((⌊2 * A⌋₊ + 1 - (⌊A⌋₊ + 1) : ℕ) : ℝ) ^ 4 / (Q / (2 * D ^ 2))
        + (τ0 * τ0 * (3 + 2 * Real.log (2 * Q))) ^ 2 * ((g * k : ℕ) : ℝ) *
          ((muA A D Q : ℝ) * ((⌊2 * A⌋₊ + 1 - (⌊A⌋₊ + 1) : ℕ) : ℝ)))
      ≤ RZk A Q D τ0 (muA A D Q) W0 := by unfold RZk; gcongr
    _ ≤ τ0 * RZk A Q D τ0 (muA A D Q) W0 := le_mul_of_one_le_left (by unfold RZk; positivity) h1τ

/-- **Zero lifts, `Y` side (`z = 0`, `n ≠ 0`), summed over `k`.** -/
theorem sumZ_Y (hW : WeilKloosterman) {g : ℕ} (hg : 0 < g) {D Q : ℝ} (hQ : 1 ≤ Q) {A : ℝ}
    (hA : 0 ≤ A) (α : ℝ) (W0 : ℕ) (τ0 Nτ : ℝ) (h1τ : 1 ≤ τ0)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ Nτ → (n.divisors.card : ℝ) ≤ τ0) (hNτQ : 2 * Q ≤ Nτ)
    (hD : 0 < D) :
    ∑ k ∈ psSet g (goodQ D Q),
        ∑ r ∈ univ.filter (fun r : ZMod (qk1 g k) => Nat.gcd r.val (qk1 g k) ∈ twoG (qk1 g k)),
          ∑ t ∈ ({0} : Finset ℤ) ×ˢ nz W0 ×ˢ ({0} : Finset ℤ),
            ‖SXg (qk1 g k) (unitsZ (Spec.dy A) (g * k))
              (b11cY (fun _ => (1 : ℝ)) α (k : ℤ) t.1) r t.2.1 t.2.2‖ ^ 2
      ≤ (psSet g (goodQ D Q)).card * (τ0 * RZk A Q D τ0 (muA A D Q) W0) := by
  have hQ0 : 0 < Q := by linarith
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨h1, h2, h3⟩ := gp_facts hg hQ0.le hk
  have hk0 := pos_of_one_le_mul h1
  have hqe := qk1_eq g k hg hk0
  have hgk : g * k ∈ goodQ D Q := (mem_psSet hg).1 hk
  rw [unitsZ_dy_eq_cbox A hA]
  have hW := classZ_Y hW (qk1 g k) (twoG (qk1 g k)) (twoG_dvd _) (twoG_pos _) (g * k)
    (⌊A⌋₊ + 1) ⌊2 * A⌋₊
    (by omega) (by rw [hqe]) α (k : ℤ) τ0 τ0 (Real.log (2 * Q)) (Q / (2 * D ^ 2))
    (by positivity) (Real.log_nonneg (by linarith)) (hτ _ h1 (by linarith))
    (by
      intro e he
      rw [hqe] at he ⊢
      obtain ⟨j, hj⟩ := twoG_pow _ _ he
      have f := qdiv_facts hQ hgk j hj.symm (twoG_dvd _ _ he)
      exact ⟨tau_div_le hτ _ e h1 (by linarith) (twoG_dvd _ _ he) (twoG_pos _ _ he), f⟩)
    (muA A D Q)
    (by
      intro e he q' hq' r
      obtain ⟨j, hj⟩ := twoG_pow _ _ he
      rw [hqe] at hq'
      rw [← unitsZ_dy_eq_cbox A hA]
      exact mu_bound hA hQ0 hgk j hj.symm hq' r) W0
  refine hW.trans ?_
  have hG : ((twoG (qk1 g k)).card : ℝ) ≤ τ0 := by
    rw [hqe]; exact twoG_card_le hτ _ h1 (by linarith)
  rw [hqe]
  rw [hqe] at hG
  have hlen := len_le A hA
  have hτ0 : 0 ≤ τ0 := by linarith
  have hl : 0 ≤ 3 + 2 * Real.log (2 * Q) := by linarith [Real.log_nonneg (by linarith : (1:ℝ) ≤ 2 * Q)]
  gcongr
  unfold RZk
  gcongr

/-- The bound of the class sums with both lifts nonzero (without the factor for the classes `e`). -/
def RB (A Q D τ0 a Xr Kc : ℝ) (μ W0 D0 T0 : ℕ) : ℝ :=
  2 * W0 * τ0 / (Q / (2 * D ^ 2)) *
    (Kc * (2 * W0) *
        ((D0 : ℝ) ^ 2 * (τ0 * ((D0 : ℝ) ^ 2 / (2 * (a ^ 10 / A))
            + (A + 1) / (((D0 ^ 4 : ℕ) : ℝ) + 1) + 1)) ^ 4
          + τ0 * (τ0 * τ0 * (3 + 2 * Real.log (2 * Q))) ^ 4 * (A + 1) ^ 4 / D0
          + (τ0 * τ0 * (3 + 2 * Real.log (2 * Q))) ^ 2 * (2 * Q) * ((2 * Q) * (μ * (A + 1))))
      + a ^ 5 * T0 * (Xr / a ^ 10) * ((D0 : ℝ) ^ 2 * (A + 1) ^ 4))

lemma card_prod_nz (Ks : Finset ℕ) (W0 : ℕ) :
    ((Ks ×ˢ nz W0).card : ℝ) ≤ Ks.card * (2 * W0) := by
  rw [card_product]; push_cast
  exact mul_le_mul_of_nonneg_left (card_nz W0) (Nat.cast_nonneg _)

lemma T0_bound (Ks : Finset ℕ) (hK : ∀ k ∈ Ks, 0 < k) (W0 : ℕ) (Xr τ0 Nτ : ℝ)
    (hτ : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ Nτ → (n.divisors.card : ℝ) ≤ τ0) (hXN : Xr ≤ Nτ)
    (hX : ∀ pn ∈ Ks ×ˢ nz W0, ((pn.1 * pn.2.natAbs : ℕ) : ℝ) ≤ Xr) (m : ℕ) :
    ((Ks ×ˢ nz W0).filter (fun pn => pn.1 * pn.2.natAbs = m)).card ≤ ⌊2 * τ0⌋₊ := by
  refine pair_count_le Ks (nz W0) ⌊Xr⌋₊ _ hK (fun n hn => (mem_nz.1 hn).1) ?_ ?_ m
  · intro p hp n hn
    exact Nat.le_floor (hX (p, n) (mem_product.2 ⟨hp, hn⟩))
  · intro n hn hnX
    have h0 : 0 ≤ Xr := by
      have : (1 : ℝ) ≤ ⌊Xr⌋₊ := by exact_mod_cast hn.trans hnX
      by_contra hneg
      push_neg at hneg
      rw [Nat.floor_eq_zero.2 (by linarith)] at this
      norm_num at this
    exact tau_of hτ n hn ((by exact_mod_cast hnX : (n : ℝ) ≤ ⌊Xr⌋₊).trans
      ((Nat.floor_le h0).trans hXN))

lemma logE_le {Q : ℝ} (hQ : 1 ≤ Q) :
    ((Nat.log 2 ⌊2 * Q⌋₊ + 1 : ℕ) : ℝ) ≤ 3 + 2 * Real.log (2 * Q) := by
  set R := Nat.log 2 ⌊2 * Q⌋₊
  have h1 : 2 ^ R ≤ ⌊2 * Q⌋₊ := Nat.pow_log_le_self 2 (by
    have : (1 : ℝ) ≤ ⌊2 * Q⌋₊ := by
      have := Nat.lt_floor_add_one (2 * Q)
      have h2 : (1 : ℕ) ≤ ⌊2 * Q⌋₊ := Nat.le_floor (by push_cast; linarith)
      exact_mod_cast h2
    have : 1 ≤ ⌊2 * Q⌋₊ := by exact_mod_cast this
    omega)
  have h2 : (2 : ℝ) ^ R ≤ 2 * Q := by
    have := (Nat.cast_le (α := ℝ)).2 h1
    push_cast at this
    exact this.trans (Nat.floor_le (by linarith))
  have h3 : (R : ℝ) * Real.log 2 ≤ Real.log (2 * Q) := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlQ : 0 ≤ Real.log (2 * Q) := Real.log_nonneg (by linarith)
  have hR : (R : ℝ) ≤ 2 * Real.log (2 * Q) := by
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith
  push_cast; linarith

set_option maxRecDepth 10000 in
/-- **Both lifts nonzero, `X` side, summed over `k` (b16).** -/
theorem sumB_X (hW : WeilKloosterman) : ∃ A0 : ℝ, ∀ (N α A Xr a : ℝ), 2 ≤ N → A0 ≤ a →
    Spec.heightAtLeast N α (a ^ 32) → a ^ 100 ≤ A → a ^ 100 ≤ Xr → N ≤ a * (A * Xr) →
    ∀ {g : ℕ}, 0 < g → ∀ {D Q : ℝ}, 1 ≤ Q → 0 ≤ A → 0 < D → ∀ (W0 : ℕ) (τ0 Nτ : ℝ), 1 ≤ τ0 →
    (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ Nτ → (n.divisors.card : ℝ) ≤ τ0) → 2 * Q ≤ Nτ → Xr ≤ Nτ →
    (∀ pn ∈ psSet g (goodQ D Q) ×ˢ nz W0, ((pn.1 * pn.2.natAbs : ℕ) : ℝ) ≤ Xr) →
    ∀ (D0 : ℕ), 1 ≤ D0 → ((D0 : ℝ) ^ 5 ≤ a ^ 5) →
    ∑ k ∈ psSet g (goodQ D Q),
        ∑ r ∈ univ.filter (fun r : ZMod (qk1 g k) => Nat.gcd r.val (qk1 g k) ∈ ({1} : Finset ℕ)),
          ∑ t ∈ nz W0 ×ˢ nz W0 ×ˢ ({0} : Finset ℤ),
            ‖SXg (qk1 g k) (unitsZ (Spec.dy A) (g * k))
              (b11cX (fun _ => (1 : ℝ)) α (k : ℤ) t.2.1) r t.1 t.2.2‖ ^ 2
      ≤ RB A Q D τ0 a Xr (psSet g (goodQ D Q)).card (muA A D Q) W0 D0 ⌊2 * τ0⌋₊ := by
  obtain ⟨A0, hA0⟩ := classB_X hW
  refine ⟨max A0 1, ?_⟩
  intro N α A Xr a hN ha' hH hA hX hAX g hg D Q hQ hA0' hD W0 τ0 Nτ h1τ hτ hNτQ hXN hpX D0 hD01 hD0a
  have hQ0 : 0 < Q := by linarith
  have ha : A0 ≤ a := le_trans (le_max_left _ _) ha'
  have ha0 : 0 ≤ a := le_trans (by norm_num) (le_trans (le_max_right A0 1) ha')
  have hK : ∀ k ∈ psSet g (goodQ D Q), 0 < k := fun k hk => pos_of_one_le_mul (gp_facts hg hQ0.le hk).1
  simp_rw [unitsZ_dy_eq_cbox A hA0']
  have h := hA0 N α A Xr a hN ha hH hA hX hAX (psSet g (goodQ D Q)) (qk1 g) (fun k => g * k)
    (fun k hk => ⟨Nat.mul_pos hg (hK k hk), by rw [qk1_eq g k hg (hK k hk)]⟩)
    (⌊A⌋₊ + 1) ⌊2 * A⌋₊ τ0 τ0 (Real.log (2 * Q)) (Q / (2 * D ^ 2)) (2 * Q) (by positivity)
    (Real.log_nonneg (by linarith)) (by linarith) (by linarith)
    (by
      intro k hk
      obtain ⟨h1, h2, h3⟩ := gp_facts hg hQ0.le hk
      have hgk : g * k ∈ goodQ D Q := (mem_psSet hg).1 hk
      have f := qdiv_facts hQ hgk 0 rfl (one_dvd _)
      rw [pow_zero, Nat.div_one] at f
      rw [qk1_eq g k hg (hK k hk)]
      exact ⟨hτ _ h1 (by linarith), hτ _ h1 (by linarith), f.1, f.2, h2⟩)
    (muA A D Q)
    (by
      intro k hk r
      have hgk : g * k ∈ goodQ D Q := (mem_psSet hg).1 hk
      rw [← unitsZ_dy_eq_cbox A hA0']
      exact mu_bound hA0' hQ0 hgk 0 rfl (by rw [qk1_eq g k hg (hK k hk), pow_zero, one_mul]) r)
    W0 ⌊2 * τ0⌋₊ hpX (T0_bound _ hK W0 Xr τ0 Nτ hτ hXN hpX) D0 (D0 ^ 4) hD01
    (by push_cast; rw [← pow_succ]; exact hD0a)
  refine h.trans ?_
  have hlen := len_le A hA0'
  have hKc := card_prod_nz (psSet g (goodQ D Q)) W0
  have hτ0 : 0 ≤ τ0 := by linarith
  have hl : 0 ≤ 3 + 2 * Real.log (2 * Q) := by linarith [Real.log_nonneg (by linarith : (1:ℝ) ≤ 2 * Q)]
  have hXr0 : 0 ≤ Xr := le_trans (by positivity) hX
  unfold RB
  gcongr

/-- The powers of two up to `2Q`. -/
def Eset (Q : ℝ) : Finset ℕ := (range (Nat.log 2 ⌊2 * Q⌋₊ + 1)).image (2 ^ ·)

lemma Eset_card {Q : ℝ} (hQ : 1 ≤ Q) : ((Eset Q).card : ℝ) ≤ 3 + 2 * Real.log (2 * Q) := by
  refine le_trans ?_ (logE_le hQ)
  have := card_image_le (s := range (Nat.log 2 ⌊2 * Q⌋₊ + 1)) (f := (2 ^ · : ℕ → ℕ))
  rw [card_range] at this
  exact_mod_cast this

lemma twoG_sub_Eset {Q : ℝ} (q : ℕ) (hq : 1 ≤ q) (hqQ : (q : ℝ) ≤ 2 * Q) : twoG q ⊆ Eset Q := by
  intro d hd
  obtain ⟨j, rfl⟩ := twoG_pow _ _ hd
  have hle : 2 ^ j ≤ q := Nat.le_of_dvd (by omega) (twoG_dvd _ _ hd)
  have h2 : 2 ^ j ≤ ⌊2 * Q⌋₊ := Nat.le_floor (le_trans (by exact_mod_cast hle) hqQ)
  refine mem_image.2 ⟨j, mem_range.2 ?_, rfl⟩
  have := Nat.le_log_of_pow_le (by norm_num) h2
  omega

set_option maxRecDepth 10000 in
/-- **Both lifts nonzero, `Y` side, summed over `k` (b16 for each class `e`).** -/
theorem sumB_Y (hW : WeilKloosterman) : ∃ A0 : ℝ, ∀ (N α A Xr a : ℝ), 2 ≤ N → A0 ≤ a →
    Spec.heightAtLeast N α (a ^ 32) → a ^ 100 ≤ A → a ^ 100 ≤ Xr → N ≤ a * (A * Xr) →
    ∀ {g : ℕ}, 0 < g → ∀ {D Q : ℝ}, 1 ≤ Q → 0 ≤ A → 0 < D → ∀ (W0 : ℕ) (τ0 Nτ : ℝ), 1 ≤ τ0 →
    (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ Nτ → (n.divisors.card : ℝ) ≤ τ0) → 2 * Q ≤ Nτ → Xr ≤ Nτ →
    (∀ pn ∈ psSet g (goodQ D Q) ×ˢ nz W0, ((pn.1 * pn.2.natAbs : ℕ) : ℝ) ≤ Xr) →
    ∀ (D0 : ℕ), 1 ≤ D0 → ((D0 : ℝ) ^ 5 ≤ a ^ 5) →
    ∑ k ∈ psSet g (goodQ D Q),
        ∑ r ∈ univ.filter (fun r : ZMod (qk1 g k) => Nat.gcd r.val (qk1 g k) ∈ twoG (qk1 g k)),
          ∑ t ∈ nz W0 ×ˢ nz W0 ×ˢ ({0} : Finset ℤ),
            ‖SXg (qk1 g k) (unitsZ (Spec.dy A) (g * k))
              (b11cY (fun _ => (1 : ℝ)) α (k : ℤ) t.1) r t.2.1 t.2.2‖ ^ 2
      ≤ (3 + 2 * Real.log (2 * Q)) *
          RB A Q D τ0 a Xr (psSet g (goodQ D Q)).card (muA A D Q) W0 D0 ⌊2 * τ0⌋₊ := by
  obtain ⟨A0, hA0⟩ := classB_Y hW
  refine ⟨max A0 1, ?_⟩
  intro N α A Xr a hN ha' hH hA hX hAX g hg D Q hQ hA0' hD W0 τ0 Nτ h1τ hτ hNτQ hXN hpX D0 hD01 hD0a
  have hQ0 : 0 < Q := by linarith
  have ha : A0 ≤ a := le_trans (le_max_left _ _) ha'
  have ha0 : 0 ≤ a := le_trans (by norm_num) (le_trans (le_max_right A0 1) ha')
  have hK : ∀ k ∈ psSet g (goodQ D Q), 0 < k := fun k hk => pos_of_one_le_mul (gp_facts hg hQ0.le hk).1
  have hEpow : ∀ e ∈ Eset Q, ∃ j, e = 2 ^ j := by
    intro e he; obtain ⟨j, -, rfl⟩ := mem_image.1 he; exact ⟨j, rfl⟩
  simp_rw [unitsZ_dy_eq_cbox A hA0']
  have h := hA0 N α A Xr a hN ha hH hA hX hAX (psSet g (goodQ D Q)) (qk1 g) (fun k => g * k)
    (fun k hk => ⟨Nat.mul_pos hg (hK k hk), by rw [qk1_eq g k hg (hK k hk)]⟩)
    (⌊A⌋₊ + 1) ⌊2 * A⌋₊ τ0 τ0 (Real.log (2 * Q)) (Q / (2 * D ^ 2)) (2 * Q) (by positivity)
    (Real.log_nonneg (by linarith)) (by linarith) (by linarith) (by linarith) (Eset Q)
    (by
      intro k hk
      obtain ⟨h1, h2, -⟩ := gp_facts hg hQ0.le hk
      rw [qk1_eq g k hg (hK k hk)]
      exact twoG_sub_Eset _ h1 h2)
    (by intro e he; obtain ⟨j, rfl⟩ := hEpow e he; positivity)
    (by
      intro e he k hk hdvd
      obtain ⟨h1, h2, -⟩ := gp_facts hg hQ0.le hk
      have hgk : g * k ∈ goodQ D Q := (mem_psSet hg).1 hk
      rw [qk1_eq g k hg (hK k hk)] at hdvd ⊢
      obtain ⟨j, hj⟩ := hEpow e he
      have he0 : 0 < e := by rw [hj]; positivity
      have hq1 : 1 ≤ g * k / e := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) he0
      rw [max_eq_left hq1]
      have f := qdiv_facts hQ hgk j hj hdvd
      refine ⟨hτ _ h1 (by linarith), tau_div_le hτ _ e h1 (by linarith) hdvd he0, f.1, f.2, ?_⟩
      exact le_trans (by exact_mod_cast Nat.div_le_self (g * k) e) h2)
    (muA A D Q)
    (by
      intro e he k hk hdvd r
      have hgk : g * k ∈ goodQ D Q := (mem_psSet hg).1 hk
      obtain ⟨j, hj⟩ := hEpow e he
      have he0 : 0 < e := by rw [hj]; positivity
      have hqe : g * k = e * max (qk1 g k / e) 1 := by
        rw [qk1_eq g k hg (hK k hk)] at hdvd ⊢
        have hq1 : 1 ≤ g * k / e := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hg (hK k hk)) hdvd) he0
        rw [max_eq_left hq1]
        exact (Nat.mul_div_cancel' hdvd).symm
      rw [← unitsZ_dy_eq_cbox A hA0']
      exact mu_bound hA0' hQ0 hgk j hj hqe r)
    W0 ⌊2 * τ0⌋₊ hpX (T0_bound _ hK W0 Xr τ0 Nτ hτ hXN hpX) D0 (D0 ^ 4) hD01
    (by push_cast; rw [← pow_succ]; exact hD0a)
  refine h.trans ?_
  have hlen := len_le A hA0'
  have hKc := card_prod_nz (psSet g (goodQ D Q)) W0
  have hτ0 : 0 ≤ τ0 := by linarith
  have hl : 0 ≤ 3 + 2 * Real.log (2 * Q) := by linarith [Real.log_nonneg (by linarith : (1:ℝ) ≤ 2 * Q)]
  have hXr0 : 0 ≤ Xr := le_trans (by positivity) hX
  have hE := Eset_card hQ
  unfold RB
  gcongr

end B17C

end DigitSums.H1.RedM
