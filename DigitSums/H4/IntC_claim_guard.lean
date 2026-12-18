import Mathlib
import DigitSums.H4.IntSkeleton
import DigitSums.H4.PolyArcCount

open Finset Polynomial
open scoped Classical
namespace H4.Int

noncomputable section


/-- a fraction `k / D` with `0 < k < D` is at distance `≥ 1/D` from the integers. -/
theorem claim_guard_dist1_frac (k : ℤ) (D : ℕ) (hk0 : 0 < k) (hkD : k < D) :
    1 / (D : ℝ) ≤ dist1 ((k : ℝ) / D) := by
  have hD : (0 : ℝ) < D := by
    have : (0 : ℤ) < D := lt_trans hk0 hkD
    exact_mod_cast this
  unfold dist1
  set z : ℤ := round ((k : ℝ) / D)
  have hrw : (k : ℝ) / D - z = ((k - z * D : ℤ) : ℝ) / D := by
    push_cast; field_simp
  rw [hrw, abs_div, abs_of_pos hD]
  apply div_le_div_of_nonneg_right _ hD.le
  have hne : k - z * D ≠ 0 := by
    intro h
    have hk : k = z * D := by linarith
    rcases le_or_gt z 0 with hz | hz
    · have : z * (D : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hz (by positivity)
      linarith
    · have : (D : ℤ) ≤ z * D := by nlinarith
      linarith
  have := Int.one_le_abs hne
  exact_mod_cast this

/-- shifting the argument of a nonnegative function supported on `[0, N)` does not increase
its sum over `[0, N)`. -/
theorem claim_guard_shift (N : ℕ) (g : ℤ → ℝ) (hg0 : ∀ n, 0 ≤ g n)
    (hgz : ∀ n : ℤ, ¬ (0 ≤ n ∧ n < N) → g n = 0) (S : ℤ) :
    ∑ x ∈ range N, g ((x : ℤ) + S) ≤ ∑ x ∈ range N, g (x : ℤ) := by
  have hinj : Set.InjOn (fun x : ℕ => (x : ℤ) + S) (range N) := by
    intro a _ c _ h; simpa using h
  have hinj2 : Set.InjOn (fun x : ℕ => (x : ℤ)) (range N) := by
    intro a _ c _ h; simpa using h
  rw [← Finset.sum_image (f := g) hinj, ← Finset.sum_image (f := g) hinj2]
  calc ∑ n ∈ (range N).image (fun x : ℕ => (x : ℤ) + S), g n
      ≤ ∑ n ∈ (range N).image (fun x : ℕ => (x : ℤ) + S) ∪ (range N).image (fun x : ℕ => (x : ℤ)),
          g n := sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => hg0 _)
    _ = ∑ n ∈ (range N).image (fun x : ℕ => (x : ℤ)), g n := by
      symm
      apply sum_subset subset_union_right
      intro n _ hn
      apply hgz
      rintro ⟨h0, h1⟩
      apply hn
      rw [mem_image]
      exact ⟨n.toNat, by simp only [mem_range]; omega, by omega⟩

theorem claim_guard_tend (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) (K : ℝ) :
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → K ≤ ((b : ℝ) ^ ν) ^ s := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ s) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hs).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  exact Filter.eventually_atTop.1 (ht.eventually_ge_atTop K)

/-- the arc count of INT §6 ¶3: `‖P(n)/b^l‖ ≤ η` on `[0, 4X)` has density `≤ 2η + 12 X^{-τ}`,
for `X ≤ b^l ≤ b^{C_P} X^{d - ε}` (Weyl inverse on the leading coefficient + Erdős–Turán,
`H4.poly_arc_count`). -/
theorem claim_guard_count (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 1 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) (CP : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ l : ℕ, (ν : ℝ) ≤ l →
      (l : ℝ) ≤ P.natDegree * ν + CP - ε * ν → ∀ η : ℝ, 0 ≤ η →
      (((Finset.range (4 * b ^ ν)).filter (fun n : ℕ =>
          dist1 (((P.eval (n : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l) ≤ η)).card : ℝ) / (4 * (b : ℝ) ^ ν)
        ≤ 2 * η + 12 * ((b : ℝ) ^ ν) ^ (-τ) := by
  set d := P.natDegree with hdd
  obtain ⟨Cp, Kp, hCp, hKp, hPAC⟩ := H4.poly_arc_count d hd
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set τ : ℝ := ε / (2 * (2 * Kp + d + 1)) with hτ
  have hden : 0 < 2 * (2 * Kp + d + 1) := by positivity
  have hτ0 : 0 < τ := by positivity
  -- exponent facts
  have hτd : (2 * Kp + d) * τ ≤ ε / 2 := by
    rw [hτ, mul_div_assoc', div_le_div_iff₀ hden (by norm_num)]; nlinarith
  have hs1 : 0 < 1 - 2 * τ * Kp := by
    have : 2 * τ * Kp ≤ (2 * Kp + d) * τ := by nlinarith
    linarith
  have hs2 : 0 < 1 - (2 * Kp + 1) * τ := by
    have : (2 * Kp + 1) * τ ≤ (2 * Kp + d) * τ := by nlinarith
    linarith
  have had : (0 : ℝ) < (P.leadingCoeff : ℝ) := by exact_mod_cast hlead
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  obtain ⟨νa, hνa⟩ := claim_guard_tend b hb (2 * τ) (by positivity) 2
  obtain ⟨νb, hνb⟩ := claim_guard_tend b hb _ hs1 Cp
  obtain ⟨νc, hνc⟩ := claim_guard_tend b hb _ hs2 (Cp * P.leadingCoeff + 1)
  obtain ⟨νd, hνd⟩ := claim_guard_tend b hb (ε / 2) (by positivity) (Cp * (b : ℝ) ^ CP + 1)
  refine ⟨τ, hτ0, max (max νa νb) (max νc νd), fun ν hν l hl1 hl2 η hη => ?_⟩
  have hνa' := hνa ν (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν)
  have hνb' := hνb ν (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν)
  have hνc' := hνc ν (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν)
  have hνd' := hνd ν (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hν)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  set T : ℝ := X ^ (2 * τ) with hT
  set H' : ℕ := ⌊X ^ τ⌋₊ with hH'
  have hXτ1 : 1 ≤ X ^ τ := Real.one_le_rpow hX1 hτ0.le
  have hH'1 : 1 ≤ H' := (Nat.one_le_floor_iff _).2 hXτ1
  have hH'le : (H' : ℝ) ≤ X ^ τ := Nat.floor_le (by positivity)
  have hH'lt : X ^ τ < (H' : ℝ) + 1 := Nat.lt_floor_add_one _
  have hTK : T ^ Kp = X ^ (2 * τ * Kp) := by
    rw [hT, ← Real.rpow_mul hX0.le]
  have hNr : ((4 * b ^ ν : ℕ) : ℝ) = 4 * X := by push_cast; rfl
  have hCT : Cp * T ^ Kp ≤ X := by
    rw [hTK]
    calc Cp * X ^ (2 * τ * Kp) ≤ X ^ (1 - 2 * τ * Kp) * X ^ (2 * τ * Kp) :=
          mul_le_mul_of_nonneg_right hνb' (by positivity)
      _ = X := by rw [← Real.rpow_add hX0]; simp
  -- `b^l` bounds
  have hbl : X ≤ (b : ℝ) ^ l := by
    rw [hX]; exact pow_le_pow_right₀ hb1.le (by exact_mod_cast hl1)
  have hbl2 : (b : ℝ) ^ l ≤ X ^ d * (b : ℝ) ^ CP * (X ^ ε)⁻¹ := by
    have h1 : (b : ℝ) ^ ((d : ℝ) * ν) = X ^ d := by
      rw [mul_comm, Real.rpow_mul hb0.le, Real.rpow_natCast, Real.rpow_natCast]
    have h2 : (b : ℝ) ^ (ε * ν) = X ^ ε := by
      rw [mul_comm, Real.rpow_mul hb0.le, Real.rpow_natCast]
    have h3 : (b : ℝ) ^ ((CP : ℕ) : ℝ) = (b : ℝ) ^ CP := Real.rpow_natCast _ _
    calc (b : ℝ) ^ l = (b : ℝ) ^ ((l : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (b : ℝ) ^ ((d : ℝ) * ν + CP - ε * ν) := Real.rpow_le_rpow_of_exponent_le hb1.le hl2
      _ = _ := by rw [Real.rpow_sub hb0, Real.rpow_add hb0, h1, h2, h3, div_eq_mul_inv]
  have hcard := hPAC (4 * b ^ ν) H' T η 0 (fun i => (P.coeff i : ℝ) / (b : ℝ) ^ l) hνa'
    (by rw [hNr]; linarith) hH'1 hη (by
      intro q hq1 hqle
      have hqle' : (q : ℝ) ≤ Cp * X ^ ((2 * Kp + 1) * τ) := by
        refine hqle.trans ?_
        rw [hTK, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hCp.le
        calc X ^ (2 * τ * Kp) * (H' : ℝ) ≤ X ^ (2 * τ * Kp) * X ^ τ :=
              mul_le_mul_of_nonneg_left hH'le (by positivity)
          _ = _ := by rw [← Real.rpow_add hX0]; ring_nf
      -- q * a_d < b^l
      have hqa : (q : ℝ) * P.leadingCoeff < X := by
        calc (q : ℝ) * P.leadingCoeff ≤ Cp * X ^ ((2 * Kp + 1) * τ) * P.leadingCoeff :=
              mul_le_mul_of_nonneg_right hqle' had.le
          _ < (Cp * P.leadingCoeff + 1) * X ^ ((2 * Kp + 1) * τ) := by
              have : 0 < X ^ ((2 * Kp + 1) * τ) := by positivity
              nlinarith
          _ ≤ X ^ (1 - (2 * Kp + 1) * τ) * X ^ ((2 * Kp + 1) * τ) :=
              mul_le_mul_of_nonneg_right hνc' (by positivity)
          _ = X := by rw [← Real.rpow_add hX0]; simp
      have hcd : (q : ℝ) * ((P.coeff d : ℝ) / (b : ℝ) ^ l)
          = (((q * P.leadingCoeff : ℤ)) : ℝ) / ((b ^ l : ℕ) : ℝ) := by
        rw [Polynomial.leadingCoeff]; push_cast; ring
      have hfr := claim_guard_dist1_frac (q * P.leadingCoeff) (b ^ l)
        (mul_pos (by exact_mod_cast hq1) hlead) (by
          have : (((q * P.leadingCoeff : ℤ)) : ℝ) < ((b ^ l : ℕ) : ℝ) := by
            push_cast; linarith
          exact_mod_cast this)
      show _ < dist1 ((q : ℝ) * ((P.coeff d : ℝ) / (b : ℝ) ^ l))
      rw [hcd]
      refine lt_of_lt_of_le ?_ hfr
      -- Cp T^Kp H'^d / N^d < 1 / b^l
      have hblpos : (0 : ℝ) < (b : ℝ) ^ l := by positivity
      have hnum : Cp * T ^ Kp * (H' : ℝ) ^ d ≤ Cp * X ^ (ε / 2) := by
        rw [hTK, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hCp.le
        calc X ^ (2 * τ * Kp) * (H' : ℝ) ^ d ≤ X ^ (2 * τ * Kp) * (X ^ τ) ^ d :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hH'le d) (by positivity)
          _ = X ^ ((2 * Kp + d) * τ) := by
              rw [← Real.rpow_natCast (X ^ τ) d, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]
              ring_nf
          _ ≤ X ^ (ε / 2) := Real.rpow_le_rpow_of_exponent_le hX1 hτd
      have hNd : X ^ d ≤ ((4 * b ^ ν : ℕ) : ℝ) ^ d := by
        rw [hNr]; exact pow_le_pow_left₀ hX0.le (by linarith) d
      have hXd : 0 < X ^ d := by positivity
      have hXe : X ^ ε = X ^ (ε / 2) * X ^ (ε / 2) := by
        rw [← Real.rpow_add hX0]; ring_nf
      have hkey : Cp * X ^ (ε / 2) * (b : ℝ) ^ l < X ^ d := by
        have h1 : Cp * X ^ (ε / 2) * (b : ℝ) ^ l
            ≤ Cp * X ^ (ε / 2) * (X ^ d * (b : ℝ) ^ CP * (X ^ ε)⁻¹) :=
          mul_le_mul_of_nonneg_left hbl2 (by positivity)
        have h2 : Cp * X ^ (ε / 2) * (X ^ d * (b : ℝ) ^ CP * (X ^ ε)⁻¹)
            = X ^ d * (Cp * (b : ℝ) ^ CP) / X ^ (ε / 2) := by
          rw [hXe]; field_simp
        have h3 : X ^ d * (Cp * (b : ℝ) ^ CP) / X ^ (ε / 2) < X ^ d := by
          rw [div_lt_iff₀ (by positivity)]
          have : Cp * (b : ℝ) ^ CP < X ^ (ε / 2) := by linarith
          exact mul_lt_mul_of_pos_left this hXd
        linarith
      have hpos : (0 : ℝ) < ((4 * b ^ ν : ℕ) : ℝ) ^ d := by positivity
      rw [div_lt_div_iff₀ hpos (by positivity)]
      push_cast
      calc Cp * T ^ Kp * (H' : ℝ) ^ d * (b : ℝ) ^ l ≤ Cp * X ^ (ε / 2) * (b : ℝ) ^ l :=
            mul_le_mul_of_nonneg_right hnum hblpos.le
        _ < X ^ d := hkey
        _ ≤ _ := by rw [one_mul]; push_cast at hNd; exact hNd)
  -- identify the filter
  have hfil : ((Finset.range (4 * b ^ ν)).filter (fun n : ℕ =>
          dist1 (((P.eval (n : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l) ≤ η))
      = (Finset.range (4 * b ^ ν)).filter (fun t : ℕ =>
          dist1 (∑ i ∈ Finset.range (d + 1), (fun i => (P.coeff i : ℝ) / (b : ℝ) ^ l) i *
            (t : ℝ) ^ i - 0) ≤ η) := by
    refine Finset.filter_congr fun t _ => ?_
    have : (((P.eval (t : ℤ) : ℤ) : ℝ) / (b : ℝ) ^ l) = ∑ i ∈ Finset.range (d + 1),
        (fun i => (P.coeff i : ℝ) / (b : ℝ) ^ l) i * (t : ℝ) ^ i - 0 := by
      rw [Polynomial.eval_eq_sum_range, sub_zero]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [this]
  rw [hfil]
  rw [hNr] at hcard
  have h4X : 0 < 4 * X := by linarith
  rw [div_le_iff₀ h4X]
  -- bound the error terms
  have hH1 : (8 : ℝ) / ((H' : ℝ) + 1) ≤ 8 * X ^ (-τ) := by
    rw [Real.rpow_neg hX0.le, div_le_iff₀ (by positivity)]
    calc (8 : ℝ) = 8 * (X ^ τ)⁻¹ * X ^ τ := by field_simp
      _ ≤ 8 * (X ^ τ)⁻¹ * ((H' : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hH'lt.le (by positivity)
  have hlog : 1 + Real.log H' ≤ 2 * X ^ τ := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H' by exact_mod_cast hH'1)
    linarith
  have hT2 : T = X ^ τ * X ^ τ := by rw [hT, ← Real.rpow_add hX0]; ring_nf
  have hH2 : 2 * (1 + Real.log H') / T ≤ 4 * X ^ (-τ) := by
    rw [div_le_iff₀ (by positivity), hT2, Real.rpow_neg hX0.le]
    have : 4 * (X ^ τ)⁻¹ * (X ^ τ * X ^ τ) = 4 * X ^ τ := by field_simp
    rw [this]; linarith
  have e1 : 8 * (4 * X) / ((H' : ℝ) + 1) = 4 * X * (8 / ((H' : ℝ) + 1)) := by ring
  have e2 : 2 * (4 * X) * (1 + Real.log H') / T = 4 * X * (2 * (1 + Real.log H') / T) := by ring
  calc _ ≤ 2 * η * (4 * X) + 8 * (4 * X) / ((H' : ℝ) + 1) + 2 * (4 * X) * (1 + Real.log H') / T :=
        hcard
    _ ≤ 2 * η * (4 * X) + 4 * X * (8 * X ^ (-τ)) + 4 * X * (4 * X ^ (-τ)) := by
        rw [e1, e2]
        have := mul_le_mul_of_nonneg_left hH1 h4X.le
        have := mul_le_mul_of_nonneg_left hH2 h4X.le
        linarith
    _ = (2 * η + 12 * X ^ (-τ)) * (4 * X) := by ring

/-- the guard estimate at one scale: averaging the marked indicator over the box, moving each
copy back to `x` by stability (`hstab`), and counting with the `x`-marginal (`hmass`). -/
theorem claim_guard_main (ct : Ctx) (l : ℕ) (θ Bm Bs Bc : ℝ)
    (hmass : ∑ x ∈ range (4 * ct.Xn),
      |∑ M ∈ ct.Mset, ct.jw x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹| ≤ Bm)
    (hstab : ∀ u ∈ ct.ubox, ∀ y < ct.Y, ∑ x ∈ Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), ∑ M ∈ ct.Mset,
        |ct.Wext 1 (ct.pos x M u y) M - ct.Wext 1 x M| / ct.Z 1 /
          (4 * (ct.Xn : ℝ) * ct.Mset.card) ≤ Bs)
    (hcount : (((range (4 * ct.Xn)).filter (fun n : ℕ =>
        dist1 (((ct.P.eval (n : ℤ) : ℤ) : ℝ) / (ct.b : ℝ) ^ l) ≤ θ)).card : ℝ)
          / (4 * (ct.b : ℝ) ^ ct.ν) ≤ Bc)
    (hB : 0 ≤ Bc + Bm + Bs) :
    ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M *
        (((ct.ubox ×ˢ range ct.Y).filter (fun uy =>
          dist1 (((ct.P.eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ l) ≤ θ)).card : ℝ) /
        ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y) ≤ Bc + Bm + Bs := by
  set D : ℝ := (∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y with hD
  set mk : ℤ → ℝ := fun n =>
    if dist1 (((ct.P.eval n : ℤ) : ℝ) / (ct.b : ℝ) ^ l) ≤ θ then 1 else 0 with hmk
  have hmk01 : ∀ n, 0 ≤ mk n ∧ mk n ≤ 1 := by
    intro n; simp only [hmk]; split_ifs <;> norm_num
  set den : ℝ := 4 * (ct.Xn : ℝ) * ct.Mset.card with hden
  have hden0 : 0 ≤ den := by positivity
  have hZ0 : 0 ≤ ct.Z 1 := ct.Z_nonneg 1
  set box := ct.ubox ×ˢ range ct.Y with hbox
  set F : (Fin ct.H → ℕ) × ℕ → ℝ := fun uy =>
    ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M * mk (ct.pos x M uy.1 uy.2) with hF
  have hcardF : ∀ (x : ℕ) (M : ℕ), (((ct.ubox ×ˢ range ct.Y).filter (fun uy =>
          dist1 (((ct.P.eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ l) ≤ θ)).card : ℝ)
        = ∑ uy ∈ box, mk (ct.pos x M uy.1 uy.2) := by
    intro x M
    rw [Finset.natCast_card_filter]
  have e : ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M *
        (((ct.ubox ×ˢ range ct.Y).filter (fun uy =>
          dist1 (((ct.P.eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ l) ≤ θ)).card : ℝ) / D
      = ∑ uy ∈ box, F uy / D := by
    calc _ = ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset, ∑ uy ∈ box,
          ct.jw x M * mk (ct.pos x M uy.1 uy.2) / D := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun M _ => ?_
          rw [hcardF, mul_sum, sum_div]
      _ = ∑ x ∈ range (4 * ct.Xn), ∑ uy ∈ box, ∑ M ∈ ct.Mset,
          ct.jw x M * mk (ct.pos x M uy.1 uy.2) / D :=
          sum_congr rfl fun x _ => sum_comm
      _ = ∑ uy ∈ box, ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset,
          ct.jw x M * mk (ct.pos x M uy.1 uy.2) / D := sum_comm
      _ = _ := by
          refine sum_congr rfl fun uy _ => ?_
          simp only [hF, sum_div]
  rw [e]
  -- bound `F` on the box
  have hFb : ∀ uy ∈ box, F uy ≤ Bc + Bm + Bs := by
    rintro ⟨u, y⟩ huy
    rw [hbox, mem_product, mem_range] at huy
    obtain ⟨hu, hy⟩ := huy
    set S : ℕ → ℤ := fun M => (∑ h : Fin ct.H, ct.q h M * (u h : ℤ)) + (ct.Q : ℤ) * y with hS
    have hpos : ∀ (x : ℤ) M, ct.pos x M u y = x + S M := by
      intro x M; simp only [Ctx.pos, hS]; ring
    -- step A: move `jw` to the copy
    have hA : ∀ (x : ℕ) M, ct.jw x M * mk (ct.pos x M u y) ≤
        ct.jw ((x : ℤ) + S M) M * mk ((x : ℤ) + S M) +
          |ct.Wext 1 (ct.pos x M u y) M - ct.Wext 1 x M| / ct.Z 1 / den := by
      intro x M
      rw [hpos]
      have hj : ct.jw x M - ct.jw ((x : ℤ) + S M) M ≤
          |ct.Wext 1 ((x : ℤ) + S M) M - ct.Wext 1 x M| / ct.Z 1 / den := by
        simp only [Ctx.jw]
        rw [← hden, ← sub_div, ← sub_div]
        apply div_le_div_of_nonneg_right _ hden0
        apply div_le_div_of_nonneg_right _ hZ0
        rw [abs_sub_comm]; exact le_abs_self _
      have h0 : 0 ≤ |ct.Wext 1 ((x : ℤ) + S M) M - ct.Wext 1 x M| / ct.Z 1 / den := by
        positivity
      obtain ⟨m0, m1⟩ := hmk01 ((x : ℤ) + S M)
      have hjn := ct.jw_nonneg x M
      have hjn' := ct.jw_nonneg ((x : ℤ) + S M) M
      nlinarith
    -- step B: stability part
    have hB2 : ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset,
        |ct.Wext 1 (ct.pos x M u y) M - ct.Wext 1 x M| / ct.Z 1 / den ≤ Bs := by
      refine le_trans ?_ (hstab u hu y hy)
      have hinj : Set.InjOn (fun x : ℕ => (x : ℤ)) (range (4 * ct.Xn)) := by
        intro a _ c _ h; simpa using h
      rw [← Finset.sum_image (f := fun x : ℤ => ∑ M ∈ ct.Mset,
        |ct.Wext 1 (ct.pos x M u y) M - ct.Wext 1 x M| / ct.Z 1 / den) hinj]
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        rw [mem_image] at hn
        obtain ⟨x, hx, rfl⟩ := hn
        rw [mem_range] at hx
        rw [mem_Ico]
        constructor <;> push_cast <;> omega
      · intro _ _ _; exact sum_nonneg fun _ _ => by positivity
    -- step C: undo the shift
    set g : ℕ → ℤ → ℝ := fun M n => ct.jw n M * mk n with hg
    have hC : ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw ((x : ℤ) + S M) M * mk ((x : ℤ) + S M)
        ≤ ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M * mk x := by
      rw [sum_comm, sum_comm (s := range (4 * ct.Xn))]
      refine sum_le_sum fun M _ => ?_
      refine claim_guard_shift (4 * ct.Xn) (g M) (fun n => ?_) (fun n hn => ?_) (S M)
      · exact mul_nonneg (ct.jw_nonneg n M) (hmk01 n).1
      · simp only [hg, Ctx.jw, Ctx.Wext]
        rw [if_neg (by push_cast at hn ⊢; exact hn)]
        simp
    -- step D: the `x`-marginal
    have hNr : ((4 * ct.Xn : ℕ) : ℝ) = 4 * (ct.b : ℝ) ^ ct.ν := by
      simp [Ctx.Xn]
    have hD' : ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M * mk x ≤ Bc + Bm := by
      have h1 : ∀ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw x M * mk x ≤
          mk x * ((4 * ct.Xn : ℕ) : ℝ)⁻¹ +
            |∑ M ∈ ct.Mset, ct.jw x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹| := by
        intro x _
        rw [← sum_mul]
        obtain ⟨m0, m1⟩ := hmk01 x
        have := le_abs_self (∑ M ∈ ct.Mset, ct.jw x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹)
        have hs0 : 0 ≤ ∑ M ∈ ct.Mset, ct.jw x M := sum_nonneg fun M _ => ct.jw_nonneg x M
        have hab := abs_nonneg (∑ M ∈ ct.Mset, ct.jw x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹)
        have h3 : mk x * (∑ M ∈ ct.Mset, ct.jw x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹)
            ≤ mk x * |∑ M ∈ ct.Mset, ct.jw x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹| :=
          mul_le_mul_of_nonneg_left this m0
        have h4 := mul_le_of_le_one_left hab m1
        linarith
      refine (sum_le_sum h1).trans ?_
      rw [sum_add_distrib]
      have h2 : ∑ x ∈ range (4 * ct.Xn), mk x * ((4 * ct.Xn : ℕ) : ℝ)⁻¹ ≤ Bc := by
        rw [← sum_mul, ← div_eq_mul_inv, hNr]
        refine le_trans (le_of_eq ?_) hcount
        congr 1
        rw [Finset.natCast_card_filter]
      linarith
    calc F (u, y) ≤ ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset,
          (ct.jw ((x : ℤ) + S M) M * mk ((x : ℤ) + S M) +
            |ct.Wext 1 (ct.pos x M u y) M - ct.Wext 1 x M| / ct.Z 1 / den) :=
          sum_le_sum fun x _ => sum_le_sum fun M _ => hA x M
      _ = ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset, ct.jw ((x : ℤ) + S M) M * mk ((x : ℤ) + S M)
          + ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ ct.Mset,
            |ct.Wext 1 (ct.pos x M u y) M - ct.Wext 1 x M| / ct.Z 1 / den := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun x _ => sum_add_distrib
      _ ≤ (Bc + Bm) + Bs := add_le_add (hC.trans hD') hB2
  -- average
  have hcardbox : (box.card : ℝ) = D := by
    simp only [hbox, Ctx.ubox, card_product, Fintype.card_piFinset, card_range, hD]
    push_cast
    rfl
  have hD0 : 0 ≤ D := by rw [← hcardbox]; positivity
  calc ∑ uy ∈ box, F uy / D ≤ ∑ uy ∈ box, (Bc + Bm + Bs) / D :=
        sum_le_sum fun uy huy => div_le_div_of_nonneg_right (hFb uy huy) hD0
    _ = D * (Bc + Bm + Bs) / D := by
        rw [sum_const, nsmul_eq_mul, hcardbox, mul_div_assoc]
    _ ≤ Bc + Bm + Bs := by
        rcases hD0.lt_or_eq with h | h
        · rw [mul_div_cancel_left₀ _ h.ne']
        · rw [← h]; simpa using hB

theorem claim_guard_proof (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ c40 : ℝ, 0 < c40 ∧ ∀ c4 : ℝ, 0 < c4 →
      c4 < c40 → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
        ∀ l : ℕ, (1.79 : ℝ) * ν ≤ l →
          (l : ℝ) + (cts ν).wd ((cts ν).H - 1) ≤ P.natDegree * ν + pr.CP →
          ∑ x ∈ Finset.range (4 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset, (cts ν).jw x M *
            ((((cts ν).ubox ×ˢ Finset.range (cts ν).Y).filter (fun uy =>
              dist1 (((P.eval ((cts ν).pos x M uy.1 uy.2) : ℤ) : ℝ) / (b : ℝ) ^ l)
                ≤ ((b : ℝ) ^ ν) ^ (-c4))).card : ℝ) /
              ((∏ h : Fin (cts ν).H, ((cts ν).R h : ℝ)) * (cts ν).Y)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c))) := by
  have hms := regime_and (claim_mass b hb P hd hlead) (claim_stability b hb P hd hlead)
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨k0, hk⟩ := hms m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  set Δk : ℝ := 2 * lam P.natDegree / (m : ℝ) ^ k with hΔk
  have hΔk0 : 0 < Δk := by rw [hΔk]; unfold lam; positivity
  refine ⟨min η0 (min (1 / 2) (Δk / 10)), lt_min hη0 (lt_min (by norm_num) (by positivity)),
    fun η1 hη1 hη1' => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1 (lt_of_lt_of_le hη1' (min_le_left _ _))
  have hη1h : η1 ≤ 1 / 2 :=
    (lt_of_lt_of_le hη1' (le_trans (min_le_right _ _) (min_le_left _ _))).le
  have hη1Δ : η1 ≤ Δk / 10 :=
    (lt_of_lt_of_le hη1' (le_trans (min_le_right _ _) (min_le_right _ _))).le
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχ hχ' => ?_⟩
  obtain ⟨Gm, Gs⟩ := G χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  have hχ1 : χ ≤ 1 := (lt_of_lt_of_le hχ' (min_le_right _ _)).le
  intro ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, νm, Hm⟩ := Gm ν1 bands hbands
  obtain ⟨c2, hc2, C2, hC2, νs, Hs⟩ := Gs ν1 bands hbands
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hΔ : 0 < Dl P.natDegree pr := hΔk0
  -- the band count is bounded (as in `claim_L_growth`)
  set Hmax : ℕ := ⌈4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr⌉₊ with hHmax
  have hHb : ∀ ν, ν1 ≤ ν → CP ≤ ν → 1 ≤ ν → (bands ν).H ≤ Hmax := by
    intro ν hν hCPν hν1
    obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hbands ν hν
    have tele : ∀ n, n < (bands ν).H → ∑ h ∈ Finset.range (n + 1),
        (((bands ν).top h : ℝ) - (bands ν).bot h) = (bands ν).top n - (bands ν).bot 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
        ring
    have hsum := tele ((bands ν).H - 1) (by omega)
    rw [show (bands ν).H - 1 + 1 = (bands ν).H by omega, htop, hbot] at hsum
    have hlow : ∀ h ∈ Finset.range (bands ν).H,
        Dl P.natDegree pr * ν / 4 ≤ ((bands ν).top h : ℝ) - (bands ν).bot h :=
      fun h hh => (hlen h (Finset.mem_range.1 hh)).1
    have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
    rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
    have hCPr : (CP : ℝ) ≤ ν := by exact_mod_cast hCPν
    have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
    push_cast at hcn hA
    have key : ((bands ν).H : ℝ) * (Dl P.natDegree pr * ν) ≤ 4 * (((P.natDegree : ℝ) + 1) * ν) := by
      nlinarith
    have hle : ((bands ν).H : ℝ) ≤ 4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr := by
      rw [le_div_iff₀ hΔ]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  -- the guard margin `ε`
  set ε : ℝ := χ * χ ^ (2 * Hmax) * η1 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    have h1 : χ * χ ^ (2 * Hmax) ≤ 1 := mul_le_one₀ hχ1 (by positivity) (pow_le_one₀ hχ.le hχ1)
    calc ε ≤ 1 * η1 := mul_le_mul_of_nonneg_right h1 hη1.le
      _ ≤ 1 := by linarith
  obtain ⟨τ, hτ, νg, Hg⟩ := claim_guard_count b hb P (by omega) hlead CP ε hε0 hε1
  refine ⟨1, one_pos, fun c4 hc4 _ => ?_⟩
  set c : ℝ := min (min c4 τ) (min cm c2) with hc
  have hc0 : 0 < c := lt_min (lt_min hc4 hτ) (lt_min hcm hc2)
  refine ⟨c, hc0, 2 + 12 + Cm + C2, by positivity,
    max (max ν1 (max CP 1)) (max νg (max νm νs)), fun ν hν l hl1 hl2 => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνg : νg ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνm : νm ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνs : νs ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  -- `η_h ≤ η₁ ≤ Δ/10`, so the box coordinates are within the stability range
  have hRb : ∀ h : ℕ, (ct.R h : ℝ) ≤ X ^ (Δk / 10) := by
    intro h
    have hηh : ct.η h ≤ Δk / 10 := by
      show χ ^ (2 * h) * η1 ≤ Δk / 10
      have : χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
      nlinarith
    calc (ct.R h : ℝ) ≤ X ^ ct.η h := Nat.floor_le (Real.rpow_nonneg hX0.le _)
      _ ≤ X ^ (Δk / 10) := Real.rpow_le_rpow_of_exponent_le hX1 hηh
  have hstab : ∀ u ∈ ct.ubox, ∀ y < ct.Y, ∑ x ∈ Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), ∑ M ∈ ct.Mset,
        |ct.Wext 1 (ct.pos x M u y) M - ct.Wext 1 x M| / ct.Z 1 /
          (4 * (ct.Xn : ℝ) * ct.Mset.card) ≤ C2 * X ^ (-c2) := by
    intro u hu y hy
    rw [Ctx.ubox, Fintype.mem_piFinset] at hu
    refine Hs ν hνs (fun h _ => (u h : ℤ)) (fun _ => (y : ℤ)) (fun h _ => ?_) (fun _ => ?_)
    · have h1 : ((u h : ℤ) : ℝ) ≤ ct.R h := by
        have := Finset.mem_range.1 (hu h)
        exact_mod_cast this.le
      rw [abs_of_nonneg (by positivity)]
      exact h1.trans (hRb h)
    · have h1 : ((y : ℤ) : ℝ) ≤ ct.Y := by exact_mod_cast hy.le
      rw [abs_of_nonneg (by positivity)]
      exact h1.trans (hRb _)
  have hmass := (Hm ν hνm).2
  -- the lower edge is at distance `≥ εν` below the top
  have hwd : ε * ν ≤ ct.wd (ct.H - 1) := by
    show χ * χ ^ (2 * Hmax) * η1 * ν ≤ χ * (χ ^ (2 * ((bands ν).H - 1)) * η1) * ν
    have hH := hHb ν hν1 hνCP hνone
    have : χ ^ (2 * Hmax) ≤ χ ^ (2 * ((bands ν).H - 1)) :=
      pow_le_pow_of_le_one hχ.le hχ1 (by omega)
    have hνr : (0 : ℝ) ≤ ν := by positivity
    have := mul_le_mul_of_nonneg_left this hχ.le
    have := mul_le_mul_of_nonneg_right this hη1.le
    have := mul_le_mul_of_nonneg_right this hνr
    nlinarith
  have hl1' : (ν : ℝ) ≤ l := by
    have : (0 : ℝ) ≤ ν := by positivity
    linarith
  have hl2' : (l : ℝ) ≤ P.natDegree * ν + CP - ε * ν := by
    have : (l : ℝ) + ct.wd (ct.H - 1) ≤ P.natDegree * ν + CP := hl2
    linarith
  have hcount := Hg ν hνg l hl1' hl2' (X ^ (-c4)) (by positivity)
  have hmain := claim_guard_main ct l (X ^ (-c4)) (Cm * X ^ (-cm)) (C2 * X ^ (-c2))
    (2 * X ^ (-c4) + 12 * X ^ (-τ)) hmass hstab hcount (by positivity)
  refine le_trans hmain ?_
  have hpow : ∀ a : ℝ, c ≤ a → X ^ (-a) ≤ X ^ (-c) := fun a ha =>
    Real.rpow_le_rpow_of_exponent_le hX1 (neg_le_neg ha)
  have e1 := hpow c4 (le_trans (min_le_left _ _) (min_le_left _ _))
  have e2 := hpow τ (le_trans (min_le_left _ _) (min_le_right _ _))
  have e3 := hpow cm (le_trans (min_le_right _ _) (min_le_left _ _))
  have e4 := hpow c2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have f3 := mul_le_mul_of_nonneg_left e3 hCm
  have f4 := mul_le_mul_of_nonneg_left e4 hC2
  nlinarith

example : type_of% @claim_guard_proof = type_of% @claim_guard := rfl

end

end H4.Int
