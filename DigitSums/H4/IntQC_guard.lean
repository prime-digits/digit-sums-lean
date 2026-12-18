import Mathlib
import DigitSums.H4.IntQuadSkeleton

/-!
# Q8010b node `claimQ_guard` (INT l.111, PR l.44 with `k = 1`, degree 2)

Adapted from `IntC_claim_guard.lean`: the arc count `H4.Int.claim_guard_count` (any degree `≥ 1`)
and `H4.Int.claim_guard_shift` are reused; the averaging step is redone for the `d = 2` law
`C2.jw` (`μ = .05`).  Transfer via the skeleton claims `claimQ_mass`, `claimQ_stability`.
-/

open Finset Polynomial
open scoped Classical

namespace H4.IntQ

open H4.Int (Prm Bands lam Aex Dl lmax HaightOK CPOK BandsOK Ctx Sched cubeCarry ForBands)

noncomputable section

/-- the guard estimate at one scale: averaging the marked indicator over the box, moving each
copy back to `x` by stability (`hstab`), and counting with the `x`-marginal (`hmass`). -/
theorem guard_main (ct : Ctx) (l : ℕ) (θ Bm Bs Bc : ℝ)
    (hmass : ∑ x ∈ range (4 * ct.Xn),
      |∑ M ∈ C2.Mset ct, C2.jw ct x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹| ≤ Bm)
    (hstab : ∀ u ∈ ct.ubox, ∀ y < ct.Y, ∑ x ∈ Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), ∑ M ∈ C2.Mset ct,
        |C2.Wext ct 1 (ct.pos x M u y) M - C2.Wext ct 1 x M| / C2.Z ct 1 /
          (4 * (ct.Xn : ℝ) * (C2.Mset ct).card) ≤ Bs)
    (hcount : (((range (4 * ct.Xn)).filter (fun n : ℕ =>
        dist1 (((ct.P.eval (n : ℤ) : ℤ) : ℝ) / (ct.b : ℝ) ^ l) ≤ θ)).card : ℝ)
          / (4 * (ct.b : ℝ) ^ ct.ν) ≤ Bc)
    (hB : 0 ≤ Bc + Bm + Bs) :
    ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M *
        (((ct.ubox ×ˢ range ct.Y).filter (fun uy =>
          dist1 (((ct.P.eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ l) ≤ θ)).card : ℝ) /
        ((∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y) ≤ Bc + Bm + Bs := by
  set D : ℝ := (∏ h : Fin ct.H, (ct.R h : ℝ)) * ct.Y with hD
  set mk : ℤ → ℝ := fun n =>
    if dist1 (((ct.P.eval n : ℤ) : ℝ) / (ct.b : ℝ) ^ l) ≤ θ then 1 else 0 with hmk
  have hmk01 : ∀ n, 0 ≤ mk n ∧ mk n ≤ 1 := by
    intro n; simp only [hmk]; split_ifs <;> norm_num
  set den : ℝ := 4 * (ct.Xn : ℝ) * (C2.Mset ct).card with hden
  have hden0 : 0 ≤ den := by positivity
  have hZ0 : 0 ≤ C2.Z ct 1 := C2.Z_nonneg ct 1
  set box := ct.ubox ×ˢ range ct.Y with hbox
  set F : (Fin ct.H → ℕ) × ℕ → ℝ := fun uy =>
    ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M * mk (ct.pos x M uy.1 uy.2) with hF
  have hcardF : ∀ (x : ℕ) (M : ℕ), (((ct.ubox ×ˢ range ct.Y).filter (fun uy =>
          dist1 (((ct.P.eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ l) ≤ θ)).card : ℝ)
        = ∑ uy ∈ box, mk (ct.pos x M uy.1 uy.2) := by
    intro x M
    rw [Finset.natCast_card_filter]
  have e : ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M *
        (((ct.ubox ×ˢ range ct.Y).filter (fun uy =>
          dist1 (((ct.P.eval (ct.pos x M uy.1 uy.2) : ℤ) : ℝ) / (ct.b : ℝ) ^ l) ≤ θ)).card : ℝ) / D
      = ∑ uy ∈ box, F uy / D := by
    calc _ = ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, ∑ uy ∈ box,
          C2.jw ct x M * mk (ct.pos x M uy.1 uy.2) / D := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun M _ => ?_
          rw [hcardF, mul_sum, sum_div]
      _ = ∑ x ∈ range (4 * ct.Xn), ∑ uy ∈ box, ∑ M ∈ C2.Mset ct,
          C2.jw ct x M * mk (ct.pos x M uy.1 uy.2) / D :=
          sum_congr rfl fun x _ => sum_comm
      _ = ∑ uy ∈ box, ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ C2.Mset ct,
          C2.jw ct x M * mk (ct.pos x M uy.1 uy.2) / D := sum_comm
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
    have hA : ∀ (x : ℕ) M, C2.jw ct x M * mk (ct.pos x M u y) ≤
        C2.jw ct ((x : ℤ) + S M) M * mk ((x : ℤ) + S M) +
          |C2.Wext ct 1 (ct.pos x M u y) M - C2.Wext ct 1 x M| / C2.Z ct 1 / den := by
      intro x M
      rw [hpos]
      have hj : C2.jw ct x M - C2.jw ct ((x : ℤ) + S M) M ≤
          |C2.Wext ct 1 ((x : ℤ) + S M) M - C2.Wext ct 1 x M| / C2.Z ct 1 / den := by
        simp only [C2.jw]
        rw [← hden, ← sub_div, ← sub_div]
        apply div_le_div_of_nonneg_right _ hden0
        apply div_le_div_of_nonneg_right _ hZ0
        rw [abs_sub_comm]; exact le_abs_self _
      have h0 : 0 ≤ |C2.Wext ct 1 ((x : ℤ) + S M) M - C2.Wext ct 1 x M| / C2.Z ct 1 / den := by
        positivity
      obtain ⟨m0, m1⟩ := hmk01 ((x : ℤ) + S M)
      have hjn := C2.jw_nonneg ct x M
      have hjn' := C2.jw_nonneg ct ((x : ℤ) + S M) M
      nlinarith
    -- step B: stability part
    have hB2 : ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ C2.Mset ct,
        |C2.Wext ct 1 (ct.pos x M u y) M - C2.Wext ct 1 x M| / C2.Z ct 1 / den ≤ Bs := by
      refine le_trans ?_ (hstab u hu y hy)
      have hinj : Set.InjOn (fun x : ℕ => (x : ℤ)) (range (4 * ct.Xn)) := by
        intro a _ c _ h; simpa using h
      rw [← Finset.sum_image (f := fun x : ℤ => ∑ M ∈ C2.Mset ct,
        |C2.Wext ct 1 (ct.pos x M u y) M - C2.Wext ct 1 x M| / C2.Z ct 1 / den) hinj]
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        rw [mem_image] at hn
        obtain ⟨x, hx, rfl⟩ := hn
        rw [mem_range] at hx
        rw [mem_Ico]
        constructor <;> push_cast <;> omega
      · intro _ _ _; exact sum_nonneg fun _ _ => by positivity
    -- step C: undo the shift
    set g : ℕ → ℤ → ℝ := fun M n => C2.jw ct n M * mk n with hg
    have hC : ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct ((x : ℤ) + S M) M * mk ((x : ℤ) + S M)
        ≤ ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M * mk x := by
      rw [sum_comm, sum_comm (s := range (4 * ct.Xn))]
      refine sum_le_sum fun M _ => ?_
      refine H4.Int.claim_guard_shift (4 * ct.Xn) (g M) (fun n => ?_) (fun n hn => ?_) (S M)
      · exact mul_nonneg (C2.jw_nonneg ct n M) (hmk01 n).1
      · simp only [hg, C2.jw, C2.Wext]
        rw [if_neg (by push_cast at hn ⊢; exact hn)]
        simp
    -- step D: the `x`-marginal
    have hNr : ((4 * ct.Xn : ℕ) : ℝ) = 4 * (ct.b : ℝ) ^ ct.ν := by
      simp [Ctx.Xn]
    have hD' : ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M * mk x ≤ Bc + Bm := by
      have h1 : ∀ x ∈ range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct x M * mk x ≤
          mk x * ((4 * ct.Xn : ℕ) : ℝ)⁻¹ +
            |∑ M ∈ C2.Mset ct, C2.jw ct x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹| := by
        intro x _
        rw [← sum_mul]
        obtain ⟨m0, m1⟩ := hmk01 x
        have := le_abs_self (∑ M ∈ C2.Mset ct, C2.jw ct x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹)
        have hs0 : 0 ≤ ∑ M ∈ C2.Mset ct, C2.jw ct x M := sum_nonneg fun M _ => C2.jw_nonneg ct x M
        have hab := abs_nonneg (∑ M ∈ C2.Mset ct, C2.jw ct x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹)
        have h3 : mk x * (∑ M ∈ C2.Mset ct, C2.jw ct x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹)
            ≤ mk x * |∑ M ∈ C2.Mset ct, C2.jw ct x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹| :=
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
    calc F (u, y) ≤ ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ C2.Mset ct,
          (C2.jw ct ((x : ℤ) + S M) M * mk ((x : ℤ) + S M) +
            |C2.Wext ct 1 (ct.pos x M u y) M - C2.Wext ct 1 x M| / C2.Z ct 1 / den) :=
          sum_le_sum fun x _ => sum_le_sum fun M _ => hA x M
      _ = ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ C2.Mset ct, C2.jw ct ((x : ℤ) + S M) M * mk ((x : ℤ) + S M)
          + ∑ x ∈ range (4 * ct.Xn), ∑ M ∈ C2.Mset ct,
            |C2.Wext ct 1 (ct.pos x M u y) M - C2.Wext ct 1 x M| / C2.Z ct 1 / den := by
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


theorem claimQ_guard_of (hmq : claimQ_mass) (hsq : claimQ_stability) : claimQ_guard := by
  intro b hb P hd hlead
  have hms := regimeQ_and (hmq b hb P hd hlead) (hsq b hb P hd hlead)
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
  obtain ⟨c2, hc2, Cs, hCs, νs, Hs⟩ := Gs ν1 bands hbands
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
  obtain ⟨τ, hτ, νg, Hg⟩ := H4.Int.claim_guard_count b hb P (by omega) hlead CP ε hε0 hε1
  refine ⟨1, one_pos, fun c4 hc4 _ => ?_⟩
  set c : ℝ := min (min c4 τ) (min cm c2) with hc
  have hc0 : 0 < c := lt_min (lt_min hc4 hτ) (lt_min hcm hc2)
  refine ⟨c, hc0, 2 + 12 + Cm + Cs, by positivity,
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
  have hstab : ∀ u ∈ ct.ubox, ∀ y < ct.Y, ∑ x ∈ Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), ∑ M ∈ C2.Mset ct,
        |C2.Wext ct 1 (ct.pos x M u y) M - C2.Wext ct 1 x M| / C2.Z ct 1 /
          (4 * (ct.Xn : ℝ) * (C2.Mset ct).card) ≤ Cs * X ^ (-c2) := by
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
  have hmain := guard_main ct l (X ^ (-c4)) (Cm * X ^ (-cm)) (Cs * X ^ (-c2))
    (2 * X ^ (-c4) + 12 * X ^ (-τ)) hmass hstab hcount (by positivity)
  refine le_trans hmain ?_
  have hpow : ∀ a : ℝ, c ≤ a → X ^ (-a) ≤ X ^ (-c) := fun a ha =>
    Real.rpow_le_rpow_of_exponent_le hX1 (neg_le_neg ha)
  have e1 := hpow c4 (le_trans (min_le_left _ _) (min_le_left _ _))
  have e2 := hpow τ (le_trans (min_le_left _ _) (min_le_right _ _))
  have e3 := hpow cm (le_trans (min_le_right _ _) (min_le_left _ _))
  have e4 := hpow c2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have f3 := mul_le_mul_of_nonneg_left e3 hCm
  have f4 := mul_le_mul_of_nonneg_left e4 hCs
  nlinarith

end

end H4.IntQ
