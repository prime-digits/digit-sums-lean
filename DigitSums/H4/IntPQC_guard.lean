import Mathlib
import DigitSums.H4.IntPairQuadSkeleton
import DigitSums.H4.IntPC_guard

/-!
# Q8010b node `claimPQ_guard` (PR l.44, INT §6 ¶3 l.111; pair, `d = 2`)

Port of `IntPC_guard.lean` (pair, `d ≥ 3`) to `d = 2`. The degree-generic pieces are imported and
called by name: `H4.IntP.claimP_guard_boxcount` (averaged count on the box
`[K, 2K) × [0, 4bX)`, any `natDegree ≥ 1`: Erdős–Turán/Weyl in `x`, then in `k`, or the direct
count), `H4.IntP.claimP_guard_shiftavg` (one copy moved back to `x`), `H4.IntP.claimP_guard_top`
(upper edge `⌈d(1+t)ν⌉ + C_P` in powers). The one-scale estimate `claimPQ_guard_main` is
`claimP_guard_main` with the `Q2` law (`μ = .05`, `M ∈ C2.Mset`); the assembly takes the d = 2 pair
mass (`claimPQ_mass`) and stability (`claimPQ_stability`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntPQ

open H4.Int H4.IntP

noncomputable section

/-- the d = 2 pair guard estimate at one scale (`claimP_guard_main` with the `Q2` law). -/
theorem claimPQ_guard_main (pc : PCtx) (ii : Bool) (l : ℕ) (θ Bm Bs Bc : ℝ)
    (hmass : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN,
      |∑ M ∈ (Q2.Mset pc), Q2.jw pc x M k1 k2 - ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹| ≤ Bm)
    (hstab : ∀ u ∈ pc.base.ubox, ∀ y < pc.base.Y, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
        ∑ x ∈ Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn), ∑ M ∈ (Q2.Mset pc),
        |Q2.Wext pc 1 (pc.base.pos x M u y) M k1 k2 - Q2.Wext pc 1 x M k1 k2| / Q2.Z pc 1 /
          ((pc.xN : ℝ) * (Q2.Mset pc).card * (pc.K : ℝ) ^ 2) ≤ Bs)
    (hcount : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, (((range pc.xN).filter (fun n : ℕ =>
        dist1 ((((Pk pc.P (kOf k1 k2 ii)).eval (n : ℤ) : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ θ)).card : ℝ) *
          ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ ≤ Bc)
    (hB : 0 ≤ Bc + Bm + Bs) :
    ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ M ∈ (Q2.Mset pc), Q2.jw pc x M k1 k2 *
      (((pc.base.ubox ×ˢ range pc.base.Y).filter (fun uy =>
        dist1 ((((Pk pc.P (kOf k1 k2 ii)).eval (pc.base.pos x M uy.1 uy.2) : ℤ) : ℝ) /
          (pc.b : ℝ) ^ l) ≤ θ)).card : ℝ) /
      ((∏ h : Fin pc.H, (pc.base.R h : ℝ)) * pc.base.Y) ≤ Bc + Bm + Bs := by
  set D : ℝ := (∏ h : Fin pc.H, (pc.base.R h : ℝ)) * pc.base.Y with hD
  set mk : ℕ → ℤ → ℝ := fun k n =>
    if dist1 ((((Pk pc.P k).eval n : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ θ then 1 else 0 with hmk
  have hmk01 : ∀ k n, 0 ≤ mk k n ∧ mk k n ≤ 1 := by
    intro k n; simp only [hmk]; split_ifs <;> norm_num
  set den : ℝ := (pc.xN : ℝ) * (Q2.Mset pc).card * (pc.K : ℝ) ^ 2 with hden
  have hden0 : 0 ≤ den := by positivity
  have hZ0 : 0 ≤ Q2.Z pc 1 := Q2.Z_nonneg pc 1
  set κ : ℝ := ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ with hκ
  set box := pc.base.ubox ×ˢ range pc.base.Y with hbox
  set F : (Fin pc.base.H → ℕ) × ℕ → ℝ := fun uy =>
    ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ M ∈ (Q2.Mset pc),
      Q2.jw pc x M k1 k2 * mk (kOf k1 k2 ii) (pc.base.pos x M uy.1 uy.2) with hF
  have hcardF : ∀ (k1 k2 x M : ℕ), (((pc.base.ubox ×ˢ range pc.base.Y).filter (fun uy =>
        dist1 ((((Pk pc.P (kOf k1 k2 ii)).eval (pc.base.pos x M uy.1 uy.2) : ℤ) : ℝ) /
          (pc.b : ℝ) ^ l) ≤ θ)).card : ℝ)
      = ∑ uy ∈ box, mk (kOf k1 k2 ii) (pc.base.pos x M uy.1 uy.2) := by
    intro k1 k2 x M
    rw [Finset.natCast_card_filter]
  have e : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ M ∈ (Q2.Mset pc),
      Q2.jw pc x M k1 k2 * (((pc.base.ubox ×ˢ range pc.base.Y).filter (fun uy =>
        dist1 ((((Pk pc.P (kOf k1 k2 ii)).eval (pc.base.pos x M uy.1 uy.2) : ℤ) : ℝ) /
          (pc.b : ℝ) ^ l) ≤ θ)).card : ℝ) / D
      = ∑ uy ∈ box, F uy / D := by
    calc _ = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ M ∈ (Q2.Mset pc), ∑ uy ∈ box,
          Q2.jw pc x M k1 k2 * mk (kOf k1 k2 ii) (pc.base.pos x M uy.1 uy.2) / D := by
          refine sum_congr rfl fun k1 _ => sum_congr rfl fun k2 _ =>
            sum_congr rfl fun x _ => sum_congr rfl fun M _ => ?_
          rw [hcardF, mul_sum, sum_div]
      _ = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ uy ∈ box, ∑ M ∈ (Q2.Mset pc),
          Q2.jw pc x M k1 k2 * mk (kOf k1 k2 ii) (pc.base.pos x M uy.1 uy.2) / D :=
          sum_congr rfl fun k1 _ => sum_congr rfl fun k2 _ => sum_congr rfl fun x _ => sum_comm
      _ = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ uy ∈ box, ∑ x ∈ range pc.xN, ∑ M ∈ (Q2.Mset pc),
          Q2.jw pc x M k1 k2 * mk (kOf k1 k2 ii) (pc.base.pos x M uy.1 uy.2) / D :=
          sum_congr rfl fun k1 _ => sum_congr rfl fun k2 _ => sum_comm
      _ = ∑ k1 ∈ pc.kbox, ∑ uy ∈ box, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ M ∈ (Q2.Mset pc),
          Q2.jw pc x M k1 k2 * mk (kOf k1 k2 ii) (pc.base.pos x M uy.1 uy.2) / D :=
          sum_congr rfl fun k1 _ => sum_comm
      _ = ∑ uy ∈ box, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ M ∈ (Q2.Mset pc),
          Q2.jw pc x M k1 k2 * mk (kOf k1 k2 ii) (pc.base.pos x M uy.1 uy.2) / D := sum_comm
      _ = _ := by
          refine sum_congr rfl fun uy _ => ?_
          simp only [hF, sum_div]
  rw [e]
  have hFb : ∀ uy ∈ box, F uy ≤ Bc + Bm + Bs := by
    rintro ⟨u, y⟩ huy
    rw [hbox, mem_product, mem_range] at huy
    obtain ⟨hu, hy⟩ := huy
    set S : ℕ → ℤ := fun M => (∑ h : Fin pc.base.H, pc.base.q h M * (u h : ℤ)) +
      (pc.base.Q : ℤ) * y with hS
    have hpos : ∀ (x : ℤ) M, pc.base.pos x M u y = x + S M := by
      intro x M; simp only [Ctx.pos, hS]; ring
    have hper : ∀ k1 k2, ∑ x ∈ range pc.xN, ∑ M ∈ (Q2.Mset pc),
        Q2.jw pc x M k1 k2 * mk (kOf k1 k2 ii) (pc.base.pos x M u y) ≤
        ∑ x ∈ range pc.xN, ∑ M ∈ (Q2.Mset pc),
          |Q2.Wext pc 1 (pc.base.pos x M u y) M k1 k2 - Q2.Wext pc 1 x M k1 k2| / Q2.Z pc 1 / den +
        (∑ x ∈ range pc.xN, mk (kOf k1 k2 ii) x * κ +
          ∑ x ∈ range pc.xN, |∑ M ∈ (Q2.Mset pc), Q2.jw pc x M k1 k2 - κ|) := by
      intro k1 k2
      have h := H4.IntP.claimP_guard_shiftavg pc.xN (Q2.Mset pc) (fun x M => Q2.jw pc x M k1 k2)
        (mk (kOf k1 k2 ii)) S κ (fun x M => Q2.jw_nonneg pc x M k1 k2)
        (fun x hx M => by
          simp only [Q2.jw, Q2.Wext]
          rw [if_neg (by exact hx)]
          simp)
        (hmk01 _)
      simp only [hpos]
      refine h.trans (le_of_eq ?_)
      congr 1
      refine sum_congr rfl fun x _ => sum_congr rfl fun M _ => ?_
      simp only [Q2.jw]
      rw [← hden, ← sub_div, ← sub_div, abs_div, abs_div, abs_of_nonneg hZ0,
        abs_of_nonneg hden0]
    -- stability part
    have hB2 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ M ∈ (Q2.Mset pc),
        |Q2.Wext pc 1 (pc.base.pos x M u y) M k1 k2 - Q2.Wext pc 1 x M k1 k2| / Q2.Z pc 1 / den ≤ Bs := by
      refine le_trans ?_ (hstab u hu y hy)
      refine sum_le_sum fun k1 _ => sum_le_sum fun k2 _ => ?_
      have hinj : Set.InjOn (fun x : ℕ => (x : ℤ)) (range pc.xN) := by
        intro a _ c _ h; simpa using h
      rw [← Finset.sum_image (f := fun x : ℤ => ∑ M ∈ (Q2.Mset pc),
        |Q2.Wext pc 1 (pc.base.pos x M u y) M k1 k2 - Q2.Wext pc 1 x M k1 k2| / Q2.Z pc 1 / den) hinj]
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        rw [mem_image] at hn
        obtain ⟨x, hx, rfl⟩ := hn
        rw [mem_range] at hx
        rw [mem_Ico]
        constructor <;> push_cast <;> omega
      · intro _ _ _; exact sum_nonneg fun _ _ => by positivity
    have hcnt : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, mk (kOf k1 k2 ii) x * κ
        ≤ Bc := by
      refine le_trans (le_of_eq ?_) hcount
      refine sum_congr rfl fun k1 _ => sum_congr rfl fun k2 _ => ?_
      rw [← sum_mul, Finset.natCast_card_filter]
    calc F (u, y) ≤ ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
          (∑ x ∈ range pc.xN, ∑ M ∈ (Q2.Mset pc),
            |Q2.Wext pc 1 (pc.base.pos x M u y) M k1 k2 - Q2.Wext pc 1 x M k1 k2| / Q2.Z pc 1 / den +
          (∑ x ∈ range pc.xN, mk (kOf k1 k2 ii) x * κ +
            ∑ x ∈ range pc.xN, |∑ M ∈ (Q2.Mset pc), Q2.jw pc x M k1 k2 - κ|)) :=
          sum_le_sum fun k1 _ => sum_le_sum fun k2 _ => hper k1 k2
      _ = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, ∑ M ∈ (Q2.Mset pc),
            |Q2.Wext pc 1 (pc.base.pos x M u y) M k1 k2 - Q2.Wext pc 1 x M k1 k2| / Q2.Z pc 1 / den +
          (∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN, mk (kOf k1 k2 ii) x * κ +
            ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ range pc.xN,
              |∑ M ∈ (Q2.Mset pc), Q2.jw pc x M k1 k2 - κ|) := by
          simp only [sum_add_distrib]
      _ ≤ Bs + (Bc + Bm) := add_le_add hB2 (add_le_add hcnt hmass)
      _ = Bc + Bm + Bs := by ring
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

set_option maxHeartbeats 4000000 in
theorem claimPQ_guard_of (h_mass : claimPQ_mass) (h_stability : claimPQ_stability) :
    claimPQ_guard := by
  intro b hb P hd hlead γ hγ D u hu
  have hms := pregimeQ_and (h_mass b hb P hd hlead γ hγ D u hu)
    (h_stability b hb P hd hlead γ hγ D u hu)
  intro m E hE a0 c0 l' ha hc0 CP hCP
  obtain ⟨k0, hk⟩ := hms m E hE a0 c0 l' ha hc0 CP hCP
  refine ⟨k0, fun k hk1 hk2 => ?_⟩
  obtain ⟨η0, hη0, H⟩ := hk k hk1 hk2
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  set Δk : ℝ := 2 * lam P.natDegree / (m : ℝ) ^ k with hΔk
  have hΔk0 : 0 < Δk := by rw [hΔk]; unfold lam; positivity
  refine ⟨min η0 (min (1 / 2) (Δk / 10)), lt_min hη0 (lt_min (by norm_num) (by positivity)),
    fun η1 hη1 hη1' => ?_⟩
  obtain ⟨χ0, hχ0, G⟩ := H η1 hη1 (lt_of_lt_of_le hη1' (min_le_left _ _))
  have hη1Δ : η1 ≤ Δk / 10 :=
    (lt_of_lt_of_le hη1' (le_trans (min_le_right _ _) (min_le_right _ _))).le
  refine ⟨min χ0 1, lt_min hχ0 one_pos, fun χ hχ hχ' => ?_⟩
  obtain ⟨Gm, Gs⟩ := G χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  have hχ1 : χ ≤ 1 := (lt_of_lt_of_le hχ' (min_le_right _ _)).le
  intro ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, νm, Hm⟩ := Gm ν1 bands hbands
  obtain ⟨c2, hc2, C2, hC2, νs, Hs⟩ := Gs ν1 bands hbands
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  have hDl : ∀ ν K, Dl P.natDegree (pp.at b ν K) = Δk := fun ν K => rfl
  -- the band count is bounded (as in `claim_L_growth_P`)
  set Hmax : ℕ := ⌈4 * (3 * (P.natDegree : ℝ) + 2) / Δk⌉₊ with hHmax
  have hHb : ∀ ν, ν1 ≤ ν → CP + 1 ≤ ν → ∀ K, Kok b u ν K → (bands ν K).H ≤ Hmax := by
    intro ν hν hCPν K hK
    obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hbands ν hν K hK
    rw [hDl] at hlen
    have tele : ∀ n, n < (bands ν K).H → ∑ h ∈ Finset.range (n + 1),
        (((bands ν K).top h : ℝ) - (bands ν K).bot h) = (bands ν K).top n - (bands ν K).bot 0 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
        ring
    have hsum := tele ((bands ν K).H - 1) (by omega)
    rw [show (bands ν K).H - 1 + 1 = (bands ν K).H by omega, htop, hbot] at hsum
    have hlow : ∀ h ∈ Finset.range (bands ν K).H,
        Δk * ν / 4 ≤ ((bands ν K).top h : ℝ) - (bands ν K).bot h :=
      fun h hh => (hlen h (Finset.mem_range.1 hh)).1
    have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
    rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast (by omega : 1 ≤ ν)
    have hCPr : (CP : ℝ) + 1 ≤ ν := by exact_mod_cast hCPν
    obtain ⟨ht0, ht2⟩ := tv_bounds hb (by omega) (Kok_one_le hb hu hK) hK.2
    have hceil : ((⌈(P.natDegree : ℝ) * (1 + tv b ν K) * ν⌉₊ : ℕ) : ℝ)
        ≤ (P.natDegree : ℝ) * (1 + tv b ν K) * ν + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have htv : (P.natDegree : ℝ) * (1 + tv b ν K) * ν ≤ 3 * (P.natDegree : ℝ) * ν := by
      have : (1 + tv b ν K) ≤ 3 := by linarith
      have h0 : (0 : ℝ) ≤ P.natDegree * ν := by positivity
      nlinarith
    have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
    unfold topP at hcn
    push_cast at hcn hA hceil
    have hCPe : (((pp.at b ν K).CP : ℕ) : ℝ) = CP := rfl
    rw [hCPe] at hcn
    have key : ((bands ν K).H : ℝ) * (Δk * ν) ≤ 4 * ((3 * (P.natDegree : ℝ) + 2) * ν) := by
      nlinarith
    have hle : ((bands ν K).H : ℝ) ≤ 4 * (3 * (P.natDegree : ℝ) + 2) / Δk := by
      rw [le_div_iff₀ hΔk0]
      have hν0 : (0 : ℝ) < ν := by linarith
      nlinarith
    exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))
  -- the guard margin `ε`
  set ε : ℝ := χ * χ ^ (2 * Hmax) * η1 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨τ, hτ, Cg, hCg, νg, Hg⟩ :=
    H4.IntP.claimP_guard_boxcount b hb P (by omega) hlead (CP + 1) ε hε0 u hu
  refine ⟨1, one_pos, fun c4 hc4 _ => ?_⟩
  set c : ℝ := min (min c4 τ) (min cm c2) with hc
  have hc0' : 0 < c := lt_min (lt_min hc4 hτ) (lt_min hcm hc2)
  refine ⟨c, hc0', 2 + Cg + Cm + C2, by positivity,
    max (max ν1 (CP + 1)) (max νg (max νm νs)), fun ν hν K hK ii l hl1 hl2 => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP + 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνg : νg ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνm : νm ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hνs : νs ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  -- box coordinates within the stability range
  have hRb : ∀ h : ℕ, (pc.base.R h : ℝ) ≤ X ^ (Δk / 10) := by
    intro h
    have hηh : pc.base.η h ≤ Δk / 10 := by
      show χ ^ (2 * h) * η1 ≤ Δk / 10
      have : χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
      nlinarith
    calc (pc.base.R h : ℝ) ≤ X ^ pc.base.η h := Nat.floor_le (Real.rpow_nonneg hX0.le _)
      _ ≤ X ^ (Δk / 10) := Real.rpow_le_rpow_of_exponent_le hX1 hηh
  have hstab : ∀ uu ∈ pc.base.ubox, ∀ y < pc.base.Y, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      ∑ x ∈ Ico (-(pc.Xn : ℤ)) (pc.xN + pc.Xn), ∑ M ∈ (Q2.Mset pc),
      |Q2.Wext pc 1 (pc.base.pos x M uu y) M k1 k2 - Q2.Wext pc 1 x M k1 k2| / Q2.Z pc 1 /
        ((pc.xN : ℝ) * (Q2.Mset pc).card * (pc.K : ℝ) ^ 2) ≤ C2 * X ^ (-c2) := by
    intro uu huu y hy
    rw [Ctx.ubox, Fintype.mem_piFinset] at huu
    refine Hs ν hνs K hK (fun h _ _ _ => (uu h : ℤ)) (fun _ _ _ => (y : ℤ))
      (fun h _ _ _ => ?_) (fun _ _ _ => ?_)
    · have h1 : ((uu h : ℤ) : ℝ) ≤ pc.base.R h := by
        have := Finset.mem_range.1 (huu h)
        exact_mod_cast this.le
      rw [abs_of_nonneg (by positivity)]
      exact h1.trans (hRb h)
    · have h1 : ((y : ℤ) : ℝ) ≤ pc.base.Y := by exact_mod_cast hy.le
      rw [abs_of_nonneg (by positivity)]
      exact h1.trans (hRb _)
  have hmass := (Hm ν hνm K hK).2
  -- the lower edge is at distance `≥ εν` below the top
  have hHν : (bands ν K).H ≤ Hmax := hHb ν hν1 hνCP K hK
  have hwd : ε * ν ≤ pc.base.wd (pc.H - 1) := by
    show χ * χ ^ (2 * Hmax) * η1 * ν ≤ χ * (χ ^ (2 * ((bands ν K).H - 1)) * η1) * ν
    have : χ ^ (2 * Hmax) ≤ χ ^ (2 * ((bands ν K).H - 1)) :=
      pow_le_pow_of_le_one hχ.le hχ1 (by omega)
    have hνr : (0 : ℝ) ≤ ν := by positivity
    have := mul_le_mul_of_nonneg_left this hχ.le
    have := mul_le_mul_of_nonneg_right this hη1.le
    have := mul_le_mul_of_nonneg_right this hνr
    nlinarith
  have hl1' : (ν : ℝ) ≤ l := by
    have : (0 : ℝ) ≤ ν := by positivity
    linarith
  obtain ⟨ht0, -⟩ := tv_bounds hb (by omega) hK1 hK.2
  have htop := H4.IntP.claimP_guard_top b ν K l CP P.natDegree hb (by omega) hK1 ε ht0 (by
    have h2 : (l : ℝ) + pc.base.wd (pc.H - 1) ≤ pc.top := hl2
    have h3 : (pc.top : ℝ) = (⌈(P.natDegree : ℝ) * (1 + tv b ν K) * ν⌉₊ : ℝ) + CP := by
      show ((topP P.natDegree ν (tv b ν K) CP : ℕ) : ℝ) = _
      unfold topP; push_cast; ring
    linarith)
  have hθ0 : (0 : ℝ) ≤ X ^ (-c4) := by positivity
  have hbox := Hg ν hνg K hK.1 l hl1' (by
    have : (b : ℝ) ^ (CP + 1) * ((b : ℝ) ^ ν) ^ P.natDegree * (K : ℝ) ^ P.natDegree =
      (b : ℝ) ^ (CP + 1) * ((b : ℝ) ^ ν) ^ P.natDegree * (K : ℝ) ^ P.natDegree := rfl
    exact htop) (X ^ (-c4)) hθ0
  have hkc : pc.kbox.card = K := by
    show (Finset.Ico K (2 * K)).card = K
    simp; omega
  have hred : ∀ f : ℕ → ℝ, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, f (kOf k1 k2 ii) =
      K * ∑ k ∈ pc.kbox, f k := by
    intro f
    cases ii
    · simp only [kOf, Bool.false_eq_true, if_false, Finset.sum_const, hkc, nsmul_eq_mul]
      rw [Finset.mul_sum]
    · simp only [kOf, if_true]
      rw [Finset.sum_const, hkc, nsmul_eq_mul]
  have hxN : (pc.xN : ℝ) = 4 * b * X := by
    show ((4 * b * b ^ ν : ℕ) : ℝ) = _
    push_cast; rfl
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK1
  have hcount : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, (((range pc.xN).filter (fun n : ℕ =>
      dist1 ((((Pk pc.P (kOf k1 k2 ii)).eval (n : ℤ) : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ X ^ (-c4))).card : ℝ) *
        ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹ ≤ 2 * X ^ (-c4) + Cg * X ^ (-τ) := by
    rw [hred (fun k => (((range pc.xN).filter (fun n : ℕ =>
      dist1 ((((Pk pc.P k).eval (n : ℤ) : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ X ^ (-c4))).card : ℝ) *
        ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)⁻¹), ← Finset.sum_mul]
    have hb' : ∑ k ∈ pc.kbox, (((range pc.xN).filter (fun n : ℕ =>
      dist1 ((((Pk pc.P k).eval (n : ℤ) : ℤ) : ℝ) / (pc.b : ℝ) ^ l) ≤ X ^ (-c4))).card : ℝ)
        ≤ K * (4 * b * X) * (2 * X ^ (-c4) + Cg * X ^ (-τ)) := hbox
    have hKK : (pc.K : ℝ) = K := rfl
    have key : ∀ S A : ℝ, S ≤ K * (4 * b * X) * A →
        (K : ℝ) * (S * ((4 * b * X) * (K : ℝ) ^ 2)⁻¹) ≤ A := by
      intro S A h
      have hN : (0 : ℝ) < 4 * b * X := by positivity
      have e : (K : ℝ) * (S * ((4 * b * X) * (K : ℝ) ^ 2)⁻¹) = S / ((4 * b * X) * K) := by
        field_simp
      rw [e, div_le_iff₀ (by positivity)]
      calc S ≤ K * (4 * b * X) * A := h
        _ = A * ((4 * b * X) * K) := by ring
    rw [hxN, hKK]
    exact key _ _ hb'
  have hmain := claimPQ_guard_main pc ii l (X ^ (-c4)) (Cm * X ^ (-cm)) (C2 * X ^ (-c2))
    (2 * X ^ (-c4) + Cg * X ^ (-τ)) hmass hstab hcount (by positivity)
  refine le_trans hmain ?_
  have hpow : ∀ a : ℝ, c ≤ a → X ^ (-a) ≤ X ^ (-c) := fun a ha =>
    Real.rpow_le_rpow_of_exponent_le hX1 (neg_le_neg ha)
  have e1 := hpow c4 (le_trans (min_le_left _ _) (min_le_left _ _))
  have e2 := hpow τ (le_trans (min_le_left _ _) (min_le_right _ _))
  have e3 := hpow cm (le_trans (min_le_right _ _) (min_le_left _ _))
  have e4 := hpow c2 (le_trans (min_le_right _ _) (min_le_right _ _))
  have f2 := mul_le_mul_of_nonneg_left e2 hCg
  have f3 := mul_le_mul_of_nonneg_left e3 hCm
  have f4 := mul_le_mul_of_nonneg_left e4 hC2
  nlinarith

end

end H4.IntPQ
