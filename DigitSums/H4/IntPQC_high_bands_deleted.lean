import Mathlib
import DigitSums.H4.IntPairQuadSkeleton
import DigitSums.H4.IntPC_high_bands_deleted

/-!
# `claimPQ_high_bands_deleted` (PR l.46–48, INT §6 for the pair, `d = 2`)

Adapted from `IntPC_high_bands_deleted.lean` (`H4.IntP.claimP_high_bands_deleted_*`, pair,
`d ≥ 3`).  The whole fixed-pair INT §6 machinery there (structure
`claimP_high_bands_deleted_Q`: an INT `Ctx` plus the two label polynomials, the `(x, M)` weight
`wt`, the upper edge `tp` and the step labels) is reused BY NAME.  Its only dependence on the
polynomial of the underlying `Ctx` is through `Ctx.Mset` (`μ = mu d`) and `Ctx.Δ` (`Dl d`).
We therefore instantiate it with the context `claimPQ_high_bands_deleted_b3 pc` = `pc.base` with
the polynomial replaced by `X³`: then `Ctx.Mset = Q2.Mset pc` (`mu 3 = .05 = muQ`), all
`P`-free objects (`R, G, Y, q, Q, ubox, tbox, zc, pos, wd, A`) are those of `pc.base`, the label
polynomials are the true `P(k_i x)` (`d = 2`), and `Δ` becomes `Dl 3 ≤ Dl 2` (only used as an
upper bound in the Cauchy-step hypothesis, where a smaller `Δ` is a weaker requirement, and in the
smallness condition `R + N G ≤ X^{Δ/20}`, secured by taking `η₁ ≤ Dl 3 / 80`).

The pair-context lemmas (`range`, `model_eq`, `term_eq`, `scale`, `Hbound`, `params`, assembly)
are copied with `PRegime ↦ PRegimeQ`, `pc.jw/model/term/base.Mset ↦ Q2.*`, `3 ≤ d ↦ d = 2`.

Result: `claimPQ_high_bands_deleted_of (h_mass : claimPQ_mass) (h_guard : claimPQ_guard)
(h_cauchy_step : claimPQ_cauchy_step) : claimPQ_high_bands_deleted`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace H4.IntPQ

open H4.Int H4.IntP

noncomputable section

/-! ## The auxiliary context -/

/-- `pc.base` with the polynomial replaced by `X³` (so that `Ctx.Mset` is the `μ = .05` set). -/
def claimPQ_high_bands_deleted_b3 (pc : PCtx) : Ctx := ⟨pc.b, (X : ℤ[X]) ^ 3, pc.pr, pc.ν, pc.bd⟩

theorem claimPQ_high_bands_deleted_b3_d (pc : PCtx) : (claimPQ_high_bands_deleted_b3 pc).d = 3 := by
  show ((X : ℤ[X]) ^ 3).natDegree = 3
  exact Polynomial.natDegree_X_pow 3

theorem claimPQ_high_bands_deleted_b3_Mset (pc : PCtx) :
    (claimPQ_high_bands_deleted_b3 pc).Mset = Q2.Mset pc := by
  have hmu : mu (claimPQ_high_bands_deleted_b3 pc).d = H4.IntQ.muQ := by
    rw [claimPQ_high_bands_deleted_b3_d]; unfold mu H4.IntQ.muQ; simp
  unfold Ctx.Mset
  rw [hmu]
  rfl

theorem claimPQ_high_bands_deleted_b3_Δ (pc : PCtx) :
    (claimPQ_high_bands_deleted_b3 pc).Δ = Dl 3 pc.pr := by
  unfold Ctx.Δ; rw [claimPQ_high_bands_deleted_b3_d]; rfl

/-- the fixed-pair context of `(k₁, k₂)` at the scale `pc` (d = 2). -/
abbrev claimPQ_high_bands_deleted_mkQ (pc : PCtx) (k1 k2 : ℕ) (lb : ℕ → Bool) :
    claimP_high_bands_deleted_Q :=
  { toCtx := claimPQ_high_bands_deleted_b3 pc, Pl := fun i => Pk pc.P (kOf k1 k2 i),
    wt := fun x M => Q2.jw pc x M k1 k2, tp := pc.top, lb := lb }

local notation "QP[" pc "," k1 "," k2 "," s "]" =>
  claimPQ_high_bands_deleted_mkQ pc k1 k2 (claimP_high_bands_deleted_lbOf s)

theorem claimPQ_high_bands_deleted_Mset_eq (pc : PCtx) (k1 k2 : ℕ) (lb : ℕ → Bool) :
    (claimPQ_high_bands_deleted_mkQ pc k1 k2 lb).Mset = Q2.Mset pc :=
  claimPQ_high_bands_deleted_b3_Mset pc

/-- the schedule of IntPC, transported to the auxiliary context. -/
theorem claimPQ_high_bands_deleted_INT_eq (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (k1 k2 : ℕ)
    (h : claimP_high_bands_deleted_INT
      (claimP_high_bands_deleted_mkQ pc k1 k2 (claimP_high_bands_deleted_lbOf s)) s.toSched) :
    claimP_high_bands_deleted_INT (QP[pc, k1, k2, s]) s.toSched := h

/-- the mass at one pair. -/
theorem claimPQ_high_bands_deleted_mass_eq (pc : PCtx) (k1 k2 : ℕ) (lb : ℕ → Bool) :
    claimP_high_bands_deleted_mass (claimPQ_high_bands_deleted_mkQ pc k1 k2 lb) =
      ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 := by
  unfold claimP_high_bands_deleted_mass
  rw [claimPQ_high_bands_deleted_Mset_eq]
  rfl

theorem claimPQ_high_bands_deleted_Hbound (P : ℤ[X]) (hd : 1 ≤ P.natDegree) (pr : Prm)
    (hm : 1 ≤ pr.m) (ν : ℕ) (sv : ℝ) (hs0 : 0 ≤ sv) (hs2 : sv ≤ 2) (bd : Bands)
    (hB : BandsOKP P pr ν sv bd) (hCPν : pr.CP ≤ ν) (hν1 : 1 ≤ ν) :
    bd.H ≤ ⌈4 * (3 * (P.natDegree : ℝ) + 3) / Dl P.natDegree pr⌉₊ := by
  have hd0 : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  have hm1 : (1 : ℝ) ≤ pr.m := by exact_mod_cast hm
  have hΔ : 0 < Dl P.natDegree pr := by unfold Dl lam; positivity
  obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hB
  have tele : ∀ n, n < bd.H → ∑ h ∈ Finset.range (n + 1),
      ((bd.top h : ℝ) - bd.bot h) = bd.top n - bd.bot 0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
      ring
  have hsum := tele (bd.H - 1) (by omega)
  rw [show bd.H - 1 + 1 = bd.H by omega, htop, hbot] at hsum
  have hlow : ∀ h ∈ Finset.range bd.H,
      Dl P.natDegree pr * ν / 4 ≤ (bd.top h : ℝ) - bd.bot h :=
    fun h hh => (hlen h (Finset.mem_range.1 hh)).1
  have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
  rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
  have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
  have hCPr : (pr.CP : ℝ) ≤ ν := by exact_mod_cast hCPν
  have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
  have htp : ((topP P.natDegree ν sv pr.CP : ℕ) : ℝ) ≤ (3 * (P.natDegree : ℝ) + 3) * ν := by
    unfold topP
    push_cast
    have h1 : (⌈(P.natDegree : ℝ) * (1 + sv) * ν⌉₊ : ℝ) < (P.natDegree : ℝ) * (1 + sv) * ν + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (P.natDegree : ℝ) * (1 + sv) * ν ≤ (P.natDegree : ℝ) * 3 * ν := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hd0.le; linarith
    nlinarith
  push_cast at hcn hA
  have key : (bd.H : ℝ) * (Dl P.natDegree pr * ν) ≤ 4 * ((3 * (P.natDegree : ℝ) + 3) * ν) := by
    nlinarith
  have hle : (bd.H : ℝ) ≤ 4 * (3 * (P.natDegree : ℝ) + 3) / Dl P.natDegree pr := by
    rw [le_div_iff₀ hΔ]
    have hν0 : (0 : ℝ) < ν := by linarith
    nlinarith
  exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))

set_option maxHeartbeats 1000000 in
/-- the copies of every sample lie where `0 ≤ P(k_i n) < b^{⌈d(1+t)ν⌉ + C_P}` (`x ∈ [X, 2bX)`, all
shifts `O(X^{.91})`, `k_i < 2K = 2X^t`; `C_P` from `CPOKP`). -/
theorem claimPQ_high_bands_deleted_range (pc : PCtx) (hb : 2 ≤ pc.b)
    (Hmax Nmax : ℕ) (hH : pc.H ≤ Hmax) (hE : HaightOK pc.P.natDegree pc.pr.m pc.pr.E)
    (ha1 : lam pc.P.natDegree ≤ pc.pr.a0) (ha2 : pc.pr.a0 ≤ 2 * lam pc.P.natDegree)
    (hB : BandsOKP pc.P pc.pr pc.ν pc.t pc.bd)
    (hη1 : 0 < pc.pr.η1) (hη1' : pc.pr.η1 ≤ 1 / 100) (hχ : 0 < pc.pr.χ) (hχ1 : pc.pr.χ ≤ 1)
    (hd : pc.P.natDegree = 2)
    (hCP : CPOKP pc.b pc.P pc.pr.CP) (r0 : ℝ) (hr0 : ∀ n : ℤ, r0 ≤ n → 0 ≤ pc.P.eval n)
    (hνa : 2 * (2 * (Hmax : ℝ) + 2 * Nmax + 1) ≤ ((pc.b : ℝ) ^ pc.ν) ^ (0.09 : ℝ))
    (hνr : 2 * |r0| ≤ (pc.b : ℝ) ^ pc.ν) (hK1 : 1 ≤ pc.K) (hKX : pc.K ≤ pc.b ^ (pc.ν + 1))
    (hν1 : 1 ≤ pc.ν) {N : ℕ} (hN : N ≤ Nmax) (s : Sched pc.base.H N) (k1 k2 : ℕ)
    (hk1 : k1 ∈ pc.kbox) (hk2 : k2 ∈ pc.kbox) :
    ∀ x ∈ Finset.Ico (pc.Xn : ℤ) (2 * pc.b * pc.Xn), ∀ M ∈ Q2.Mset pc, ∀ u ∈ pc.base.ubox,
      ∀ t ∈ pc.base.tbox s, ∀ t' ∈ pc.base.tbox s, ∀ ω : Fin N → Bool, ∀ y < pc.base.Y,
      ∀ i : Bool,
        0 ≤ (Pk pc.P (kOf k1 k2 i)).eval (pc.base.zc s x M u t t' ω + (pc.base.Q : ℤ) * y) ∧
        (Pk pc.P (kOf k1 k2 i)).eval (pc.base.zc s x M u t t' ω + (pc.base.Q : ℤ) * y)
          < (pc.b : ℤ) ^ pc.top := by
  set b := pc.b with hbdef
  set ν := pc.ν with hνdef
  set d := pc.P.natDegree with hdd
  set η1 := pc.pr.η1 with hη1def
  set χ := pc.pr.χ with hχdef
  intro x hx M hM u hu t ht t' ht' ω y hy i
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  -- exponents
  have hlam : lam d ≤ 1 / 2000 := by
    show 1 / (1000 * (d : ℝ)) ≤ 1 / 2000
    rw [hd]; norm_num
  have hlam0 : 0 ≤ lam d := by unfold lam; positivity
  have hmu : H4.IntQ.muQ ≤ 1 / 20 := by unfold H4.IntQ.muQ; norm_num
  have hmu0 : 0 ≤ H4.IntQ.muQ := by unfold H4.IntQ.muQ; norm_num
  set e1 : ℝ := 3 * lam d + H4.IntQ.muQ with he1
  have he1le : e1 + η1 ≤ 0.91 := by rw [he1]; linarith
  have he2le : (0.9 : ℝ) + η1 ≤ 0.91 := by linarith
  set K : ℝ := 2 * (Hmax : ℝ) + 2 * Nmax + 1 with hK
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hXr : pc.base.Xr = X := rfl
  have hq : ∀ h : Fin pc.base.H, (pc.base.q h M : ℝ) ≤ 2 * X ^ e1 := by
    intro h
    have ha := claimP_high_bands_deleted_a_le pc.P pc.pr ν pc.bd hE ha1 ha2 pc.t hB h h.2
    have hbp : (b : ℝ) ^ (pc.bd.a h) ≤ X ^ (3 * lam d) :=
      claim_high_bands_deleted_rpow_nat b (by omega) _ ν _ ha
    have hMle : (M : ℝ) ≤ 2 * X ^ (H4.IntQ.muQ) := by
      have := (Finset.mem_Icc.1 hM).2
      have h2 : (0 : ℝ) ≤ 2 * X ^ (H4.IntQ.muQ) := by positivity
      exact (Nat.cast_le.2 this).trans (Nat.floor_le h2)
    show (((b : ℤ) ^ (pc.bd.a h) * (M : ℤ) : ℤ) : ℝ) ≤ 2 * X ^ e1
    push_cast
    rw [he1, Real.rpow_add hX0]
    calc (b : ℝ) ^ (pc.bd.a h) * M ≤ X ^ (3 * lam d) * (2 * X ^ (H4.IntQ.muQ)) :=
          mul_le_mul hbp hMle (by positivity) (by positivity)
      _ = 2 * (X ^ (3 * lam d) * X ^ (H4.IntQ.muQ)) := by ring
  have hηh : ∀ h : ℕ, pc.base.η h ≤ η1 := by
    intro h
    show χ ^ (2 * h) * η1 ≤ η1
    have : χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
    nlinarith
  have hηh0 : ∀ h : ℕ, 0 ≤ pc.base.η h := fun h => by
    show 0 ≤ χ ^ (2 * h) * η1
    positivity
  have hXrn : 0 ≤ pc.base.Xr := by rw [hXr]; exact hX0.le
  have hR : ∀ h : ℕ, (pc.base.R h : ℝ) ≤ X ^ η1 := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 (hηh h)
  have hG : ∀ h : ℕ, (pc.base.G h : ℝ) ≤ X ^ η1 := by
    intro h
    refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [hηh h, hηh0 h])
  have hQ : (pc.base.Q : ℝ) ≤ X ^ (0.9 : ℝ) := by
    show ((b ^ Aex ν : ℕ) : ℝ) ≤ X ^ (0.9 : ℝ)
    push_cast
    apply claim_high_bands_deleted_rpow_nat b (by omega)
    exact Nat.floor_le (by positivity)
  have hE1 : X ^ (e1 + η1) ≤ X ^ (0.91 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 he1le
  have hE2 : X ^ ((0.9 : ℝ) + η1) ≤ X ^ (0.91 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 he2le
  have hS1 : |((∑ h : Fin pc.base.H, pc.base.q h M * (u h : ℤ) : ℤ) : ℝ)| ≤ Hmax * (2 * X ^ (0.91 : ℝ)) := by
    push_cast
    calc _ ≤ ∑ h : Fin pc.base.H, |(pc.base.q h M : ℝ) * (u h : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h : Fin pc.base.H, 2 * X ^ (0.91 : ℝ) := by
          refine Finset.sum_le_sum fun h _ => ?_
          have hu' : (u h : ℝ) ≤ X ^ η1 := by
            have := (Fintype.mem_piFinset.1 hu) h
            exact (Nat.cast_le.2 (Finset.mem_range.1 this).le).trans (hR h)
          have hq0 : (0 : ℝ) ≤ pc.base.q h M := by
            show (0 : ℝ) ≤ (((b : ℤ) ^ (pc.bd.a h) * (M : ℤ) : ℤ) : ℝ)
            push_cast; positivity
          rw [abs_of_nonneg (mul_nonneg hq0 (Nat.cast_nonneg _))]
          calc (pc.base.q h M : ℝ) * u h ≤ 2 * X ^ e1 * X ^ η1 :=
                mul_le_mul (hq h) hu' (Nat.cast_nonneg _) (by positivity)
            _ = 2 * X ^ (e1 + η1) := by rw [mul_assoc, ← Real.rpow_add hX0]
            _ ≤ 2 * X ^ (0.91 : ℝ) := by linarith
      _ = pc.base.H * (2 * X ^ (0.91 : ℝ)) := by simp
      _ ≤ Hmax * (2 * X ^ (0.91 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hH
  have hS2 : |((∑ i : Fin N, (if ω i then pc.base.q (s.band i) M * ((t i : ℤ) - t' i) else 0) : ℤ) : ℝ)|
      ≤ Nmax * (2 * X ^ (0.91 : ℝ)) := by
    push_cast
    calc _ ≤ ∑ i : Fin N, |(if ω i then (pc.base.q (s.band i) M : ℝ) * ((t i : ℝ) - t' i) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, 2 * X ^ (0.91 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs
          · have hti : (t i : ℝ) ≤ X ^ η1 :=
              (Nat.cast_le.2 (Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht) i)).le).trans (hG _)
            have hti' : (t' i : ℝ) ≤ X ^ η1 :=
              (Nat.cast_le.2 (Finset.mem_range.1 ((Fintype.mem_piFinset.1 ht') i)).le).trans (hG _)
            have hd' : |(t i : ℝ) - t' i| ≤ X ^ η1 := by
              rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (t i),
                Nat.cast_nonneg (α := ℝ) (t' i)]
            have hq0 : (0 : ℝ) ≤ pc.base.q (s.band i) M := by
              show (0 : ℝ) ≤ (((b : ℤ) ^ (pc.bd.a (s.band i)) * (M : ℤ) : ℤ) : ℝ)
              push_cast; positivity
            rw [abs_mul, abs_of_nonneg hq0]
            calc (pc.base.q (s.band i) M : ℝ) * |(t i : ℝ) - t' i| ≤ 2 * X ^ e1 * X ^ η1 :=
                  mul_le_mul (hq _) hd' (abs_nonneg _) (by positivity)
              _ = 2 * X ^ (e1 + η1) := by rw [mul_assoc, ← Real.rpow_add hX0]
              _ ≤ 2 * X ^ (0.91 : ℝ) := by linarith
          · simp; positivity
      _ = N * (2 * X ^ (0.91 : ℝ)) := by simp
      _ ≤ Nmax * (2 * X ^ (0.91 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hN
  have hS3 : |(((pc.base.Q : ℤ) * (y : ℤ) : ℤ) : ℝ)| ≤ X ^ (0.91 : ℝ) := by
    push_cast
    rw [abs_of_nonneg (by positivity)]
    have hy' : (y : ℝ) ≤ X ^ η1 := (Nat.cast_le.2 hy.le).trans (hR _)
    calc (pc.base.Q : ℝ) * y ≤ X ^ (0.9 : ℝ) * X ^ η1 :=
          mul_le_mul hQ hy' (Nat.cast_nonneg _) (by positivity)
      _ = X ^ ((0.9 : ℝ) + η1) := by rw [Real.rpow_add hX0]
      _ ≤ _ := hE2
  set n : ℤ := pc.base.zc s x M u t t' ω + (pc.base.Q : ℤ) * y with hn
  have hnx : |(n : ℝ) - x| ≤ K * X ^ (0.91 : ℝ) := by
    have e : (n : ℝ) - x = ((∑ h : Fin pc.base.H, pc.base.q h M * (u h : ℤ) : ℤ) : ℝ) +
        ((∑ i : Fin N, (if ω i then pc.base.q (s.band i) M * ((t i : ℤ) - t' i) else 0) : ℤ) : ℝ) +
        (((pc.base.Q : ℤ) * (y : ℤ) : ℤ) : ℝ) := by
      rw [hn]; unfold Ctx.zc; push_cast; ring
    rw [e]
    calc _ ≤ |((∑ h : Fin pc.base.H, pc.base.q h M * (u h : ℤ) : ℤ) : ℝ)| +
          |((∑ i : Fin N, (if ω i then pc.base.q (s.band i) M * ((t i : ℤ) - t' i) else 0) : ℤ) : ℝ)| +
          |(((pc.base.Q : ℤ) * (y : ℤ) : ℤ) : ℝ)| := abs_add_three _ _ _
      _ ≤ Hmax * (2 * X ^ (0.91 : ℝ)) + Nmax * (2 * X ^ (0.91 : ℝ)) + X ^ (0.91 : ℝ) := by
          linarith
      _ = K * X ^ (0.91 : ℝ) := by rw [hK]; ring
  have hsmall : K * X ^ (0.91 : ℝ) ≤ X / 2 := by
    have hsplit : X = X ^ (0.91 : ℝ) * X ^ (0.09 : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    have h91 : 0 ≤ X ^ (0.91 : ℝ) := by positivity
    have : K * X ^ (0.91 : ℝ) * 2 ≤ X ^ (0.91 : ℝ) * X ^ (0.09 : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hνa h91]
    rw [← hsplit] at this
    linarith
  have hxr : (pc.Xn : ℝ) = X := by show ((b ^ ν : ℕ) : ℝ) = X; push_cast; rfl
  have hx1 : X ≤ (x : ℝ) := by
    have := (Finset.mem_Ico.1 hx).1
    rw [← hxr]; exact_mod_cast this
  have hx2 : (x : ℝ) < 2 * b * X := by
    have := (Finset.mem_Ico.1 hx).2
    rw [← hxr]; exact_mod_cast this
  have hn1 : X / 2 ≤ (n : ℝ) := by
    have := (abs_le.1 hnx).1; linarith
  have hbr : (1 : ℝ) ≤ b := hb1.le
  have hn2 : (n : ℝ) ≤ 3 * b * X := by
    have := (abs_le.1 hnx).2; nlinarith
  -- the label
  set kk : ℕ := kOf k1 k2 i with hkk
  have hkb : kk ∈ pc.kbox := by
    simp only [hkk, kOf]; split_ifs
    · exact hk2
    · exact hk1
  obtain ⟨hkK1, hkK2⟩ := Finset.mem_Ico.1 hkb
  have hevk : (Pk pc.P kk).eval n = pc.P.eval ((kk : ℤ) * n) := by
    unfold Pk; rw [Polynomial.eval_comp]; simp
  have hkr : (1 : ℝ) ≤ kk := by exact_mod_cast (show 1 ≤ kk by omega)
  have hn0r : (0 : ℝ) ≤ n := by linarith
  have hkn1 : (n : ℝ) ≤ ((kk : ℤ) * n : ℤ) := by
    push_cast; nlinarith
  have hpos : 0 ≤ pc.P.eval ((kk : ℤ) * n) := by
    apply hr0
    have : r0 ≤ |r0| := le_abs_self _
    linarith
  rw [hevk]
  refine ⟨hpos, ?_⟩
  -- the upper edge
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hν1 hK1 hKX
  have hXt : X ^ (tv b ν pc.K) = pc.K := by
    unfold tv
    have hXne : X ≠ 1 := by
      have : (b : ℝ) ^ 1 ≤ X := pow_le_pow_right₀ hb1.le hν1
      intro h; rw [h, pow_one] at this; linarith
    exact Real.rpow_logb hX0 hXne (by exact_mod_cast (show 0 < pc.K by omega))
  have hkn0 : 0 ≤ (kk : ℤ) * n := by
    have : (0 : ℝ) ≤ ((kk : ℤ) * n : ℤ) := by linarith
    exact_mod_cast this
  have hkn2 : (((kk : ℤ) * n : ℤ) : ℝ) ≤ 16 * (b : ℝ) ^ 2 * ((b : ℝ) ^ ν) ^ (1 + tv b ν pc.K) := by
    rw [Real.rpow_add hX0, Real.rpow_one, hXt]
    have hk2' : (kk : ℝ) ≤ 2 * pc.K := by exact_mod_cast hkK2.le
    have hK0 : (0 : ℝ) ≤ pc.K := Nat.cast_nonneg _
    push_cast
    calc (kk : ℝ) * n ≤ (2 * pc.K) * (3 * b * X) := mul_le_mul hk2' hn2 hn0r (by positivity)
      _ = 6 * b * (X * pc.K) := by ring
      _ ≤ 16 * (b : ℝ) ^ 2 * (X * pc.K) := by
          have h1 : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
          have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hX0.le hK0)
          have h3 : (0 : ℝ) ≤ (b : ℝ) ^ 2 * (X * pc.K) := by positivity
          nlinarith
  have := hCP ν (tv b ν pc.K) ht0 _ hkn0 hkn2
  exact lt_of_le_of_lt (le_abs_self _) this



theorem claimPQ_high_bands_deleted_model_eq (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (γ : ℝ)
    (Rf : ℕ → ℕ → ℝ[X]) (a a' : ℕ → ℕ → ℕ) :
    Q2.model pc γ Rf a a' = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      claimP_high_bands_deleted_model (QP[pc, k1, k2, s]) γ (Rf k1 k2) (a k1 k2) (a' k1 k2) := by
  unfold Q2.model
  refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
  unfold claimP_high_bands_deleted_model
  rw [claimPQ_high_bands_deleted_Mset_eq]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
  rfl

theorem claimPQ_high_bands_deleted_lawK_N (pc : PCtx) (k1 k2 : ℕ) {N : ℕ} (s : PSched pc.H N)
    (x : ℤ) (M : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) :
    claimP_high_bands_deleted_lawK (QP[pc, k1, k2, s]) s.toSched N x M u t t' =
      Q2.lawW pc s x M k1 k2 u t t' := by
  unfold claimP_high_bands_deleted_lawK Q2.lawW
  refine congrArg (HMul.hMul _) (Finset.prod_congr rfl fun i _ => ?_)
  rw [if_pos i.2]
  have e : claimP_high_bands_deleted_lbOf s (i : ℕ) = s.lab i := claimP_high_bands_deleted_lbOf_eq s i
  show (Ctx.dlaw ⟨pc.b, Pk pc.P (kOf k1 k2 (claimP_high_bands_deleted_lbOf s (i : ℕ))), pc.pr, pc.ν, pc.bd⟩
      (s.band i) M (s.hi i) (pc.base.cornerPos s.toSched x M u t t' i) (t i)) *
      (Ctx.dlaw ⟨pc.b, Pk pc.P (kOf k1 k2 (claimP_high_bands_deleted_lbOf s (i : ℕ))), pc.pr, pc.ν, pc.bd⟩
      (s.band i) M (s.hi i) (pc.base.cornerPos s.toSched x M u t t' i) (t' i)) = _
  rw [e]
  rfl

theorem claimPQ_high_bands_deleted_term_eq (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (γ : ℝ)
    (Rf : ℕ → ℕ → ℝ[X]) :
    Q2.term pc s γ Rf = ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      ∑ x ∈ Finset.Ico (pc.Xn : ℤ) (2 * pc.b * pc.Xn), ∑ M ∈ (claimPQ_high_bands_deleted_b3 pc).Mset,
        ∑ u ∈ pc.base.ubox,
        ∑ t ∈ pc.base.tbox s.toSched, ∑ t' ∈ pc.base.tbox s.toSched,
          claimP_high_bands_deleted_lawK (QP[pc, k1, k2, s]) s.toSched N x M u t t' *
          ‖((pc.base.Y : ℂ))⁻¹ * ∑ y ∈ Finset.range pc.base.Y,
            ∏ ω : Fin N → Bool, cpow ω ((QP[pc, k1, k2, s]).Flq γ (Rf k1 k2)
              (pc.base.zc s.toSched x M u t t' ω + (pc.base.Q : ℤ) * y))‖ := by
  unfold Q2.term
  rw [claimPQ_high_bands_deleted_b3_Mset]
  refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ => ?_
  rw [show (2 * (pc.b : ℤ) * (pc.Xn : ℤ)) = ((2 * pc.b * pc.Xn : ℕ) : ℤ) by push_cast; ring,
    claim_high_bands_deleted_Ico_cast]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
  exact congrArg₂ (· * ·) (claimPQ_high_bands_deleted_lawK_N pc k1 k2 s x M u t t').symm rfl



/-- the stage quantity of the pair at step `k` (summed over the pair). -/
def claimPQ_high_bands_deleted_Phit (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (γ : ℝ)
    (Rf : ℕ → ℕ → ℝ[X]) (k kd hc : ℕ) : ℝ :=
  ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
    claimP_high_bands_deleted_Phi (QP[pc, k1, k2, s]) s.toSched k kd hc γ (Rf k1 k2)

/-- the band before step `k`, `H` after the last step. -/
def claimPQ_high_bands_deleted_hcf (pc : PCtx) {N : ℕ} (s : PSched pc.H N) (k : ℕ) : ℕ :=
  if h : k < N then (s.band ⟨k, h⟩ : ℕ) else pc.H

set_option maxHeartbeats 2000000 in
/-- one scale `(ν, K)`: from the stage inequalities, the iterated Cauchy inequality. -/
theorem claimPQ_high_bands_deleted_scale (pc : PCtx) (hb : 2 ≤ pc.b) {N : ℕ} (s : PSched pc.H N)
    (hOK : pc.SchedOKP s)
    (hINT : ∀ k1 k2, claimP_high_bands_deleted_INT (QP[pc, k1, k2, s]) s.toSched)
    (hR : ∀ h, 1 ≤ pc.base.R h) (hG : ∀ h, 1 ≤ pc.base.G h) (hY : 1 ≤ pc.base.Y)
    (hmass : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Q2.Mset pc,
      Q2.jw pc x M k1 k2 ≤ 2)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ∀ h : Fin pc.base.H, (pc.base.G h : ℝ) / pc.base.R h ≤ ε)
    (Hmax : ℕ) (hH : pc.H ≤ Hmax) (c4 g : ℝ) (hg0 : 0 ≤ g)
    (hguard : ∀ k : Fin N, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
      ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 *
        (((pc.base.ubox ×ˢ Finset.range pc.base.Y).filter (fun uy =>
          dist1 ((((Pk pc.P (kOf k1 k2 (s.lab k))).eval (pc.base.pos x M uy.1 uy.2) : ℤ) : ℝ) /
            (pc.b : ℝ) ^ (s.lo k)) ≤ ((pc.b : ℝ) ^ pc.ν) ^ (-c4))).card : ℝ) /
          ((∏ h : Fin pc.base.H, (pc.base.R h : ℝ)) * pc.base.Y) ≤ g)
    (hsmall : ∀ i : Fin pc.base.H, (pc.base.R i : ℝ) + N * pc.base.G i ≤
      ((pc.b : ℝ) ^ pc.ν) ^ ((claimPQ_high_bands_deleted_b3 pc).Δ / 20))
    (hCS : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox,
      claimP_high_bands_deleted_CSP (QP[pc, k1, k2, s]) c4)
    (hrange : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox,
      ∀ x ∈ Finset.Ico (pc.Xn : ℤ) (2 * pc.b * pc.Xn), ∀ M ∈ Q2.Mset pc, ∀ u ∈ pc.base.ubox,
      ∀ t ∈ pc.base.tbox s.toSched, ∀ t' ∈ pc.base.tbox s.toSched, ∀ ω : Fin N → Bool,
      ∀ y < pc.base.Y, ∀ i : Bool,
        0 ≤ (Pk pc.P (kOf k1 k2 i)).eval (pc.base.zc s.toSched x M u t t' ω + (pc.base.Q : ℤ) * y) ∧
        (Pk pc.P (kOf k1 k2 i)).eval (pc.base.zc s.toSched x M u t t' ω + (pc.base.Q : ℤ) * y)
          < (pc.b : ℤ) ^ pc.top)
    (γ : ℝ) (Rf : ℕ → ℕ → ℝ[X]) (a a' : ℕ → ℕ → ℕ)
    (ha : ∀ k1 k2, pc.Xn ≤ a k1 k2 ∧ a' k1 k2 ≤ 2 * pc.b * pc.Xn)
    (E : ℝ) (hE : 2 * (2 : ℝ) ^ N * (g + 4 * N * (Hmax * ε)) + 32 * ε ≤ E) (hE1 : E ≤ 1) :
    Q2.model pc γ Rf a a' ^ (2 ^ N) ≤ claim_high_bands_deleted_G 2 N * (Q2.term pc s γ Rf + E) ∧
      0 ≤ Q2.model pc γ Rf a a' ∧ Q2.model pc γ Rf a a' ≤ 2 ∧ 0 ≤ Q2.term pc s γ Rf := by
  have hZ : ∀ k1 k2, ∀ x M, 0 ≤ (QP[pc, k1, k2, s]).wt x M := fun k1 k2 x M => Q2.jw_nonneg pc x M k1 k2
  have hb1 : 1 ≤ pc.b := by omega
  set Φ : ℕ → ℝ := fun k => claimPQ_high_bands_deleted_Phit pc s γ Rf k k
    (claimPQ_high_bands_deleted_hcf pc s k) with hΦ
  have hΦ0 : ∀ k, 0 ≤ Φ k := fun k => Finset.sum_nonneg fun k1 _ => Finset.sum_nonneg fun k2 _ =>
    claimP_high_bands_deleted_Phi_nonneg _ (hZ k1 k2) _ _ _ _ _ _
  have hE0 : 0 ≤ E := by
    have : 0 ≤ 2 * (2 : ℝ) ^ N * (g + 4 * N * (Hmax * ε)) + 32 * ε := by positivity
    linarith
  -- the mass
  have hmassp : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox,
      claimP_high_bands_deleted_mass (QP[pc, k1, k2, s]) ≤ 2 := by
    simp only [claimPQ_high_bands_deleted_mass_eq]; exact hmass
  have hmass0 : ∀ k1 k2, 0 ≤ claimP_high_bands_deleted_mass (QP[pc, k1, k2, s]) := by
    intro k1 k2
    unfold claimP_high_bands_deleted_mass
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => hZ k1 k2 _ _
  have hGR : ∑ h : Fin pc.base.H, (pc.base.G h : ℝ) / pc.base.R h ≤ Hmax * ε := by
    calc _ ≤ ∑ h : Fin pc.base.H, ε := Finset.sum_le_sum fun h _ => hε h
      _ = pc.base.H * ε := by simp
      _ ≤ Hmax * ε := mul_le_mul_of_nonneg_right (by exact_mod_cast hH) hε0
  have hGR0 : 0 ≤ ∑ h : Fin pc.base.H, (pc.base.G h : ℝ) / pc.base.R h := by positivity
  -- the step
  have hstep : ∀ k < N, Φ k ^ 2 ≤ 2 * (Φ (k + 1) + E) := by
    intro k hk
    set kk : Fin N := ⟨k, hk⟩ with hkk
    have hsort := (hINT 0 0).1
    have hhck : claimPQ_high_bands_deleted_hcf pc s k = (s.band kk : ℕ) := by
      unfold claimPQ_high_bands_deleted_hcf; rw [dif_pos hk]
    set e : ℝ := 16 * (pc.base.G (s.band kk) : ℝ) / pc.base.R (s.band kk) with he
    have he0 : 0 ≤ e := by positivity
    have heε : e ≤ 16 * ε := by
      have := hε (s.band kk)
      rw [he, mul_div_assoc]; linarith
    -- Cauchy at each pair
    set A : ℕ × ℕ → ℝ := fun p => claimP_high_bands_deleted_Phi (QP[pc, p.1, p.2, s]) s.toSched k k
      (s.band kk) γ (Rf p.1 p.2) with hA
    set W : ℕ × ℕ → ℝ := fun p => claimP_high_bands_deleted_Wm (QP[pc, p.1, p.2, s]) s.toSched k
      with hW
    set P1 : ℕ × ℕ → ℝ := fun p => claimP_high_bands_deleted_Phi (QP[pc, p.1, p.2, s]) s.toSched
      (k + 1) k (s.band kk) γ (Rf p.1 p.2) with hP1
    have hW0 : ∀ p, 0 ≤ W p := fun p =>
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun M _ => Finset.sum_nonneg fun u _ =>
        Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun t' _ =>
          claimP_high_bands_deleted_lawK_nonneg _ (hZ p.1 p.2) _ _ _ _ _ _ _
    have hP10 : ∀ p, 0 ≤ P1 p := fun p => claimP_high_bands_deleted_Phi_nonneg _ (hZ p.1 p.2) _ _ _ _ _ _
    have hcs : ∀ p ∈ pc.kbox ×ˢ pc.kbox, A p ^ 2 ≤ W p * (P1 p + W p * e) := fun p _ =>
      claimP_high_bands_deleted_cauchy_ct (QP[pc, p.1, p.2, s]) (hZ p.1 p.2) hR hG hY s.toSched hOK
        hsort kk γ (Rf p.1 p.2)
    have hCS2 := claimP_high_bands_deleted_pairCS (pc.kbox ×ˢ pc.kbox) A W
      (fun p => P1 p + W p * e)
      (fun p _ => claimP_high_bands_deleted_Phi_nonneg _ (hZ p.1 p.2) _ _ _ _ _ _) hW0
      (fun p => add_nonneg (hP10 p) (mul_nonneg (hW0 p) he0)) hcs
    have hWm : ∀ p, W p ≤ claimP_high_bands_deleted_mass (QP[pc, p.1, p.2, s]) := fun p =>
      claimP_high_bands_deleted_mass_le _ (hZ p.1 p.2) hR hG s.toSched hOK hsort k hk.le
    have hSW : ∑ p ∈ pc.kbox ×ˢ pc.kbox, W p ≤ 2 := by
      refine (Finset.sum_le_sum fun p _ => hWm p).trans ?_
      rw [Finset.sum_product (f := fun p => claimP_high_bands_deleted_mass (QP[pc, p.1, p.2, s]))]
      exact hmassp
    have hSW0 : 0 ≤ ∑ p ∈ pc.kbox ×ˢ pc.kbox, W p := Finset.sum_nonneg fun p _ => hW0 p
    -- cancellation and guard at each pair
    set Gm : ℕ × ℕ → ℝ := fun p => ∑ x ∈ Finset.Ico (pc.Xn : ℤ) (2 * pc.b * pc.Xn),
      ∑ M ∈ (claimPQ_high_bands_deleted_b3 pc).Mset, ∑ u ∈ pc.base.ubox, ∑ t ∈ pc.base.tbox s.toSched,
        ∑ t' ∈ pc.base.tbox s.toSched,
          claimP_high_bands_deleted_lawK (QP[pc, p.1, p.2, s]) s.toSched (k + 1) x M u t t' *
            claimP_high_bands_deleted_mfrac (QP[pc, p.1, p.2, s]) s.toSched kk c4 x M u t t' with hGm
    set P2 : ℕ × ℕ → ℝ := fun p => claimP_high_bands_deleted_Phi (QP[pc, p.1, p.2, s]) s.toSched
      (k + 1) (k + 1) (s.band kk) γ (Rf p.1 p.2) with hP2
    have hcan : ∀ p ∈ pc.kbox ×ˢ pc.kbox, P1 p ≤ P2 p + 2 * Gm p := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
      exact claimP_high_bands_deleted_cancel_ct (QP[pc, p.1, p.2, s]) (hZ p.1 p.2) s.toSched kk c4 γ
        (Rf p.1 p.2) fun x M hM u _ t ht t' ht' hL =>
          claimP_high_bands_deleted_cancel_point (QP[pc, p.1, p.2, s]) hb hR hY s.toSched hOK
            (hINT p.1 p.2) kk c4 γ (Rf p.1 p.2) hsmall (hCS p.1 hp1 p.2 hp2) x M hM u t t' ht ht' hL
    have hgb : ∀ p, Gm p ≤ 2 ^ N * (claimP_high_bands_deleted_Gd (QP[pc, p.1, p.2, s])
          ((QP[pc, p.1, p.2, s]).lb (kk : ℕ)) (s.lo kk) c4
          + 2 * claimP_high_bands_deleted_mass (QP[pc, p.1, p.2, s]) * N *
            ∑ h : Fin (QP[pc, p.1, p.2, s]).H, ((QP[pc, p.1, p.2, s]).G h : ℝ) /
              (QP[pc, p.1, p.2, s]).R h) := fun p =>
      claimP_high_bands_deleted_guard_backward (QP[pc, p.1, p.2, s]) (hZ p.1 p.2) hR hG hY
        s.toSched hOK (hINT p.1 p.2) kk c4
    have hGdeq : ∑ p ∈ pc.kbox ×ˢ pc.kbox, claimP_high_bands_deleted_Gd (QP[pc, p.1, p.2, s])
        ((QP[pc, p.1, p.2, s]).lb (kk : ℕ)) (s.lo kk) c4 ≤ g := by
      have e : ∀ p : ℕ × ℕ, claimP_high_bands_deleted_Gd (QP[pc, p.1, p.2, s])
          ((QP[pc, p.1, p.2, s]).lb (kk : ℕ)) (s.lo kk) c4 =
          ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Q2.Mset pc, Q2.jw pc x M p.1 p.2 *
            (((pc.base.ubox ×ˢ Finset.range pc.base.Y).filter (fun uy =>
              dist1 ((((Pk pc.P (kOf p.1 p.2 (s.lab kk))).eval (pc.base.pos x M uy.1 uy.2) : ℤ) : ℝ) /
                (pc.b : ℝ) ^ (s.lo kk)) ≤ ((pc.b : ℝ) ^ pc.ν) ^ (-c4))).card : ℝ) /
              ((∏ h : Fin pc.base.H, (pc.base.R h : ℝ)) * pc.base.Y) := by
        intro p
        have e1 : (QP[pc, p.1, p.2, s]).lb (kk : ℕ) = s.lab kk := claimP_high_bands_deleted_lbOf_eq s kk
        rw [e1]
        unfold claimP_high_bands_deleted_Gd
        rw [claimPQ_high_bands_deleted_Mset_eq]
        rfl
      rw [Finset.sum_congr rfl fun p _ => e p]
      rw [Finset.sum_product (f := fun p : ℕ × ℕ => ∑ x ∈ Finset.range pc.xN, ∑ M ∈ Q2.Mset pc,
          Q2.jw pc x M p.1 p.2 *
            (((pc.base.ubox ×ˢ Finset.range pc.base.Y).filter (fun uy =>
              dist1 ((((Pk pc.P (kOf p.1 p.2 (s.lab kk))).eval (pc.base.pos x M uy.1 uy.2) : ℤ) : ℝ) /
                (pc.b : ℝ) ^ (s.lo kk)) ≤ ((pc.b : ℝ) ^ pc.ν) ^ (-c4))).card : ℝ) /
              ((∏ h : Fin pc.base.H, (pc.base.R h : ℝ)) * pc.base.Y))]
      exact hguard kk
    have h2 : ∑ p ∈ pc.kbox ×ˢ pc.kbox, 2 * claimP_high_bands_deleted_mass (QP[pc, p.1, p.2, s]) *
        (N : ℝ) * ∑ h : Fin (QP[pc, p.1, p.2, s]).H, ((QP[pc, p.1, p.2, s]).G h : ℝ) /
              (QP[pc, p.1, p.2, s]).R h ≤ 4 * N * (Hmax * ε) := by
      have eGR : ∀ p : ℕ × ℕ, ∑ h : Fin (QP[pc, p.1, p.2, s]).H, ((QP[pc, p.1, p.2, s]).G h : ℝ) /
          (QP[pc, p.1, p.2, s]).R h = ∑ h : Fin pc.base.H, (pc.base.G h : ℝ) / pc.base.R h :=
        fun p => rfl
      simp only [eGR]
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      have hm : ∑ p ∈ pc.kbox ×ˢ pc.kbox, claimP_high_bands_deleted_mass (QP[pc, p.1, p.2, s]) ≤ 2 := by
        rw [Finset.sum_product (f := fun p : ℕ × ℕ => claimP_high_bands_deleted_mass (QP[pc, p.1, p.2, s]))]
        exact hmassp
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      calc 2 * (∑ p ∈ pc.kbox ×ˢ pc.kbox, claimP_high_bands_deleted_mass (QP[pc, p.1, p.2, s])) * N *
            ∑ h : Fin pc.base.H, (pc.base.G h : ℝ) / pc.base.R h
          ≤ 2 * 2 * N * (Hmax * ε) := by
            apply mul_le_mul _ hGR hGR0 (by positivity)
            apply mul_le_mul_of_nonneg_right _ hN0
            linarith
        _ = 4 * N * (Hmax * ε) := by ring
    have hSG : ∑ p ∈ pc.kbox ×ˢ pc.kbox, Gm p ≤ 2 ^ N * (g + 4 * N * (Hmax * ε)) := by
      refine (Finset.sum_le_sum fun p _ => hgb p).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hGdeq h2) (by positivity)
    have hmono : ∀ p : ℕ × ℕ, P2 p ≤ claimP_high_bands_deleted_Phi (QP[pc, p.1, p.2, s]) s.toSched
        (k + 1) (k + 1) (claimPQ_high_bands_deleted_hcf pc s (k + 1)) γ (Rf p.1 p.2) := by
      intro p
      apply claimP_high_bands_deleted_mono _ (hZ p.1 p.2) hR hY s.toSched _ _ _ _ γ (Rf p.1 p.2)
      · unfold claimPQ_high_bands_deleted_hcf
        by_cases hk1 : k + 1 < N
        · rw [dif_pos hk1]
          exact hsort _ _ (Fin.mk_le_mk.2 (by omega))
        · rw [dif_neg hk1]; exact le_of_lt (s.band kk).2
      · intro i hi
        exact hsort _ _ (Fin.mk_le_mk.2 (by omega))
    -- assemble
    have hΦk : Φ k = ∑ p ∈ pc.kbox ×ˢ pc.kbox, A p := by
      simp only [hΦ, claimPQ_high_bands_deleted_Phit, hhck, hA]
      rw [Finset.sum_product (f := fun p => claimP_high_bands_deleted_Phi (QP[pc, p.1, p.2, s])
        s.toSched k k (s.band kk) γ (Rf p.1 p.2))]
    have hΦk1 : Φ (k + 1) = ∑ p ∈ pc.kbox ×ˢ pc.kbox,
        claimP_high_bands_deleted_Phi (QP[pc, p.1, p.2, s]) s.toSched
        (k + 1) (k + 1) (claimPQ_high_bands_deleted_hcf pc s (k + 1)) γ (Rf p.1 p.2) := by
      simp only [hΦ, claimPQ_high_bands_deleted_Phit]
      rw [Finset.sum_product (f := fun p => claimP_high_bands_deleted_Phi (QP[pc, p.1, p.2, s])
        s.toSched (k + 1) (k + 1) (claimPQ_high_bands_deleted_hcf pc s (k + 1)) γ (Rf p.1 p.2))]
    have hB1 : ∑ p ∈ pc.kbox ×ˢ pc.kbox, (P1 p + W p * e) ≤
        Φ (k + 1) + 2 * (2 ^ N * (g + 4 * N * (Hmax * ε))) + 2 * e := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hΦk1]
      have h1 : ∑ p ∈ pc.kbox ×ˢ pc.kbox, P1 p ≤ ∑ p ∈ pc.kbox ×ˢ pc.kbox, (P2 p + 2 * Gm p) :=
        Finset.sum_le_sum hcan
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
      have h2 : ∑ p ∈ pc.kbox ×ˢ pc.kbox, P2 p ≤ ∑ p ∈ pc.kbox ×ˢ pc.kbox,
          claimP_high_bands_deleted_Phi (QP[pc, p.1, p.2, s]) s.toSched
          (k + 1) (k + 1) (claimPQ_high_bands_deleted_hcf pc s (k + 1)) γ (Rf p.1 p.2) :=
        Finset.sum_le_sum fun p _ => hmono p
      have h3 := mul_le_mul_of_nonneg_right hSW he0
      linarith
    rw [hΦk]
    have hB0 : 0 ≤ ∑ p ∈ pc.kbox ×ˢ pc.kbox, (P1 p + W p * e) :=
      Finset.sum_nonneg fun p _ => add_nonneg (hP10 p) (mul_nonneg (hW0 p) he0)
    calc (∑ p ∈ pc.kbox ×ˢ pc.kbox, A p) ^ 2
        ≤ (∑ p ∈ pc.kbox ×ˢ pc.kbox, W p) * ∑ p ∈ pc.kbox ×ˢ pc.kbox, (P1 p + W p * e) := hCS2
      _ ≤ 2 * (Φ (k + 1) + 2 * (2 ^ N * (g + 4 * N * (Hmax * ε))) + 2 * e) :=
          mul_le_mul hSW hB1 hB0 (by norm_num)
      _ ≤ 2 * (Φ (k + 1) + E) := by
          have : 2 * (2 ^ N * (g + 4 * N * (Hmax * ε))) + 2 * e ≤ E := by nlinarith
          linarith
  have hit := claim_high_bands_deleted_iter Φ 2 E (by norm_num) hE0 hE1 hΦ0 N hstep N 0 (by omega)
  simp only [zero_add] at hit
  -- start
  have hmodel : Q2.model pc γ Rf a a' ≤ Φ 0 := by
    rw [claimPQ_high_bands_deleted_model_eq pc s]
    simp only [hΦ, claimPQ_high_bands_deleted_Phit]
    refine Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ => ?_
    refine (claimP_high_bands_deleted_start (QP[pc, k1, k2, s]) hb1 (hZ k1 k2) hR hG s.toSched γ
      (Rf k1 k2) (a k1 k2) (a' k1 k2) (ha k1 k2).1 (ha k1 k2).2).trans ?_
    exact claimP_high_bands_deleted_mono _ (hZ k1 k2) hR hY s.toSched 0 0 0 _ γ (Rf k1 k2)
      (Nat.zero_le _) (fun i hi => absurd hi (Nat.not_lt_zero _))
  have hmodel02 : 0 ≤ Q2.model pc γ Rf a a' ∧ Q2.model pc γ Rf a a' ≤ 2 := by
    rw [claimPQ_high_bands_deleted_model_eq pc s]
    constructor
    · exact Finset.sum_nonneg fun k1 _ => Finset.sum_nonneg fun k2 _ =>
        (claimP_high_bands_deleted_model_le _ (hZ k1 k2) γ (Rf k1 k2) _ _).1
    · refine le_trans ?_ hmassp
      exact Finset.sum_le_sum fun k1 _ => Finset.sum_le_sum fun k2 _ =>
        (claimP_high_bands_deleted_model_le _ (hZ k1 k2) γ (Rf k1 k2) _ _).2
  -- finish
  have hfin : Φ N = Q2.term pc s γ Rf := by
    rw [claimPQ_high_bands_deleted_term_eq pc s]
    simp only [hΦ, claimPQ_high_bands_deleted_Phit]
    have hN : claimPQ_high_bands_deleted_hcf pc s N = pc.H := by
      unfold claimPQ_high_bands_deleted_hcf; rw [dif_neg (lt_irrefl _)]
    rw [hN]
    refine Finset.sum_congr rfl fun k1 hk1 => Finset.sum_congr rfl fun k2 hk2 => ?_
    exact claimP_high_bands_deleted_finish_ct (QP[pc, k1, k2, s]) hb s.toSched (hINT k1 k2) γ
      (Rf k1 k2) (by rw [claimPQ_high_bands_deleted_Mset_eq]; exact hrange k1 hk1 k2 hk2)
  refine ⟨?_, hmodel02.1, hmodel02.2, hfin ▸ hΦ0 N⟩
  calc Q2.model pc γ Rf a a' ^ (2 ^ N) ≤ Φ 0 ^ (2 ^ N) := pow_le_pow_left₀ hmodel02.1 hmodel _
    _ ≤ claim_high_bands_deleted_G 2 N * (Φ N + E) := hit
    _ = _ := by rw [hfin]


/-! ## The order of choices and the assembly -/

/-- the small-parameter facts: `0 < η₁ ≤ Δ/80`, `0 < χ ≤ 1`, and the first-stage data. -/
theorem claimPQ_high_bands_deleted_params (b : ℕ) (P : ℤ[X]) :
    PRegimeQ b P (fun pp => 0 < pp.η1 ∧ pp.η1 ≤ 2 * lam 3 / (pp.m : ℝ) ^ pp.k / 80 ∧
      0 < pp.χ ∧ pp.χ ≤ 1 ∧ HaightOK P.natDegree pp.m pp.E ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam P.natDegree ≤ pp.a0 s ∧ pp.a0 s ≤ 2 * lam P.natDegree) ∧
      CPOKP b P pp.CP) := by
  intro m E hE a0 c0 l' ha hc0 CP hCP
  have hm : (0 : ℝ) < m := by exact_mod_cast hE.1
  refine ⟨0, fun k _ _ => ⟨2 * lam 3 / (m : ℝ) ^ k / 80, by unfold lam; positivity,
    fun η1 h1 h2 => ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le, hE,
      fun s h0 h2' => ⟨(ha s h0 h2').1, (ha s h0 h2').2.1⟩, hCP⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
/-- **`claimPQ_high_bands_deleted`** from `claimPQ_mass`, `claimPQ_guard`,
`claimPQ_cauchy_step`. -/
theorem claimPQ_high_bands_deleted_of (h_mass : claimPQ_mass) (h_guard : claimPQ_guard)
    (h_cauchy_step : claimPQ_cauchy_step) : claimPQ_high_bands_deleted := by
  intro b hb P hd hlead γ hγ D u hu
  have H := pregimeQ_and (h_mass b hb P hd hlead γ hγ D u hu)
    (pregimeQ_and (h_guard b hb P hd hlead γ hγ D u hu)
      (pregimeQ_and (h_cauchy_step b hb P hd hlead γ hγ D u hu)
        (claimPQ_high_bands_deleted_params b P)))
  refine pregimeQ_mono H ?_
  intro pp ⟨hMs, hGd, hCSr, hη1, hηΔ3, hχ, hχ1, hE, ha, hCPok⟩ ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, νm, hmass⟩ := hMs ν1 bands hbands
  obtain ⟨c40, hc40, hgd⟩ := hGd ν1 bands hbands
  obtain ⟨c40', hc40', hcs⟩ := hCSr ν1 bands hbands
  set c4 : ℝ := min c40 c40' / 2 with hc4
  have hc4p : 0 < c4 := by positivity
  have hc4a : c4 < c40 := by have := min_le_left c40 c40'; rw [hc4]; linarith
  have hc4b : c4 < c40' := by have := min_le_right c40 c40'; rw [hc4]; linarith
  obtain ⟨cg, hcg, Cg, hCg, νg, hg⟩ := hgd c4 hc4p hc4a
  obtain ⟨νc, hcsν⟩ := hcs c4 hc4p hc4b
  set d := P.natDegree with hdd
  have hd0 : (0 : ℝ) < d := by rw [hd]; norm_num
  have hm1 : (1 : ℝ) ≤ pp.m := by exact_mod_cast hE.1
  set Δ : ℝ := 2 * lam d / (pp.m : ℝ) ^ pp.k with hΔdef
  have hΔ : 0 < Δ := by rw [hΔdef]; unfold lam; positivity
  have hΔle : Δ ≤ 1 / 1000 := by
    have hmk : (1 : ℝ) ≤ (pp.m : ℝ) ^ pp.k := one_le_pow₀ hm1
    have hl : lam d ≤ 1 / 2000 := by unfold lam; rw [hd]; norm_num
    have hl0 : 0 ≤ lam d := by unfold lam; positivity
    rw [hΔdef, div_le_iff₀ (by positivity)]
    nlinarith
  set Δ3 : ℝ := 2 * lam 3 / (pp.m : ℝ) ^ pp.k with hΔ3def
  have hΔ3 : 0 < Δ3 := by rw [hΔ3def]; unfold lam; positivity
  have hΔ3le : Δ3 ≤ Δ := by
    rw [hΔ3def, hΔdef]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold lam; rw [hd]; norm_num
  have hηΔ : pp.η1 ≤ Δ / 80 := by
    have : pp.η1 ≤ Δ3 / 80 := hηΔ3
    linarith
  have hη1' : pp.η1 ≤ 1 / 100 := by
    have : pp.η1 ≤ Δ / 80 := hηΔ
    linarith
  set Hmax : ℕ := ⌈4 * (3 * (d : ℝ) + 3) / Δ⌉₊ with hHmax
  set cs : ℝ := pp.χ ^ (2 * Hmax + 1) * pp.η1 with hcs
  have hcs0 : 0 < cs := by positivity
  set Kn : ℕ := ⌈3 * Δ / cs⌉₊ with hKn
  set Nmax : ℕ := claim_high_bands_deleted_Bk (2 * Kn) Hmax with hNmax
  set ηs : ℝ := (min 1 pp.χ) ^ (2 * Hmax) * pp.η1 with hηs
  have hηs0 : 0 < ηs := by
    have : 0 < min 1 pp.χ := lt_min one_pos hχ
    positivity
  obtain ⟨r0, hr0⟩ := claim_high_bands_deleted_P_nonneg P (by omega) hlead
  set c : ℝ := min cg (ηs / 2) with hc
  have hc0 : 0 < c := lt_min hcg (by positivity)
  set C' : ℝ := 2 * 2 ^ Nmax * (Cg + 8 * Nmax * Hmax) + 64 with hC'
  have hC'0 : 0 ≤ C' := by positivity
  set GG : ℝ := claim_high_bands_deleted_G 2 Nmax with hGG
  have hGG1 : 1 ≤ GG := claim_high_bands_deleted_G_one_le 2 (by norm_num) Nmax
  -- eventual conditions
  obtain ⟨νa, hνa⟩ := claimP_high_bands_deleted_tend b hb ηs hηs0 2
  obtain ⟨νs, hνs⟩ := claimP_high_bands_deleted_tend b hb (3 * Δ3 / 80) (by positivity)
    (1 + (Nmax : ℝ))
  obtain ⟨νr1, hνr1⟩ := claimP_high_bands_deleted_tend b hb 0.09 (by norm_num)
    (2 * (2 * (Hmax : ℝ) + 2 * Nmax + 1))
  obtain ⟨νr2, hνr2⟩ := claimP_high_bands_deleted_tend b hb 1 one_pos (2 * |r0|)
  obtain ⟨νs1, hνs1⟩ := claim_high_bands_deleted_small b hb Cm cm hcm
  obtain ⟨νs2, hνs2⟩ := claim_high_bands_deleted_small b hb C' c hc0
  set ν0 : ℕ := ν1 + νm + νg + νc + pp.CP + 200 + ⌈2 / cs⌉₊ + (⌈80 / (19 * Δ)⌉₊ + 1) + νa + νs +
    νr1 + νr2 + νs1 + νs2 with hν0
  refine ⟨2 ^ Nmax, Nat.one_le_two_pow, Nmax, c, hc0, 2 ^ (2 ^ Nmax) * GG * (1 + C'),
    by positivity, ν0, ?_⟩
  intro ν hν K hK aa aa' haa Rf hRf
  have hν1 : ν1 ≤ ν := by omega
  have hνm : νm ≤ ν := by omega
  have hνg : νg ≤ ν := by omega
  have hνc : νc ≤ ν := by omega
  have hνCP : pp.CP ≤ ν := by omega
  have hν200 : 200 ≤ ν := by omega
  have hνone : 1 ≤ ν := by omega
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  set pc : PCtx := ⟨b, P, pp.at b ν K, ν, K, bands ν K⟩ with hpc
  show ∃ N ≤ Nmax, ∃ s : PSched pc.H N, pc.SchedOKP s ∧
    Q2.model pc γ Rf aa aa' ^ (2 ^ Nmax) ≤ 2 ^ (2 ^ Nmax) * GG * (1 + C') * Q2.term pc s γ Rf +
      2 ^ (2 ^ Nmax) * GG * (1 + C') * X ^ (-c)
  have hB : BandsOKP pc.P pc.pr pc.ν pc.t pc.bd := hbands ν hν1 K hK
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone (Kok_one_le hb hu hK) hK.2
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hH : pc.H ≤ Hmax :=
    claimPQ_high_bands_deleted_Hbound P (by omega) (pp.at b ν K) hE.1 ν (tv b ν K) ht0 ht2 (bands ν K) hB
      hνCP hνone
  have hνcs : 2 / (pc.pr.χ ^ (2 * Hmax + 1) * pc.pr.η1) ≤ pc.ν := by
    have := Nat.le_ceil (2 / cs)
    have h2 : ((⌈2 / cs⌉₊ : ℕ) : ℝ) ≤ ν := by exact_mod_cast (show ⌈2 / cs⌉₊ ≤ ν by omega)
    show 2 / cs ≤ (ν : ℝ)
    linarith
  have hνd : 80 / (19 * Dl pc.P.natDegree pc.pr) < pc.ν := by
    have := Nat.le_ceil (80 / (19 * Δ))
    have h2 : ((⌈80 / (19 * Δ)⌉₊ : ℕ) : ℝ) + 1 ≤ ν := by
      exact_mod_cast (show ⌈80 / (19 * Δ)⌉₊ + 1 ≤ ν by omega)
    show 80 / (19 * Δ) < (ν : ℝ)
    linarith
  obtain ⟨N, hN, s, hOK, hINT0⟩ := claimP_high_bands_deleted_sched pc Hmax hH hB hη1 hηΔ hχ hχ1 hΔ
    hνcs hνd
  have hINT : ∀ k1 k2, claimP_high_bands_deleted_INT (QP[pc, k1, k2, s]) s.toSched :=
    fun k1 k2 => claimPQ_high_bands_deleted_INT_eq pc s k1 k2 (hINT0 k1 k2)
  refine ⟨N, hN, s, hOK, ?_⟩
  -- basic facts
  have hbη : 0 ≤ pc.base.pr.η1 := hη1.le
  have hR : ∀ h, 1 ≤ pc.base.R h :=
    claim_high_bands_deleted_R_one_le pc.base (by show 1 ≤ b; omega) hbη
  have hG : ∀ h, 1 ≤ pc.base.G h :=
    claim_high_bands_deleted_G_one_le' pc.base (by show 1 ≤ b; omega) hbη
  have hY : 1 ≤ pc.base.Y := hR _
  have hmass2 : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
      ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 ≤ 2 := by
    have h1 := (hmass ν hνm K hK).1
    have h2 := hνs1 ν (by omega)
    have := (abs_le.1 h1).2
    linarith
  -- ratio
  set ε : ℝ := 2 * X ^ (-(ηs / 2)) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hεr : ∀ h : Fin pc.base.H, (pc.base.G h : ℝ) / pc.base.R h ≤ ε := fun h =>
    claimP_high_bands_deleted_ratio_ct pc.base hb Hmax hH hη1 hχ (hνa ν (by omega)) h h.2
  -- guard
  set g : ℝ := Cg * X ^ (-cg) with hgdef
  have hg0 : 0 ≤ g := by positivity
  have hwdm : ∀ h : Fin pc.base.H, pc.base.wd (pc.H - 1) ≤ pc.base.wd h := by
    intro h
    show pp.χ * (pp.χ ^ (2 * (pc.H - 1)) * pp.η1) * ν ≤ pp.χ * (pp.χ ^ (2 * (h : ℕ)) * pp.η1) * ν
    have hk' : (h : ℕ) ≤ pc.H - 1 := Nat.le_sub_one_of_lt h.2
    have : pp.χ ^ (2 * (pc.H - 1)) ≤ pp.χ ^ (2 * (h : ℕ)) :=
      pow_le_of_le_one' hχ.le hχ1 (Nat.mul_le_mul_left 2 hk')
    have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
    have : pp.χ * (pp.χ ^ (2 * (pc.H - 1)) * pp.η1) ≤ pp.χ * (pp.χ ^ (2 * (h : ℕ)) * pp.η1) := by
      apply mul_le_mul_of_nonneg_left _ hχ.le
      exact mul_le_mul_of_nonneg_right this hη1.le
    exact mul_le_mul_of_nonneg_right this hν0
  have hguard : ∀ k : Fin N, ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ Finset.range pc.xN,
      ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 *
        (((pc.base.ubox ×ˢ Finset.range pc.base.Y).filter (fun uy =>
          dist1 ((((Pk pc.P (kOf k1 k2 (s.lab k))).eval (pc.base.pos x M uy.1 uy.2) : ℤ) : ℝ) /
            (pc.b : ℝ) ^ (s.lo k)) ≤ ((pc.b : ℝ) ^ pc.ν) ^ (-c4))).card : ℝ) /
          ((∏ h : Fin pc.base.H, (pc.base.R h : ℝ)) * pc.base.Y) ≤ g := by
    intro k
    have hOKk := hOK k
    have hlo1 : (1.79 : ℝ) * ν ≤ s.lo k := by
      have h1 := hOKk.1
      have h2 := claimP_high_bands_deleted_bot_ge P (pp.at b ν K) ν (bands ν K) (tv b ν K) hB
        (s.band k) (s.band k).2
      have h3 : (0.9 : ℝ) * ν - 1 ≤ (Aex ν : ℝ) := by
        unfold Aex; have := Nat.sub_one_lt_floor ((0.9 : ℝ) * ν); linarith
      have h4 : ((2 * Aex ν : ℕ) : ℝ) ≤ s.lo k := by exact_mod_cast h2.trans h1
      push_cast at h4
      have h5 : (200 : ℝ) ≤ ν := by exact_mod_cast hν200
      linarith
    have hlo2 : (s.lo k : ℝ) + pc.base.wd (pc.H - 1) ≤ pc.top := by
      have h1 := hOKk.2.2.2.1
      have h2 := hOKk.2.2.1
      have h3 := claimP_high_bands_deleted_top_le P (pp.at b ν K) ν (bands ν K) (tv b ν K) hB
        (s.band k) (s.band k).2
      have h4 : (s.hi k : ℝ) ≤ pc.top := by exact_mod_cast h2.trans h3
      have h5 := hwdm (s.band k)
      linarith
    exact hg ν hνg K hK (s.lab k) (s.lo k) hlo1 hlo2
  -- hsmall
  have hsmall : ∀ i : Fin pc.base.H, (pc.base.R i : ℝ) + N * pc.base.G i ≤
      ((pc.b : ℝ) ^ pc.ν) ^ ((claimPQ_high_bands_deleted_b3 pc).Δ / 20) := by
    have hηh : ∀ h : ℕ, pc.base.η h ≤ pp.η1 := by
      intro h
      show pp.χ ^ (2 * h) * pp.η1 ≤ pp.η1
      have : pp.χ ^ (2 * h) ≤ 1 := pow_le_one₀ hχ.le hχ1
      nlinarith
    have hηh0 : ∀ h : ℕ, 0 ≤ pc.base.η h := fun h => by
      show 0 ≤ pp.χ ^ (2 * h) * pp.η1
      positivity
    have hXrn : 0 ≤ pc.base.Xr := hX0.le
    have hηΔ3' : pp.η1 ≤ Δ3 / 80 := hηΔ3
    have hRle : ∀ h : ℕ, (pc.base.R h : ℝ) ≤ X ^ (Δ3 / 80) := by
      intro h
      refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le hX1 ((hηh h).trans hηΔ3')
    have hGle : ∀ h : ℕ, (pc.base.G h : ℝ) ≤ X ^ (Δ3 / 80) := by
      intro h
      refine (Nat.floor_le (Real.rpow_nonneg hXrn _)).trans ?_
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by
        have := hηh h; have := hηh0 h; linarith)
    intro i
    have hNr : (N : ℝ) ≤ Nmax := by exact_mod_cast hN
    have h1 := hνs ν (by omega)
    have hsplit : X ^ (Δ3 / 20) = X ^ (Δ3 / 80) * X ^ (3 * Δ3 / 80) := by
      rw [← Real.rpow_add hX0]; congr 1; ring
    have h80 : 0 ≤ X ^ (Δ3 / 80) := by positivity
    rw [claimPQ_high_bands_deleted_b3_Δ]
    show (pc.base.R i : ℝ) + N * pc.base.G i ≤ X ^ (Δ3 / 20)
    rw [hsplit]
    calc (pc.base.R i : ℝ) + N * pc.base.G i ≤ X ^ (Δ3 / 80) + Nmax * X ^ (Δ3 / 80) := by
          have := hGle i
          have := hRle i
          nlinarith [Nat.cast_nonneg (α := ℝ) (pc.base.G i), Nat.cast_nonneg (α := ℝ) N]
      _ = X ^ (Δ3 / 80) * (1 + Nmax) := by ring
      _ ≤ X ^ (Δ3 / 80) * X ^ (3 * Δ3 / 80) := mul_le_mul_of_nonneg_left h1 h80
  -- cauchy step
  have hΔ32 : ((pc.b : ℝ) ^ pc.ν) ^ ((claimPQ_high_bands_deleted_b3 pc).Δ / 20) ≤
      ((pc.b : ℝ) ^ pc.ν) ^ (pc.base.Δ / 20) := by
    rw [claimPQ_high_bands_deleted_b3_Δ]
    show X ^ (Δ3 / 20) ≤ X ^ (Δ / 20)
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hCSq : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox,
      claimP_high_bands_deleted_CSP (QP[pc, k1, k2, s]) c4 := by
    intro k1 hk1 k2 hk2 x M hM hwt ii hh lo hi hlo hhi hw1 hw2 v hv uh huh ul hul y hy Δt hΔt htent hunm
    have hjw : Q2.jw pc x M k1 k2 ≠ 0 := hwt
    have hWx : (0 ≤ x ∧ x < (pc.xN : ℤ)) ∧ Q2.W pc 1 x M k1 k2 ≠ 0 := by
      unfold Q2.jw Q2.Wext at hjw
      by_cases hc : 0 ≤ x ∧ x < (pc.xN : ℤ)
      · rw [if_pos hc] at hjw
        exact ⟨hc, fun h => hjw (by rw [h]; simp)⟩
      · rw [if_neg hc] at hjw; simp at hjw
    have hM' : M ∈ Q2.Mset pc := by
      rw [← claimPQ_high_bands_deleted_Mset_eq pc k1 k2 (claimP_high_bands_deleted_lbOf s)]
      exact hM
    exact hcsν ν hνc K hK x hWx.1.1 hWx.1.2 M hM' k1 hk1 k2 hk2 hWx.2 ii hh lo hi hlo hhi hw1 hw2
      v (fun i => (hv i).trans hΔ32) uh (huh.trans hΔ32) ul hul y hy Δt hΔt htent hunm
  -- range
  have hrange := fun k1 hk1 k2 hk2 => claimPQ_high_bands_deleted_range pc hb Hmax Nmax hH hE
    (ha (tv b ν K) ht0 ht2).1 (ha (tv b ν K) ht0 ht2).2 hB hη1 hη1' hχ hχ1 hd hCPok r0 hr0
    (hνr1 ν (by omega)) (by have := hνr2 ν (by omega); rwa [Real.rpow_one] at this) hK1 hK.2
    hνone hN s.toSched k1 k2 hk1 hk2
  -- windows
  have hwin : ∀ k1 k2, pc.Xn ≤ aa k1 k2 ∧ aa' k1 k2 ≤ 2 * pc.b * pc.Xn := by
    intro k1 k2
    obtain ⟨h1, h2⟩ := haa k1 k2
    refine ⟨h1, ?_⟩
    have : 2 * b ^ (ν + 1) = 2 * b * b ^ ν := by ring
    show aa' k1 k2 ≤ 2 * b * b ^ ν
    omega
  -- the error
  have hXc : X ^ (-cg) ≤ X ^ (-c) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by simp only [neg_le_neg_iff]; exact min_le_left _ _)
  have hXη : X ^ (-(ηs / 2)) ≤ X ^ (-c) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by simp only [neg_le_neg_iff]; exact min_le_right _ _)
  have hXc0 : 0 ≤ X ^ (-c) := by positivity
  have hEbd : 2 * (2 : ℝ) ^ N * (g + 4 * N * (Hmax * ε)) + 32 * ε ≤ C' * X ^ (-c) := by
    have hNr : (N : ℝ) ≤ Nmax := by exact_mod_cast hN
    have h2N : (2 : ℝ) ^ N ≤ 2 ^ Nmax := pow_le_pow_right₀ (by norm_num) hN
    have hg' : g ≤ Cg * X ^ (-c) := mul_le_mul_of_nonneg_left hXc hCg
    have hε' : ε ≤ 2 * X ^ (-c) := by rw [hε]; linarith
    have hH0 : (0 : ℝ) ≤ Hmax := Nat.cast_nonneg _
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have e1 : 4 * (N : ℝ) * (Hmax * ε) ≤ 8 * Nmax * Hmax * X ^ (-c) := by
      have := mul_le_mul_of_nonneg_left hε' (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hN0) hH0)
      have h3 : 4 * (N : ℝ) * Hmax * (2 * X ^ (-c)) ≤ 4 * Nmax * Hmax * (2 * X ^ (-c)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hH0
        linarith
      nlinarith
    have e2 : g + 4 * N * (Hmax * ε) ≤ (Cg + 8 * Nmax * Hmax) * X ^ (-c) := by nlinarith
    have e3 : 2 * (2 : ℝ) ^ N * (g + 4 * N * (Hmax * ε)) ≤ 2 * 2 ^ Nmax * ((Cg + 8 * Nmax * Hmax) * X ^ (-c)) := by
      apply mul_le_mul (by linarith) e2 (by positivity) (by positivity)
    rw [hC']
    nlinarith
  have hE1 : C' * X ^ (-c) ≤ 1 := hνs2 ν (by omega)
  obtain ⟨hmain, hm0, hm2, ht0'⟩ := claimPQ_high_bands_deleted_scale pc hb s hOK hINT hR hG hY hmass2
    ε hε0 hεr Hmax hH c4 g hg0 hguard hsmall hCSq hrange γ Rf aa aa' hwin (C' * X ^ (-c)) hEbd hE1
  have hlift := claim_high_bands_deleted_lift _ _ hm0 hm2 le_rfl N Nmax hN
  have hGN : claim_high_bands_deleted_G 2 N ≤ GG := claim_high_bands_deleted_G_mono 2 (by norm_num) hN
  have hE0' : 0 ≤ C' * X ^ (-c) := by positivity
  calc Q2.model pc γ Rf aa aa' ^ (2 ^ Nmax) ≤ 2 ^ (2 ^ Nmax) * Q2.model pc γ Rf aa aa' ^ (2 ^ N) := hlift
    _ ≤ 2 ^ (2 ^ Nmax) * (claim_high_bands_deleted_G 2 N * (Q2.term pc s γ Rf + C' * X ^ (-c))) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ ≤ 2 ^ (2 ^ Nmax) * (GG * (Q2.term pc s γ Rf + C' * X ^ (-c))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hGN (by positivity)
    _ ≤ _ := by
        have h1 : 0 ≤ (2 : ℝ) ^ (2 ^ Nmax) * GG := by positivity
        have h2 : Q2.term pc s γ Rf ≤ (1 + C') * Q2.term pc s γ Rf := by nlinarith
        have h3 : C' * X ^ (-c) ≤ (1 + C') * X ^ (-c) := by nlinarith
        have := mul_le_mul_of_nonneg_left (add_le_add h2 h3) h1
        nlinarith

example : type_of% @claimPQ_high_bands_deleted_of =
    (claimPQ_mass → claimPQ_guard → claimPQ_cauchy_step → claimPQ_high_bands_deleted) := rfl


end

end H4.IntPQ
