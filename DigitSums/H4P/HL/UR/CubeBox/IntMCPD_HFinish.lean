import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_HSched
import DigitSums.H4P.HL.UR.CubeBox.IntMCHighC
import DigitSums.H4P.HL.UR.CubeBox.IntMCBlock

/-!
# App. G, pairs (`d ≥ 3`): `HFinishMCPP` (after all steps only the digits below `2A` remain)

Port of `hFinishMC_holds` / the public `claimP_high_bands_deleted_finish_ct` to the pair corner
family.

* `PH.rangePP`: the label arguments `k_i (z + r)` with `z = z_ω + Q y` a sample position of
  `x ∈ [X, 2bX)` and `|r| ≤ X/4` satisfy `0 ≤ P(k_i (z + r)) < b^{top}` (the public
  `claimP_high_bands_deleted_range` with the offset `r`; `k_i (z + r) ≤ 8bKX ≤ 16b²X^{1+t}`,
  so `CPOKP` covers it: no `C_P⁺` correction);
* `PH.FdPP_full`: when for every label `(i, ι)` the deleted words tile `[2A, top)` and the values
  lie in `[0, b^{top})`, the phase `FdPP` (all `N` steps) is `FlowF` (digit tiling per label);
* **`hFinishMCPP_holds : HFinishMCPP b d γ q u`** (PROVED, `b ≥ 2`, `d ≥ 3`, `u > 0`; `η = 1/2`,
  equality `PhiPP N N H = termPP`).
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPD

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

namespace PH

set_option maxHeartbeats 2000000 in
theorem rangePP (pc : PCtx) (hb : 2 ≤ pc.b)
    (Hmax Nmax : ℕ) (hH : pc.H ≤ Hmax) (hE : HaightOK pc.P.natDegree pc.pr.m pc.pr.E)
    (ha1 : lam pc.P.natDegree ≤ pc.pr.a0) (ha2 : pc.pr.a0 ≤ 2 * lam pc.P.natDegree)
    (hB : BandsOKP pc.P pc.pr pc.ν pc.t pc.bd)
    (hη1 : 0 < pc.pr.η1) (hη1' : pc.pr.η1 ≤ 1 / 100) (hχ : 0 < pc.pr.χ) (hχ1 : pc.pr.χ ≤ 1)
    (hd : 3 ≤ pc.P.natDegree)
    (hCP : CPOKP pc.b pc.P pc.pr.CP) (r0 : ℝ) (hr0 : ∀ n : ℤ, r0 ≤ n → 0 ≤ pc.P.eval n)
    (hνa : 2 * (2 * (Hmax : ℝ) + 2 * Nmax + 1) ≤ ((pc.b : ℝ) ^ pc.ν) ^ (0.09 : ℝ))
    (hνr : 4 * |r0| ≤ (pc.b : ℝ) ^ pc.ν) (hK1 : 1 ≤ pc.K) (hKX : pc.K ≤ pc.b ^ (pc.ν + 1))
    (hν1 : 1 ≤ pc.ν) {N : ℕ} (hN : N ≤ Nmax) (s : Sched pc.base.H N) (k1 k2 : ℕ)
    (hk1 : k1 ∈ pc.kbox) (hk2 : k2 ∈ pc.kbox) :
    ∀ x ∈ Finset.Ico (pc.Xn : ℤ) (2 * pc.b * pc.Xn), ∀ M ∈ pc.base.Mset, ∀ u ∈ pc.base.ubox,
      ∀ t ∈ pc.base.tbox s, ∀ t' ∈ pc.base.tbox s, ∀ ω : Fin N → Bool, ∀ y < pc.base.Y,
      ∀ i : Bool, ∀ r : ℤ, |(r : ℝ)| ≤ (pc.b : ℝ) ^ pc.ν / 4 →
        0 ≤ pc.P.eval ((kOf k1 k2 i : ℤ) *
            (pc.base.zc s x M u t t' ω + (pc.base.Q : ℤ) * y + r)) ∧
        pc.P.eval ((kOf k1 k2 i : ℤ) * (pc.base.zc s x M u t t' ω + (pc.base.Q : ℤ) * y + r))
          < (pc.b : ℤ) ^ pc.top := by
  set b := pc.b with hbdef
  set ν := pc.ν with hνdef
  set d := pc.P.natDegree with hdd
  set η1 := pc.pr.η1 with hη1def
  set χ := pc.pr.χ with hχdef
  intro x hx M hM u hu t ht t' ht' ω y hy i r hrr
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  -- exponents
  have hlam : lam d ≤ 1 / 3000 := by
    unfold lam
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hlam0 : 0 ≤ lam d := by unfold lam; positivity
  have hmu : mu d ≤ 1 / 20 := by
    unfold mu; split_ifs
    · norm_num
    · linarith
  have hmu0 : 0 ≤ mu d := by unfold mu; split_ifs <;> [norm_num; exact hlam0]
  set e1 : ℝ := 3 * lam d + mu d with he1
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
    have hMle : (M : ℝ) ≤ 2 * X ^ (mu d) := by
      have := (Finset.mem_Icc.1 hM).2
      have h2 : (0 : ℝ) ≤ 2 * X ^ (mu d) := by positivity
      exact (Nat.cast_le.2 this).trans (Nat.floor_le h2)
    show (((b : ℤ) ^ (pc.bd.a h) * (M : ℤ) : ℤ) : ℝ) ≤ 2 * X ^ e1
    push_cast
    rw [he1, Real.rpow_add hX0]
    calc (b : ℝ) ^ (pc.bd.a h) * M ≤ X ^ (3 * lam d) * (2 * X ^ (mu d)) :=
          mul_le_mul hbp hMle (by positivity) (by positivity)
      _ = 2 * (X ^ (3 * lam d) * X ^ (mu d)) := by ring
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
  set n' : ℤ := n + r with hn'
  have hn'1 : X / 4 ≤ (n' : ℝ) := by
    have e : (n' : ℝ) = (n : ℝ) + r := by rw [hn']; push_cast; ring
    have := (abs_le.1 hrr).1; rw [e]; linarith
  have hn'2 : (n' : ℝ) ≤ 4 * b * X := by
    have e : (n' : ℝ) = (n : ℝ) + r := by rw [hn']; push_cast; ring
    have := (abs_le.1 hrr).2; rw [e]; nlinarith
  -- the label
  set kk : ℕ := kOf k1 k2 i with hkk
  have hkb : kk ∈ pc.kbox := by
    simp only [hkk, kOf]; split_ifs
    · exact hk2
    · exact hk1
  obtain ⟨hkK1, hkK2⟩ := Finset.mem_Ico.1 hkb
  have hkr : (1 : ℝ) ≤ kk := by exact_mod_cast (show 1 ≤ kk by omega)
  have hn0r : (0 : ℝ) ≤ n' := by linarith
  have hkn1 : (n' : ℝ) ≤ ((kk : ℤ) * n' : ℤ) := by
    push_cast; nlinarith
  have hpos : 0 ≤ pc.P.eval ((kk : ℤ) * n') := by
    apply hr0
    have : r0 ≤ |r0| := le_abs_self _
    linarith
  show 0 ≤ pc.P.eval ((kk : ℤ) * n') ∧ pc.P.eval ((kk : ℤ) * n') < (pc.b : ℤ) ^ pc.top
  refine ⟨hpos, ?_⟩
  -- the upper edge
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hν1 hK1 hKX
  have hXt : X ^ (tv b ν pc.K) = pc.K := by
    unfold tv
    have hXne : X ≠ 1 := by
      have : (b : ℝ) ^ 1 ≤ X := pow_le_pow_right₀ hb1.le hν1
      intro h; rw [h, pow_one] at this; linarith
    exact Real.rpow_logb hX0 hXne (by exact_mod_cast (show 0 < pc.K by omega))
  have hkn0 : 0 ≤ (kk : ℤ) * n' := by
    have : (0 : ℝ) ≤ ((kk : ℤ) * n' : ℤ) := by linarith
    exact_mod_cast this
  have hkn2 : (((kk : ℤ) * n' : ℤ) : ℝ) ≤ 16 * (b : ℝ) ^ 2 * ((b : ℝ) ^ ν) ^ (1 + tv b ν pc.K) := by
    rw [Real.rpow_add hX0, Real.rpow_one, hXt]
    have hk2' : (kk : ℝ) ≤ 2 * pc.K := by exact_mod_cast hkK2.le
    have hK0 : (0 : ℝ) ≤ pc.K := Nat.cast_nonneg _
    push_cast
    calc (kk : ℝ) * n' ≤ (2 * pc.K) * (4 * b * X) := mul_le_mul hk2' hn'2 hn0r (by positivity)
      _ = 8 * b * (X * pc.K) := by ring
      _ ≤ 16 * (b : ℝ) ^ 2 * (X * pc.K) := by
          have h1 : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
          have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hX0.le hK0)
          have h3 : (0 : ℝ) ≤ (b : ℝ) ^ 2 * (X * pc.K) := by positivity
          nlinarith
  have := hCP ν (tv b ν pc.K) ht0 _ hkn0 hkn2
  exact lt_of_le_of_lt (le_abs_self _) this


theorem word_nonneg' (b : ℕ) (hb : 1 ≤ b) (l p : ℕ) (A : ℤ) : 0 ≤ H4.word b l p A := by
  unfold H4.word
  exact Int.emod_nonneg _ (pow_ne_zero _ (by exact_mod_cast (by omega : b ≠ 0)))

/-- all words deleted: the pair corner-family phase is its low part. -/
theorem FdPP_full (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (hb : 2 ≤ pc.b) {N : ℕ}
    (s : PMSched pc.H N q) (ω : Fin N → Bool) (γ : ℝ) (ε : (Fin q → Bool) → ℕ) (Rp : ℝ[X])
    (k1 k2 : ℕ) (z : ℤ)
    (hW1 : ∀ lb, ∀ w ∈ delsPP pc s N ω lb, 2 * pc.base.A ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ pc.top)
    (hW2 : ∀ lb, ∀ n : ℕ, 2 * pc.base.A ≤ n → n < pc.top →
      ∃! w : ℕ × ℕ, w ∈ delsPP pc s N ω lb ∧ w.1 ≤ n ∧ n < w.2)
    (hV : ∀ i : Bool, ∀ ι, 0 ≤ pc.P.eval ((kOf k1 k2 i : ℤ) * (z + ρ ι)) ∧
      pc.P.eval ((kOf k1 k2 i : ℤ) * (z + ρ ι)) < (pc.b : ℤ) ^ pc.top) :
    FdPP pc ρ s N ω γ ε Rp k1 k2 z = PMC.FlowF pc ρ γ ε Rp k1 k2 z := by
  unfold FdPP PMC.FpF PMC.FlowF
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun ι _ => ?_
  rw [← conjPow_mul]
  congr 1
  obtain ⟨h0a, h1a⟩ := hV false ι
  obtain ⟨h0b, h1b⟩ := hV true ι
  simp only [kOf, ite_false, ite_true, Bool.false_eq_true] at h0a h1a h0b h1b
  have hbne : (pc.b : ℤ) ^ (2 * pc.base.A) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (by omega : pc.b ≠ 0))
  have hmoda : 0 ≤ pc.P.eval ((k1 : ℤ) * (z + ρ ι)) % (pc.b : ℤ) ^ (2 * pc.base.A) :=
    Int.emod_nonneg _ hbne
  have hmodb : 0 ≤ pc.P.eval ((k2 : ℤ) * (z + ρ ι)) % (pc.b : ℤ) ^ (2 * pc.base.A) :=
    Int.emod_nonneg _ hbne
  have ta := claim_high_bands_deleted_sb_tile pc.b hb _ h0a (2 * pc.base.A) _ h1a _
    (hW1 (false, ι)) (hW2 (false, ι))
  have tb := claim_high_bands_deleted_sb_tile pc.b hb _ h0b (2 * pc.base.A) _ h1b _
    (hW1 (true, ι)) (hW2 (true, ι))
  have hsw : ∀ (D : Finset (ℕ × ℕ)) (A : ℤ),
      ∑ w ∈ D, (sb pc.b (H4.word pc.b w.1 w.2 A) : ℝ) =
        ∑ w ∈ D, (H4.Spec.sb pc.b (H4.word pc.b w.1 w.2 A) : ℝ) := fun D A =>
    Finset.sum_congr rfl fun w _ => by
      rw [sb_cube_eq _ _ (word_nonneg' pc.b (by omega) _ _ _)]
  rw [e_eq_spec, e_eq_spec, e_eq_spec, claim_high_bands_deleted_e_add, hsw, hsw,
    sb_cube_eq _ _ h0a, sb_cube_eq _ _ h0b, sb_cube_eq _ _ hmoda, sb_cube_eq _ _ hmodb, ta, tb]
  congr 1; ring

end PH


/-- the small-parameter facts used by the finish, over `PRegimeUP`. -/
theorem paramsUP2 (d : ℕ) (hd : 3 ≤ d) :
    PRegimeUP d (fun pp => 0 < pp.η1 ∧ pp.η1 ≤ 2 * lam d / (pp.m : ℝ) ^ pp.k / 80 ∧
      0 < pp.χ ∧ pp.χ ≤ 1 ∧ HaightOK d pp.m pp.E ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ 2 → lam d ≤ pp.a0 s ∧ pp.a0 s ≤ 2 * lam d)) := by
  intro m E hE a0 c0 l' ha hc0
  have hm : (0 : ℝ) < m := by exact_mod_cast hE.1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨0, fun k _ _ => ⟨2 * lam d / (m : ℝ) ^ k / 80, ?_,
    fun η1 h1 h2 => ⟨1, one_pos, fun χ h3 h4 => ⟨h1, h2.le, h3, h4.le, hE,
      fun s h0 h2' => ⟨(ha s h0 h2').1, (ha s h0 h2').2.1⟩⟩⟩⟩⟩
  have : 0 < lam d := by unfold lam; positivity
  positivity

set_option maxHeartbeats 4000000 in
/-- **`HFinishMCPP` PROVED** (`b ≥ 2`, `d ≥ 3`, `u > 0`; `η = 1/2`). -/
theorem hFinishMCPP_holds (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (γ : ℝ) (q : ℕ) (u : ℝ)
    (hu : 0 < u) : HFinishMCPP b d γ q u := by
  refine pregimeUP_mono (paramsUP2 d hd) ?_
  rintro pp ⟨hη1, hηΔ, hχ, hχ1, hE, ha⟩
  refine ⟨1 / 2, by norm_num, ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands Nmax
  subst hPd
  have hd0 : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  have hm1 : (1 : ℝ) ≤ pp.m := by exact_mod_cast hE.1
  set Δ : ℝ := 2 * lam P.natDegree / (pp.m : ℝ) ^ pp.k with hΔdef
  have hΔ : 0 < Δ := by rw [hΔdef]; unfold lam; positivity
  have hΔle : Δ ≤ 1 / 1500 := by
    have hmk : (1 : ℝ) ≤ (pp.m : ℝ) ^ pp.k := one_le_pow₀ hm1
    have hl : lam P.natDegree ≤ 1 / 3000 := by
      unfold lam
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (3 : ℝ) ≤ P.natDegree := by exact_mod_cast hd
      nlinarith
    have hl0 : 0 ≤ lam P.natDegree := by unfold lam; positivity
    rw [hΔdef, div_le_iff₀ (by positivity)]
    nlinarith
  have hη1' : pp.η1 ≤ 1 / 100 := by
    have : pp.η1 ≤ Δ / 80 := hηΔ
    linarith
  set Hmax : ℕ := ⌈4 * (3 * (P.natDegree : ℝ) + 3) / Δ⌉₊ with hHmax
  obtain ⟨r0, hr0⟩ := claim_high_bands_deleted_P_nonneg P (by omega) hlead
  obtain ⟨νa, hνa⟩ := claimP_high_bands_deleted_tend b hb 0.09 (by norm_num)
    (2 * (2 * (Hmax : ℝ) + 2 * Nmax + 1))
  obtain ⟨νr, hνr⟩ := claimP_high_bands_deleted_tend b hb 1 one_pos (4 * |r0|)
  obtain ⟨νs, hνs⟩ := claimP_high_bands_deleted_tend b hb (1 / 2) (by norm_num) 4
  refine ⟨ν1 + CP + 1 + νa + νr + νs, fun ν hν K hK Rf ρ hFam ε N hN s hsOK hsINT => ?_⟩
  have hν1 : ν1 ≤ ν := by omega
  have hνone : 1 ≤ ν := by omega
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hB : BandsOKP pc.P pc.pr pc.ν pc.t pc.bd := hbands ν hν1 K hK
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone hK1 hK.2
  have hH : pc.H ≤ Hmax :=
    claimP_high_bands_deleted_Hbound P hd ((pwithCP pp CP).at b ν K) hE.1 ν (tv b ν K) ht0 ht2
      (bands ν K) hB (by show CP ≤ ν; omega) hνone
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hX1 : 1 ≤ X := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
  have hX0 : 0 < X := by linarith
  have hsq : X = X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hX0]; norm_num
  have hs4 := hνs ν (by omega)
  have hsqrt0 : 0 ≤ X ^ (1 / 2 : ℝ) := by positivity
  have hρ4 : X ^ (1 / 2 : ℝ) ≤ X / 4 := by nlinarith
  have hρι : ∀ ι, |((ρ ι : ℤ) : ℝ)| ≤ (pc.b : ℝ) ^ pc.ν / 4 := by
    intro ι
    have := hFam.2 ι
    rw [Int.cast_abs] at this
    exact this.trans hρ4
  have hrange := fun k1 hk1 k2 hk2 => PH.rangePP pc hb Hmax Nmax hH hE
    (ha (tv b ν K) ht0 ht2).1 (ha (tv b ν K) ht0 ht2).2 hB hη1 hη1' hχ hχ1 hd hCP r0 hr0
    (hνa ν (by omega)) (by have := hνr ν (by omega); rwa [Real.rpow_one] at this) hK1 hK.2
    hνone hN s.toSched k1 k2 hk1 hk2
  have hbct : 2 ≤ pc.b := hb
  apply le_of_eq
  unfold PH.PhiPP PMC.termPP
  apply Finset.sum_congr rfl; intro k1 hk1
  apply Finset.sum_congr rfl; intro k2 hk2
  apply Finset.sum_congr rfl; intro x hx'
  have hx : (x : ℤ) ∈ Finset.Ico (pc.Xn : ℤ) (2 * pc.b * pc.Xn) := by
    rw [Finset.mem_Ico]
    have := Finset.mem_Ico.1 hx'
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  apply Finset.sum_congr rfl; intro M hM
  apply Finset.sum_congr rfl; intro u' hu'
  apply Finset.sum_congr rfl; intro t ht
  apply Finset.sum_congr rfl; intro t' ht'
  have hlaw : PH.lawKPP pc ρ s N x M k1 k2 u' t t' = PMC.lawWPP pc ρ s x M k1 k2 u' t t' := by
    unfold PH.lawKPP PMC.lawWPP
    exact congrArg (HMul.hMul _) (Finset.prod_congr rfl fun i _ => if_pos i.2)
  have hT : claim_high_bands_deleted_T pc.base pc.H u' = {u'} := by
    rw [claim_high_bands_deleted_T_eq pc.base pc.H u' hu']
    rw [show (fun h : Fin pc.base.H => if (h : ℕ) < pc.H then ({u' h} : Finset ℕ)
        else Finset.range (pc.base.R h)) = fun h => {u' h} from funext fun h => if_pos h.2]
    exact Fintype.piFinset_singleton u'
  have hPc : claim_high_bands_deleted_Pc pc.base pc.H = 1 := by
    unfold claim_high_bands_deleted_Pc
    exact Finset.prod_eq_one fun h _ => if_neg (Nat.not_le.2 h.2)
  have hω : (Finset.univ.filter fun ω : Fin N → Bool => ∀ i : Fin N, N ≤ (i : ℕ) → ω i = false)
      = Finset.univ := Finset.filter_true_of_mem fun ω _ i hi => absurd i.2 (by omega)
  have hinner : PH.innerPP pc ρ s N N pc.H γ ε (Rf k1 k2) x M k1 k2 u' t t' =
      ((pc.base.Y : ℂ))⁻¹ * ∑ y ∈ Finset.range pc.base.Y,
        ∏ ω : Fin N → Bool, H4.cpow ω
          (PMC.FlowF pc ρ γ ε (Rf k1 k2) k1 k2
            (pc.base.zc s.toSched x M u' t t' ω + (pc.base.Q : ℤ) * y)) := by
    rw [PH.innerPP_eq, hT, Finset.sum_singleton, hPc, one_mul]
    unfold PH.SPP
    rw [hω]
    push_cast
    refine congrArg (HMul.hMul _)
      (Finset.sum_congr rfl fun y hy => Finset.prod_congr rfl fun ω _ => ?_)
    rw [PH.FdPP_full pc ρ hbct s ω γ ε (Rf k1 k2) k1 k2 _ (fun lb => (hsINT.2.2 ω lb).1)
      (fun lb => (hsINT.2.2 ω lb).2)
      (fun i ι => hrange k1 hk1 k2 hk2 x hx M hM u' hu' t ht t' ht' ω y
        (Finset.mem_range.1 hy) i (ρ ι) (hρι ι))]
  rw [hlaw, hinner]
  rfl

end

end H4P.HL.UR.DC.IntMCPD

#print axioms H4P.HL.UR.DC.IntMCPD.PH.rangePP
#print axioms H4P.HL.UR.DC.IntMCPD.PH.FdPP_full
#print axioms H4P.HL.UR.DC.IntMCPD.hFinishMCPP_holds
