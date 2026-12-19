import Mathlib
import DigitSums.H1A.ColumnFinalMain

/-!
# `prop:sampler`, proved (`ColumnFinalProof`)

`colLambda : samplerLambdaAt colW colK`, hence `BilinearEquidistExists` and `prop_sampler`.
-/

namespace ColumnCS

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs D40dSampler H1ADivisor H1AVaughan
open scoped BigOperators ComplexConjugate

noncomputable section

/-- Disjointness of the nonempty blocks of a partition. -/
lemma disj_of_partition {n b : ℕ} {lo hi : Fin b → ℕ} (hhi : ∀ j, hi j ≤ n)
    (hpart : ∀ i : Fin n, ∃! j : Fin b, lo j ≤ i.val ∧ i.val < hi j) :
    ∀ j j', j ≠ j' → lo j < hi j → lo j' < hi j' → hi j ≤ lo j' ∨ hi j' ≤ lo j := by
  intro j j' hne h1 h2
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2⟩ := hcon
  set i := max (lo j) (lo j')
  have hi1 : i < hi j := max_lt h1 c1
  have hi2 : i < hi j' := max_lt c2 h2
  have hin : i < n := lt_of_lt_of_le hi1 (hhi j)
  obtain ⟨j0, _, huniq⟩ := hpart ⟨i, hin⟩
  have e1 := huniq j ⟨le_max_left _ _, hi1⟩
  have e2 := huniq j' ⟨le_max_right _ _, hi2⟩
  exact hne (e1.trans e2.symm)

set_option maxHeartbeats 8000000 in
/-- **The large-`n` case of the `Λ` branch.** -/
theorem large_case (D mκ b₀ S : ℕ) (hD : 2 ≤ D) (n b l : ℕ) (lo hi : Fin b → ℕ)
    (hb : b ≤ b₀) (hl : 1 ≤ l)
    (hlw : (l : ℝ) ≤ 1 / ((colWf D mκ : ℝ) + 1) * (n : ℝ) + 1) (h2l : 2 * l ≤ n)
    (hpart_bd : ∀ j : Fin b, lo j ≤ hi j ∧ hi j ≤ n ∧
      ((hi j - lo j : ℕ) : ℝ) ≤ 1 / ((colWf D mκ : ℝ) + 1) * (n : ℝ) + 1)
    (hpart_uniq : ∀ i : Fin n, ∃! j : Fin b, lo j ≤ i.val ∧ i.val < hi j)
    (E : ℕ → ℂ) (M₀ M u : ℝ) (hM₀ : 0 ≤ M₀) (hM : 0 ≤ M) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hE_bd : ∀ m ∈ range (2 ^ n), m % 2 = 1 → ‖E m‖ ≤ M₀)
    (hE_decomp : ∀ z ∈ cells n l,
          ∃ (ι : Finset ℕ) (coeff : ℕ → ℂ)
            (distT : ℕ → BlockTable lo hi)
            (numOther : ℕ → ℕ)
            (otherT : ∀ α : ℕ, Fin (numOther α) → BlockTable lo hi),
            (∑ α ∈ ι, ‖coeff α‖ ≤ M) ∧
            (∀ α ∈ ι,
              1 ≤ (distT α).t ∧
              BlockTableValid D (distT α) ∧
              (1 + numOther α ≤ S / 2) ∧
              (∀ r : Fin (distT α).t,
                let j := (distT α).idx r
                lo j < hi j ∧
                (1 / ((mκ : ℝ) + 5)) * (n : ℝ) ≤ (lo j : ℝ) ∧
                (hi j : ℝ) ≤ (1 - 1 / ((mκ : ℝ) + 5)) * (n : ℝ)) ∧
              (∀ q : Fin (numOther α),
                BlockTableValid D (otherT α q) ∧
                ∃ r : Fin (distT α).t,
                  ∀ r' : Fin (otherT α q).t, (otherT α q).idx r' ≠ (distT α).idx r) ∧
              (∀ s : Fin (distT α).t → ℕ,
                (∀ r, 2 ≤ s r ∧ s r ≤ S + 2 * D) →
                cartesianBoxNorm (fun r => hi ((distT α).idx r) - lo ((distT α).idx r))
                  s (distT α).val ≤ u)) ∧
            (∀ m ∈ range (2 ^ n), m % 2 = 1 → label n l m = z →
              E m = ∑ α ∈ ι, coeff α * evalBlockTable (distT α) m *
                ∏ q : Fin (numOther α), evalBlockTable (otherT α q) m))
    (L U : ℕ) (hL : 1 ≤ L)
    (hbig : (colKf D mκ b₀ S : ℝ) + 1 < n) :
    ‖(∑ m ∈ (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1),
        ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * E m) / (2 : ℂ) ^ n‖ ≤
      ((colKf D mκ b₀ S : ℝ) + 1) * (n : ℝ) ^ ((colKf D mκ b₀ S : ℝ) + 1) *
        (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / ((colKf D mκ b₀ S : ℝ) + 1))) := by
  -- constants
  set Wd : ℕ := colWf D mκ + 1 with hWd
  have hWdR : ((colWf D mκ : ℝ) + 1) = (Wd : ℝ) := by rw [hWd]; push_cast; ring
  rw [hWdR] at hlw
  simp only [hWdR] at hpart_bd
  have hWd1 : 1 ≤ Wd := by omega
  have hWdpos : (0 : ℝ) < Wd := by exact_mod_cast hWd1
  set w : ℝ := 1 / (Wd : ℝ) with hw
  have hKn : colKf D mκ b₀ S + 1 < n := by exact_mod_cast hbig
  have hK1 : colKfin D b₀ S * 3 ^ (2 * b₀ + 5) ≤ colKf D mκ b₀ S := by unfold colKf; omega
  have hK2 : 2 * b₀ + 5 ≤ colKf D mκ b₀ S := by unfold colKf; omega
  have hK3 : Wd * 2 ^ (S + 2 * D + 2) ≤ colKf D mκ b₀ S := by rw [hWd]; unfold colKf; omega
  have hK4 : 2 * cA0 D * (mκ + 5) ≤ colKf D mκ b₀ S := by unfold colKf; omega
  have hK5 : (S + 4 * D + 13) * Wd ≤ colKf D mκ b₀ S := by rw [hWd]; unfold colKf; omega
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  -- β
  have hwn0 : 0 ≤ w * n := by positivity
  set β : ℕ := ⌊w * n⌋₊ + 1 with hβdef
  have hβ1 : (β : ℝ) ≤ w * n + 1 := by
    rw [hβdef]; push_cast; linarith [Nat.floor_le hwn0]
  have hβ2 : w * n < β := by rw [hβdef]; push_cast; exact Nat.lt_floor_add_one _
  have hβblk : ∀ j, hi j - lo j ≤ β := by
    intro j
    have h := (hpart_bd j).2.2
    have : ((hi j - lo j : ℕ) : ℝ) < β + 1 := by linarith
    have : hi j - lo j < β + 1 := by exact_mod_cast this
    omega
  have hlβ : l ≤ β := by
    have : (l : ℝ) < β + 1 := by linarith
    have : l < β + 1 := by exact_mod_cast this
    omega
  set W₀ : ℕ := 2 * D * β + 2 * (2 * D) + 8 with hW₀def
  let P : ColGeom := ⟨b, lo, hi, n, l, 12 * D + 44, W₀, β, (fun j => (hpart_bd j).1),
    (fun j => (hpart_bd j).2.1), hβblk, 2 * D, (by rw [hW₀def]; omega)⟩
  have hPE : P.E = 6 * D + 14 := by show 3 * (2 * D) + 14 = _; ring
  have hPX : P.X = 6 * D + 20 := by show 3 * (2 * D) + 20 = _; ring
  have hPF : P.F = 8 * D + 16 := by show 4 * (2 * D) + 16 = _; ring
  set Wm : ℕ := cG D * W₀ with hWm
  have hPW : P.Wmax = Wm := by show (12 * D + 44 + 2) ^ (2 * D + 4) * W₀ = _; rw [hWm]; unfold cG; ring_nf
  have hcG1 : 1 ≤ cG D := by unfold cG; exact Nat.one_le_pow _ _ (by omega)
  have hW₀Wm : W₀ ≤ Wm := by rw [hWm]; exact Nat.le_mul_of_pos_left _ hcG1
  have hβW₀ : β ≤ W₀ := by
    have : β ≤ 2 * D * β := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hlW : l ≤ W₀ := hlβ.trans hβW₀
  -- the master inequality
  set T : ℕ := cC D * Wm + (24 * D + 51) with hT
  have hk : (0 : ℝ) < (mκ : ℝ) + 5 := by positivity
  have hTR : (T : ℝ) < 1 / ((mκ : ℝ) + 5) * n := by
    have e1 : (T : ℝ) = (cC D * cG D : ℕ) * ((2 * D : ℕ) * (β : ℝ)) +
        ((cC D * cG D * (4 * D + 8) + (24 * D + 51) : ℕ) : ℝ) := by
      rw [hT, hWm, hW₀def]; push_cast; ring
    have hcc : (0 : ℝ) ≤ (cC D * cG D : ℕ) := by positivity
    have e2 : (T : ℝ) ≤ (cA1 D : ℝ) * w * n + cA0 D := by
      rw [e1]
      have : ((2 * D : ℕ) : ℝ) * (β : ℝ) ≤ ((2 * D : ℕ) : ℝ) * (w * n + 1) :=
        mul_le_mul_of_nonneg_left hβ1 (by positivity)
      have h3 := mul_le_mul_of_nonneg_left this hcc
      have e3 : (cA1 D : ℝ) * w * n + cA0 D = (cC D * cG D : ℕ) * (((2 * D : ℕ) : ℝ) * (w * n + 1)) +
          ((cC D * cG D * (4 * D + 8) + (24 * D + 51) : ℕ) : ℝ) := by
        unfold cA1 cA0; push_cast; ring
      rw [e3]; linarith
    have e4 : (cA1 D : ℝ) * w ≤ 1 / (2 * ((mκ : ℝ) + 5)) := by
      rw [hw, mul_one_div, div_le_div_iff₀ hWdpos (by positivity)]
      have hWdv : (Wd : ℝ) = 2 * (cA1 D : ℝ) * ((mκ : ℝ) + 5) + 1 := by
        rw [hWd]; unfold colWf; push_cast; ring
      rw [hWdv]
      have : (cA1 D : ℝ) * (2 * ((mκ : ℝ) + 5)) = 2 * (cA1 D : ℝ) * ((mκ : ℝ) + 5) := by ring
      linarith
    have e5 : (cA0 D : ℝ) < n / (2 * ((mκ : ℝ) + 5)) := by
      rw [lt_div_iff₀ (by positivity)]
      have : ((2 * cA0 D * (mκ + 5) : ℕ) : ℝ) < n := by
        have : 2 * cA0 D * (mκ + 5) < n := by omega
        exact_mod_cast this
      push_cast at this; linarith
    have e6 : (cA1 D : ℝ) * w * n ≤ 1 / (2 * ((mκ : ℝ) + 5)) * n :=
      mul_le_mul_of_nonneg_right e4 (by positivity)
    have e7 : 1 / (2 * ((mκ : ℝ) + 5)) * n + n / (2 * ((mκ : ℝ) + 5)) = 1 / ((mκ : ℝ) + 5) * n := by
      field_simp; ring
    linarith
  have hκ1 : 1 / ((mκ : ℝ) + 5) ≤ 1 := by
    rw [div_le_one hk]; have : (0 : ℝ) ≤ mκ := by positivity
    linarith
  have hTn : T < n := by
    have : (T : ℝ) < n := lt_of_lt_of_le hTR (mul_le_of_le_one_left (by positivity) hκ1)
    exact_mod_cast this
  -- linearised forms
  have eDW : ∀ c d : ℕ, (c * D + d) * Wm = c * (D * Wm) + d * Wm := fun c d => by ring
  have eT : T = 30 * (D * Wm) + 95 * Wm + 24 * D + 51 := by rw [hT]; unfold cC; ring
  have hΓWm : P.Γ * P.Wmax < n := by
    rw [hPW]; show (12 * D + 44) * Wm < n
    rw [eDW]; omega
  set uE : ℕ := (P.E + 1) * P.Wmax + P.F with huE
  set Lam0 : ℕ := (P.E + P.X + 1) * P.Wmax + P.F + 1 with hLam0
  set vE : ℕ := 3 * P.l + Lam0 + P.W₀ + P.l + 1 with hvE
  have huE' : uE = 6 * (D * Wm) + 15 * Wm + 8 * D + 16 := by
    rw [huE, hPE, hPF, hPW]; ring
  have hLam0' : Lam0 = 12 * (D * Wm) + 35 * Wm + 8 * D + 17 := by
    rw [hLam0, hPE, hPX, hPF, hPW]; ring
  have hPl : P.l = l := rfl
  have hPW₀ : P.W₀ = W₀ := rfl
  have hPn : P.n = n := rfl
  have hI : uE + vE + 3 * P.l + Lam0 + P.W₀ + P.l ≤ P.n := by
    rw [hvE, huE', hLam0', hPl, hPW₀, hPn]; omega
  have hUW : uE + P.W₀ ≤ P.n := by rw [huE', hPW₀, hPn]; omega
  -- the distribution term
  have hβS : S + 4 * D + 13 < β := by
    have h1 : ((S + 4 * D + 13 : ℕ) : ℝ) * Wd < n := by
      have : (S + 4 * D + 13) * Wd < n := by omega
      exact_mod_cast this
    have h2 : ((S + 4 * D + 13 : ℕ) : ℝ) < w * n := by
      rw [hw, one_div_mul_eq_div, lt_div_iff₀ hWdpos]; linarith
    have : ((S + 4 * D + 13 : ℕ) : ℝ) < β := lt_trans h2 hβ2
    exact_mod_cast this
  have hδnat : 2 * (S + 2 * D) * 2 ^ (3 * (2 * D) + 20) ≤ 2 ^ W₀ := by
    have h1 : 2 * (S + 2 * D) ≤ 2 ^ (S + 2 * D + 1) := by
      rw [pow_succ]; have := Nat.lt_two_pow_self (n := S + 2 * D); omega
    have h2 : S + 2 * D + 1 + (3 * (2 * D) + 20) ≤ W₀ := by
      have : β ≤ 2 * D * β := Nat.le_mul_of_pos_left _ (by omega)
      rw [hW₀def]; omega
    calc 2 * (S + 2 * D) * 2 ^ (3 * (2 * D) + 20) ≤ 2 ^ (S + 2 * D + 1) * 2 ^ (3 * (2 * D) + 20) :=
          Nat.mul_le_mul_right _ h1
      _ = 2 ^ (S + 2 * D + 1 + (3 * (2 * D) + 20)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ W₀ := Nat.pow_le_pow_right (by norm_num) h2
  have hδ : 2 * (((S + 2 * D : ℕ) : ℝ) * opDelta P) ≤ 1 := by
    show 2 * (((S + 2 * D : ℕ) : ℝ) * (2 ^ (3 * (2 * D) + 20) / 2 ^ W₀)) ≤ 1
    have : ((2 * (S + 2 * D) * 2 ^ (3 * (2 * D) + 20) : ℕ) : ℝ) ≤ ((2 ^ W₀ : ℕ) : ℝ) := by
      exact_mod_cast hδnat
    push_cast at this
    rw [show 2 * (((S + 2 * D : ℕ) : ℝ) * (2 ^ (3 * (2 * D) + 20) / 2 ^ W₀)) =
      (2 * ((S : ℝ) + 2 * D) * 2 ^ (3 * (2 * D) + 20)) / 2 ^ W₀ by push_cast; ring]
    rw [div_le_one (by positivity)]; exact this
  -- positions
  have hpos : ∀ j, P.lo j < P.hi j → 1 / ((mκ : ℝ) + 5) * (P.n : ℝ) ≤ P.lo j →
      (P.hi j : ℝ) ≤ (1 - 1 / ((mκ : ℝ) + 5)) * P.n →
      P.l + P.Wmax < P.lo j ∧ P.hi j + P.Wmax < P.n := by
    intro j _ h1 h2
    change 1 / ((mκ : ℝ) + 5) * (n : ℝ) ≤ (lo j : ℝ) at h1
    change (hi j : ℝ) ≤ (1 - 1 / ((mκ : ℝ) + 5)) * (n : ℝ) at h2
    change l + P.Wmax < lo j ∧ hi j + P.Wmax < n
    rw [hPW]
    have hlt : l + Wm ≤ T := by rw [eT]; omega
    have hlt' : ((l + Wm : ℕ) : ℝ) < 1 / ((mκ : ℝ) + 5) * n :=
      lt_of_le_of_lt (by exact_mod_cast hlt) hTR
    push_cast at hlt'
    have hl0 : (0 : ℝ) ≤ l := by positivity
    have e : (1 - 1 / ((mκ : ℝ) + 5)) * (n : ℝ) = n - 1 / ((mκ : ℝ) + 5) * n := by ring
    constructor
    · have : ((l + Wm : ℕ) : ℝ) < lo j := by push_cast; linarith
      exact_mod_cast this
    · have : ((hi j + Wm : ℕ) : ℝ) < n := by push_cast; linarith
      exact_mod_cast this
  have hW₀b : 2 * (P.No + 4) ≤ 2 ^ P.W₀ := by
    show 2 * (2 * D + 4) ≤ 2 ^ W₀
    have := Nat.lt_two_pow_self (n := W₀)
    rw [hW₀def] at this ⊢; omega
  let Q : ColSetting := {
    P := P
    D := D
    S := S
    κ := 1 / ((mκ : ℝ) + 5)
    u := u
    M := M
    M0 := M₀
    E := E
    hdisj := disj_of_partition (fun j => (hpart_bd j).2.1) hpart_uniq
    hΓ := by rw [hPE, hPX]; show _ ≤ 12 * D + 44; omega
    hW₀4 := by show 4 ≤ W₀; rw [hW₀def]; omega
    hW₀b := hW₀b
    hlW := hlW
    hn := hΓWm
    hl1 := hl
    hln := by show l ≤ n; omega
    hD := by omega
    hNo := le_refl _
    hM := hM
    hM0 := hM₀
    hu0 := hu0
    hdec := hE_decomp
    hE := hE_bd
    hpos := hpos
    hδ := hδ }
  have hcol : ‖∑ m ∈ oddSet n L U, ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * E m‖ ≤ _ :=
    Q.collected L U hL uE vE le_rfl le_rfl hI hu1 hUW
  have hbr := Q.bracket_le b₀ hb
  have hKfin : Q.Kfin b₀ = colKfin D b₀ S := by
    show 10 * (((S + 2 * D) + 4) ^ (4 * b₀ + 2) * (1 + 2 * (S + 2 * D) * 2 ^ (3 * (2 * D) + 20)) *
      ((2 ^ (4 * (2 * D) + 16 + 1) + 12 * 4 ^ b₀ * ((2 * D + 4) * 2 ^ (4 * (2 * D) + 16 + 3) + 3)) +
        (2 ^ (4 * (2 * D) + 16 + 1) + 6 * 4 ^ b₀ * ((2 * D + 4) * 2 ^ (4 * (2 * D) + 16 + 3) + 3)) +
          1)) = _
    unfold colKfin colC1n; ring
  rw [hKfin] at hbr
  set Mc : ℝ := (colKf D mκ b₀ S : ℝ) + 1 with hMc
  set Br : ℝ := ((Q.P.n : ℝ) +
        2 * (((Q.P.n : ℝ) + 1) * (Q.P.n * Q.P.n * (2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) +
          (2 ^ (Q.P.F + 1) + 12 * 4 ^ Q.P.b * Q.C1)))) +
        ((Q.P.n : ℝ) + 1) * (((Q.P.n : ℝ) + 2) ^ 3 *
          (2 * (colMass Q.P.b Q.P.n Q.Km * (1 + Q.cδ)) + (2 ^ (Q.P.F + 1) + 4 ^ Q.P.b * 6 * Q.C1))))
    with hBr
  have hZ0 := Q.Zq_nonneg
  -- the decay
  have hε : Q.ε ≤ (2 : ℝ) ^ (-(n : ℝ) / Mc) := by
    show eps1 W₀ (S + 2 * D) ≤ _
    unfold eps1
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hMcpos : (0 : ℝ) < Mc := by rw [hMc]; positivity
    have hp : (0 : ℝ) < 2 ^ (S + 2 * D + 2) := by positivity
    have hK3R : (Wd : ℝ) * 2 ^ (S + 2 * D + 2) ≤ Mc := by
      have : ((Wd * 2 ^ (S + 2 * D + 2) : ℕ) : ℝ) ≤ (colKf D mκ b₀ S : ℝ) := by exact_mod_cast hK3
      push_cast at this; rw [hMc]; linarith
    have hβW : (β : ℝ) ≤ W₀ := by exact_mod_cast hβW₀
    have hwn : (n : ℝ) / Wd < W₀ := by
      have : (n : ℝ) / Wd = w * n := by rw [hw]; ring
      rw [this]; linarith
    have key : (n : ℝ) / Mc ≤ (W₀ : ℝ) / 2 ^ (S + 2 * D + 2) := by
      rw [div_le_div_iff₀ hMcpos hp]
      have h1 : (n : ℝ) * 2 ^ (S + 2 * D + 2) = (n / Wd) * ((Wd : ℝ) * 2 ^ (S + 2 * D + 2)) := by
        field_simp
      rw [h1]
      have hn0 : (0 : ℝ) ≤ n / Wd := by positivity
      calc (n : ℝ) / Wd * ((Wd : ℝ) * 2 ^ (S + 2 * D + 2)) ≤ (W₀ : ℝ) * Mc :=
            mul_le_mul hwn.le hK3R (by positivity) (by positivity)
        _ = _ := by ring
    have e1 : -(W₀ : ℝ) / 2 ^ (S + 2 * D + 2) = -((W₀ : ℝ) / 2 ^ (S + 2 * D + 2)) := neg_div _ _
    have e2 : -(n : ℝ) / Mc = -((n : ℝ) / Mc) := neg_div _ _
    rw [e1, e2]; linarith
  have hZ : Q.Zq ≤ M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / Mc) := by
    show M * Real.sqrt u + (M + M₀) * Q.ε ≤ _
    have : (0 : ℝ) ≤ M + M₀ := by linarith
    have := mul_le_mul_of_nonneg_left hε this
    linarith
  -- the polynomial factor
  have hpoly : (colKfin D b₀ S : ℝ) * ((n : ℝ) + 2) ^ (2 * b₀ + 5) ≤ Mc * (n : ℝ) ^ Mc := by
    have h1 : ((n : ℝ) + 2) ^ (2 * b₀ + 5) ≤ 3 ^ (2 * b₀ + 5) * (n : ℝ) ^ (2 * b₀ + 5) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : (n : ℝ) ^ (2 * b₀ + 5) ≤ (n : ℝ) ^ Mc := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hnR
      have : ((2 * b₀ + 5 : ℕ) : ℝ) ≤ (colKf D mκ b₀ S : ℝ) := by exact_mod_cast hK2
      rw [hMc]; linarith
    have h3 : (colKfin D b₀ S : ℝ) * 3 ^ (2 * b₀ + 5) ≤ Mc := by
      have : ((colKfin D b₀ S * 3 ^ (2 * b₀ + 5) : ℕ) : ℝ) ≤ (colKf D mκ b₀ S : ℝ) := by
        exact_mod_cast hK1
      push_cast at this; rw [hMc]; linarith
    calc (colKfin D b₀ S : ℝ) * ((n : ℝ) + 2) ^ (2 * b₀ + 5)
        ≤ (colKfin D b₀ S : ℝ) * (3 ^ (2 * b₀ + 5) * (n : ℝ) ^ (2 * b₀ + 5)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((colKfin D b₀ S : ℝ) * 3 ^ (2 * b₀ + 5)) * (n : ℝ) ^ (2 * b₀ + 5) := by ring
      _ ≤ Mc * (n : ℝ) ^ Mc := mul_le_mul h3 h2 (by positivity) (by rw [hMc]; positivity)
  -- assemble
  rw [norm_div, norm_pow, Complex.norm_ofNat, div_le_iff₀ (by positivity)]
  have hsum : (range (2 ^ n)).filter (fun m => L ≤ m ∧ m < U ∧ m % 2 = 1) = oddSet n L U := rfl
  rw [hsum]
  refine hcol.trans ?_
  have hBr0 : 0 ≤ Br := by
    have : (1 : ℝ) ≤ colMass Q.P.b Q.P.n Q.Km := one_le_colMass _ _ _ (by
      show 1 ≤ S + 2 * D; omega)
    have := Q.C1_nonneg
    rw [hBr]; positivity
  have hZ' : (0 : ℝ) ≤ M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / Mc) := by
    have : (0 : ℝ) ≤ M + M₀ := by linarith
    positivity
  have hfin : Br * Q.Zq ≤ Mc * (n : ℝ) ^ Mc * (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / Mc)) := by
    calc Br * Q.Zq ≤ ((colKfin D b₀ S : ℝ) * ((n : ℝ) + 2) ^ (2 * b₀ + 5)) *
          (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / Mc)) :=
          mul_le_mul hbr hZ hZ0 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hpoly hZ'
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  calc (2 : ℝ) ^ Q.P.n * Br * Q.Zq = 2 ^ n * (Br * Q.Zq) := by ring
    _ ≤ 2 ^ n * (Mc * (n : ℝ) ^ Mc * (M * Real.sqrt u + (M + M₀) * (2 : ℝ) ^ (-(n : ℝ) / Mc))) :=
        mul_le_mul_of_nonneg_left hfin h2n.le
    _ = _ := by ring

lemma colKf_ge (D mκ b₀ S : ℕ) : 4 ≤ colKf D mκ b₀ S := by unfold colKf; omega

/-- **The `Λ` branch of `prop:sampler` at the explicit constants `colW`, `colK`.** -/
theorem colLambda : D40dSamplerCore.samplerLambdaAt colW colK := by
  intro D mκ b₀ S hD κ w M_const n b l lo hi hn hb hl hlw h2l hpart_bd hpart_uniq
    E M₀ M u hM₀ hM hu0 hu1 hE_bd hE_decomp L U hL hLU hU
  have hMc : M_const = (colKf D mκ b₀ S : ℝ) + 1 := by
    show (colK (Nat.pair D (Nat.pair mκ (Nat.pair b₀ S))) : ℝ) + 1 = _
    rw [colK_pair]
  have hw : w = 1 / ((colWf D mκ : ℝ) + 1) := by
    show 1 / ((colW (Nat.pair D mκ) : ℝ) + 1) = _
    rw [colW_pair]
  rw [hw] at hlw hpart_bd
  rw [hMc]
  by_cases hn_small : (n : ℝ) ≤ (colKf D mκ b₀ S : ℝ) + 1
  · have hM_ge4 : (4 : ℝ) ≤ (colKf D mκ b₀ S : ℝ) + 1 := by
      have : (4 : ℝ) ≤ (colKf D mκ b₀ S : ℝ) := by exact_mod_cast colKf_ge D mκ b₀ S
      linarith
    exact le_trans
      (sampler_trivial_bound hn E M₀ hM₀ hE_bd ArithmeticFunction.vonMangoldt (Or.inl rfl))
      (small_n_absorption hn hn_small hM_ge4 hM₀ hM hu0)
  · push Not at hn_small
    exact large_case D mκ b₀ S hD n b l lo hi hb hl hlw h2l hpart_bd hpart_uniq E M₀ M u hM₀ hM hu0
      hu1 hE_bd hE_decomp L U hL hn_small

/-- The paper-faithful existential form. -/
theorem colExists : D40dSamplerCore.BilinearEquidistExists :=
  ⟨colW, colK, computable_colW, computable_colK, colLambda⟩

/-- **`prop:sampler` of Paper 1 v4.3, proved.** -/
theorem prop_sampler_proved : DigitSums.H1A.InternalSpecs.prop_sampler :=
  D40dSamplerCore.prop_sampler_of_exists colExists

end

end ColumnCS

#print axioms ColumnCS.prop_sampler_proved
