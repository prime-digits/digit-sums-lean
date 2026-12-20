import DigitSums.H4P.HL.UR.CubeBox.IntMCPQ8_Move2

/-!
# App. G, `d = 2` pairs (IntMCPQ8): undoing the offset shift of the moved corner

At `d = 2` the pair law `Q2.jw` does not depend on `x` inside `[0, 4bX)` (its slot functions are
`M² (P_k)₂ / b^D`, `x`-free): `jw_const`. So the moved bound of `moveQ8`, whose corner is shifted
by the offset `r = ρ_{ι_{i0}}`, is the PUBLIC moved bound (corner unshifted) up to a boundary term:
re-indexing `x ↦ x + r` over `[X, 2bX)` moves at most `|r|` points, each of conditional mass `≤ 1`.

* `shift_range`, `shift_one` (re-indexing a `[0,1]`-valued sum);
* **`shiftQ8`**: `moveQ8`'s bound `≤` the public moved bound of `toPS s` `+ |r| · mF / xN`.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCPQ

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC H4P.HL.UR.DC.IntMCP
open H4 H4.Int H4.IntP H4.IntPU H4.IntPQ H4.IntPQU H4L.PQMH

noncomputable section

namespace PMCQ8

theorem shift_range (G : ℤ → ℝ) (h0 : ∀ y, 0 ≤ G y) (h1 : ∀ y, G y ≤ 1) (a : ℤ) (n : ℕ) :
    ∀ k : ℕ, (∑ i ∈ Finset.range n, G (a + i + k) ≤ ∑ i ∈ Finset.range n, G (a + i) + k) ∧
      (∑ i ∈ Finset.range n, G (a + i - k) ≤ ∑ i ∈ Finset.range n, G (a + i) + k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨ihp, ihn⟩ := ih
    constructor
    · have e : ∀ i : ℕ, G (a + (i : ℤ) + ((k + 1 : ℕ) : ℤ)) = G (a + ((i + 1 : ℕ) : ℤ) + k) := by
        intro i; congr 1; push_cast; ring
      simp only [e]
      have h2 := Finset.sum_range_succ' (fun i => G (a + (i : ℤ) + k)) n
      have h3 := Finset.sum_range_succ (fun i => G (a + (i : ℤ) + k)) n
      have h4 := h0 (a + ((0 : ℕ) : ℤ) + k)
      have h5 := h1 (a + ((n : ℕ) : ℤ) + k)
      push_cast at h2 h3 h4 h5 ihp ⊢
      linarith
    · have e : ∀ i : ℕ, G (a + (i : ℤ) - k) = G (a + ((i + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) := by
        intro i; congr 1; push_cast; ring
      have h2 := Finset.sum_range_succ' (fun i => G (a + (i : ℤ) - ((k + 1 : ℕ) : ℤ))) n
      have h3 := Finset.sum_range_succ (fun i => G (a + (i : ℤ) - ((k + 1 : ℕ) : ℤ))) n
      have h4 := h1 (a + ((0 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ))
      have h5 := h0 (a + ((n : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ))
      have h6 : ∑ i ∈ Finset.range n, G (a + (i : ℤ) - k) =
          ∑ i ∈ Finset.range n, G (a + ((i + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) :=
        Finset.sum_congr rfl fun i _ => e i
      push_cast at h2 h3 h4 h5 h6 ihn ⊢
      linarith

theorem shift_one (J c : ℝ) (hJ : 0 ≤ J) (G : ℤ → ℝ) (h0 : ∀ y, 0 ≤ G y) (h1 : ∀ y, G y ≤ 1)
    (a b : ℕ) (r : ℤ) :
    ∑ x ∈ Finset.Ico a b, J * (G ((x : ℤ) + r) + c) ≤
      ∑ x ∈ Finset.Ico a b, J * (G (x : ℤ) + c) + J * |(r : ℝ)| := by
  have key : ∑ i ∈ Finset.range (b - a), G ((a : ℤ) + i + r) ≤
      ∑ i ∈ Finset.range (b - a), G ((a : ℤ) + i) + |(r : ℝ)| := by
    obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg r
    · have := (shift_range G h0 h1 a (b - a) k).1
      subst hk
      have hr : |((k : ℤ) : ℝ)| = k := by push_cast; exact abs_of_nonneg (Nat.cast_nonneg _)
      rw [hr]; exact this
    · have := (shift_range G h0 h1 a (b - a) k).2
      subst hk
      have hr : |((-(k : ℤ) : ℤ) : ℝ)| = k := by
        push_cast; rw [abs_neg]; exact abs_of_nonneg (Nat.cast_nonneg _)
      rw [hr]
      refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) this
      congr 1
  rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  push_cast
  nlinarith

/-- **PROVED**: at `d = 2` the pair law is constant in `x` on `[0, 4bX)`. -/
theorem jw_const (pc : PCtx) (hd : pc.P.natDegree = 2) (x y : ℤ) (hx0 : 0 ≤ x)
    (hx1 : x < (pc.xN : ℤ)) (hy0 : 0 ≤ y) (hy1 : y < (pc.xN : ℤ)) (M k1 k2 : ℕ) :
    Q2.jw pc x M k1 k2 = Q2.jw pc y M k1 k2 := by
  have hphi : ∀ (k : ℕ) (τ : ℕ × ℕ × ℤ), τ ∈ Q2.activeP pc →
      (pc.lab k).phi τ x M = (pc.lab k).phi τ y M := by
    intro k τ hτ
    have hs := pc.base.claim_eq4_mem_slots (Finset.mem_filter.mp hτ).1
    have hdb : pc.base.d = 2 := hd
    rw [hdb] at hs
    have hdeg : (Pk pc.P k).natDegree ≤ 2 := by
      unfold Pk
      refine (natDegree_comp_le).trans ?_
      rw [hd]
      have : (Polynomial.C (k : ℤ) * Polynomial.X).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans natDegree_X_le
      nlinarith
    have hH : (hasseDeriv (τ.1 + τ.2.1) (Pk pc.P k)).natDegree = 0 := by
      have := natDegree_hasseDeriv_le (Pk pc.P k) (τ.1 + τ.2.1)
      omega
    have hc := eq_C_of_natDegree_eq_zero hH
    unfold Ctx.phi
    show (M : ℝ) ^ τ.1 * (((hasseDeriv (τ.1 + τ.2.1) (Pk pc.P k)).eval x : ℤ) : ℝ) /
        (pc.b : ℝ) ^ τ.2.2 = (M : ℝ) ^ τ.1 *
          (((hasseDeriv (τ.1 + τ.2.1) (Pk pc.P k)).eval y : ℤ) : ℝ) / (pc.b : ℝ) ^ τ.2.2
    rw [hc, eval_C, eval_C]
  unfold Q2.jw Q2.Wext
  rw [if_pos ⟨hx0, hx1⟩, if_pos ⟨hy0, hy1⟩]
  unfold Q2.W
  rw [Finset.prod_congr rfl fun τ hτ => by rw [hphi k1 τ hτ, hphi k2 τ hτ]]

variable (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ)

set_option maxHeartbeats 4000000 in
/-- **PROVED**: the moved bound at the offset-shifted corner is the public moved bound (of the
public schedule `toPS s`) plus `|ρ_{ι_{i0}}| · mF / xN`. -/
theorem shiftQ8 (hd : pc.P.natDegree = 2) (hb1 : 1 ≤ pc.b) (hK : 1 ≤ pc.K) {N : ℕ} (s : PMSched pc.H N q)
    (i0 : Fin N) (m l : ℤ) :
    ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
        PMCQ.jwPPQ pc ρ x M k1 k2 *
        (∑ u ∈ pc.base.ubox, (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
          Tm pc (kOf k1 k2 (s.lab i0).1) (s.band i0) M (s.hi i0)
            (((x : ℤ) + ρ (s.lab i0).2) +
              ∑ h : Fin pc.H, if h < s.band i0 then pc.base.q h M * (u h : ℤ) else 0)
            (-(thq pc m l k1 (s.band i0) M)) +
        2 * ((pc.base.G (s.band i0) : ℝ) / pc.base.R (s.band i0)) +
          ∑ j : Fin N, (pc.base.G (s.band j) : ℝ) / pc.base.R (s.band j)) ≤
      ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 *
        (∑ u ∈ pc.base.ubox, (∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
          Tm pc (kOf k1 k2 ((toPS s).lab i0)) ((toPS s).band i0) M ((toPS s).hi i0)
            ((x : ℤ) + ∑ h : Fin pc.H,
              if h < (toPS s).band i0 then pc.base.q h M * (u h : ℤ) else 0)
            (-(thq pc m l k1 ((toPS s).band i0) M)) +
        2 * ((pc.base.G ((toPS s).band i0) : ℝ) / pc.base.R ((toPS s).band i0)) +
          ∑ j : Fin N, (pc.base.G ((toPS s).band j) : ℝ) / pc.base.R ((toPS s).band j)) +
      |((ρ (s.lab i0).2 : ℤ) : ℝ)| * (mF pc / (pc.xN : ℝ)) := by
  set w : ℝ := ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ with hw
  have hw0 : 0 ≤ w := Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)
  set cost : ℝ := 2 * ((pc.base.G (s.band i0) : ℝ) / pc.base.R (s.band i0)) +
    ∑ j : Fin N, (pc.base.G (s.band j) : ℝ) / pc.base.R (s.band j) with hcost
  set r : ℤ := ρ (s.lab i0).2 with hr
  set Gf : ℕ → ℕ → ℕ → ℤ → ℝ := fun k1 k2 M y => ∑ u ∈ pc.base.ubox, w *
    Tm pc (kOf k1 k2 (s.lab i0).1) (s.band i0) M (s.hi i0)
      (y + ∑ h : Fin pc.H, if h < s.band i0 then pc.base.q h M * (u h : ℤ) else 0)
      (-(thq pc m l k1 (s.band i0) M)) with hGf
  have hG0 : ∀ k1 k2 M y, 0 ≤ Gf k1 k2 M y := fun k1 k2 M y =>
    Finset.sum_nonneg fun u _ => mul_nonneg hw0 (Tm_nonneg _ _ _ _ _ _ _)
  have hG1 : ∀ k1 k2 M y, Gf k1 k2 M y ≤ 1 := by
    intro k1 k2 M y
    refine le_trans (Finset.sum_le_sum fun u _ =>
      mul_le_of_le_one_right hw0 (Tm_le_one _ _ _ _ _ _ _)) ?_
    exact claimPQ_eq9_sumu pc
  set J : ℕ → ℕ → ℕ → ℝ := fun k1 k2 M => Q2.jw pc (pc.Xn : ℤ) M k1 k2 with hJ
  have hXn : 0 < pc.Xn := by unfold PCtx.Xn; positivity
  have hxN : pc.xN = 4 * pc.b * pc.Xn := rfl
  have hXxN : pc.Xn < pc.xN := by rw [hxN]; nlinarith
  have hjwJ : ∀ k1 k2 M (x : ℕ), x < pc.xN → Q2.jw pc x M k1 k2 = J k1 k2 M := by
    intro k1 k2 M x hx
    exact jw_const pc hd x pc.Xn (Nat.cast_nonneg _) (by exact_mod_cast hx) (Nat.cast_nonneg _)
      (by exact_mod_cast hXxN) M k1 k2
  have hret : ∀ x ∈ pc.xret, x < pc.xN := by
    intro x hx
    simp only [PCtx.xret, Finset.mem_Ico] at hx
    rw [hxN]; nlinarith
  -- per `(k₁, k₂)`
  have hper : ∀ k1 ∈ pc.kbox, ∀ k2 ∈ pc.kbox,
      ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, PMCQ.jwPPQ pc ρ x M k1 k2 *
        (Gf k1 k2 M ((x : ℤ) + r) + cost) ≤
      ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc, Q2.jw pc x M k1 k2 * (Gf k1 k2 M (x : ℤ) + cost) +
        |(r : ℝ)| * ∑ M ∈ Q2.Mset pc, J k1 k2 M := by
    intro k1 hk1 k2 hk2
    have hk10 := H4L.PQMH.kbox_ne_zero pc hK hk1
    have hk20 := H4L.PQMH.kbox_ne_zero pc hK hk2
    rw [Finset.sum_comm, Finset.sum_comm (s := pc.xret), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun M _ => ?_
    have e1 : ∀ x ∈ pc.xret, PMCQ.jwPPQ pc ρ x M k1 k2 * (Gf k1 k2 M ((x : ℤ) + r) + cost) =
        J k1 k2 M * (Gf k1 k2 M ((x : ℤ) + r) + cost) := by
      intro x hx
      rw [jwPPQ_eq_jw pc hd ρ x M k1 k2 hk10 hk20, hjwJ k1 k2 M x (hret x hx)]
    have e2 : ∀ x ∈ pc.xret, Q2.jw pc x M k1 k2 * (Gf k1 k2 M (x : ℤ) + cost) =
        J k1 k2 M * (Gf k1 k2 M (x : ℤ) + cost) := by
      intro x hx
      rw [hjwJ k1 k2 M x (hret x hx)]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    have hJ0 : 0 ≤ J k1 k2 M := Q2.jw_nonneg pc _ _ _ _
    have := shift_one (J k1 k2 M) cost hJ0 (Gf k1 k2 M) (hG0 k1 k2 M) (hG1 k1 k2 M)
      pc.Xn (2 * pc.b * pc.Xn) r
    simp only [PCtx.xret]
    linarith [mul_comm (J k1 k2 M) |(r : ℝ)|]
  -- the boundary mass
  have hmF : mF pc = (pc.xN : ℝ) * ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ M ∈ Q2.Mset pc, J k1 k2 M := by
    unfold mF
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k2 _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [Finset.sum_congr rfl fun x hx => hjwJ k1 k2 M x (Finset.mem_range.1 hx)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hxN0 : (0 : ℝ) < pc.xN := by rw [hxN]; positivity
  have hbd : |(r : ℝ)| * ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ M ∈ Q2.Mset pc, J k1 k2 M =
      |(r : ℝ)| * (mF pc / (pc.xN : ℝ)) := by
    rw [hmF, mul_div_cancel_left₀ _ hxN0.ne']
  have step : ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, ∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
      PMCQ.jwPPQ pc ρ x M k1 k2 * (Gf k1 k2 M ((x : ℤ) + r) + cost) ≤
      ∑ k1 ∈ pc.kbox, ∑ k2 ∈ pc.kbox, (∑ x ∈ pc.xret, ∑ M ∈ Q2.Mset pc,
        Q2.jw pc x M k1 k2 * (Gf k1 k2 M (x : ℤ) + cost) +
          |(r : ℝ)| * ∑ M ∈ Q2.Mset pc, J k1 k2 M) :=
    Finset.sum_le_sum fun k1 hk1 => Finset.sum_le_sum fun k2 hk2 => hper k1 hk1 k2 hk2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at step
  rw [hbd] at step
  refine le_of_eq_of_le ?_ (step.trans (le_of_eq ?_))
  · refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
    simp only [hGf, hcost, Finset.mul_sum, add_assoc]
  · congr 1
    refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun k2 _ =>
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun M _ => ?_
    simp only [hGf, hcost, add_assoc] <;> rfl

end PMCQ8

end

end H4P.HL.UR.DC.IntMCPQ

#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ8.shift_one
#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ8.jw_const
#print axioms H4P.HL.UR.DC.IntMCPQ.PMCQ8.shiftQ8
