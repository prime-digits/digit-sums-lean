import DigitSums.H4P.HL.UR.CubeBox.IntMCPD_Eq9Transfer
import DigitSums.H4P.HL.UR.CubeBox.IntMCPMass
import DigitSums.H4P.HL.UR.CubeBox.IntMCD_Eq5

/-!
# Duet D3 (20 Dec): `Eq9MCPP`, `d ≥ 3` — the CHANGED test T3c on the exceptional line (`F7`)

G3-CORNERS §18, 15.3: at path `0`, dilate `1`, offset `ι ≠ lab0`, on the line `l/U + n/V = 0`,
the mixed test is `‖l (g_{k₁,lab0} − g_{k₁,ι})(z₀)/U‖ ≥ Y^{-1/4}` (`t3c_line`), a polynomial test of
degree `d − 2` in `z₀ = x + Σ q_h u_h` whose leading coefficient carries `k₁^d` (`labPG_diff`).

PROVED here:
* `PMC9.draws_le` (the draws of every label are sub-probabilities), `PMC9.smass_le_tmass`
  (a test implied by an event of `(k₁, k₂, z₀)` has failing mass at most that event's `tmass`),
  `PMC9.zc_false`, `PMC9.aPP_zero`;
* `PMC9.f7_event`: on the line, the T3c test at `z₀` implies the mixed test `T3`;
* **`eq9F7MCPP_of_transfer`**: the per-test bound `Eq9BndMCPP … PMC9.F7` from the pair transfer
  (`eq9_transferMCPP`'s conclusion), with the bad-`k₁` count `t3cBadK_holds` and the good-`k₁`
  count `t3cGood_holds`; **`eq9F7MCPP_of_eq4 : Eq4MCPP → Eq9BndMCPP … F7`**.
-/

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4P.HL.UR.DC.IntMCP

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner H4P.HL.UR.DC.IntMC
open H4 H4.Int H4.IntP H4.IntPU

noncomputable section

namespace PMC9

theorem draws_le (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q)
    (hs : PMC.SchedOKPP pc s) (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) :
    ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, PMC.lawWPP pc ρ s x M k1 k2 u t t'
      ≤ PMC.jwPP pc ρ x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ := by
  have hs' : pc.base.SchedOK s.toSched := hs
  have hjw := jwPP_nonneg pc ρ x M k1 k2
  have hdraw : ∀ (u : Fin pc.H → ℕ),
      ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, ∏ i, ((PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw (s.band i) M
          (s.hi i) (pc.base.cornerPos s.toSched x M u t t' i) (t i) *
        (PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw (s.band i) M (s.hi i)
          (pc.base.cornerPos s.toSched x M u t t' i) (t' i)) ≤ 1 := by
    intro u
    refine claim_law_mass_abs (fun i => Finset.range (pc.base.G (s.band i)))
      (fun i => (s.band i : ℕ))
      (fun i t t' => (PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw (s.band i) M (s.hi i)
          (pc.base.cornerPos s.toSched x M u t t' i) (t i) *
        (PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw (s.band i) M (s.hi i)
          (pc.base.cornerPos s.toSched x M u t t' i) (t' i))
      (fun i t t' => mul_nonneg (Ctx.dlaw_nonneg _ _ _ _ _ _) (Ctx.dlaw_nonneg _ _ _ _ _ _))
      ?_ ?_
    · intro i t t' t2 t2' h
      have hc : pc.base.cornerPos s.toSched x M u t t' i
          = pc.base.cornerPos s.toSched x M u t2 t2' i := by
        unfold Ctx.cornerPos
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : s.corner i j = true
        · have hlt := (hs' i).2.2.2.2 j hj
          have := h j (Or.inl (by exact_mod_cast hlt))
          simp [hj, this.1, this.2]
        · simp [hj]
      rw [hc, (h i (Or.inr rfl)).1, (h i (Or.inr rfl)).2]
    · intro i t t'
      have hc : ∀ a b, pc.base.cornerPos s.toSched x M u (Function.update t i a)
          (Function.update t' i b) i = pc.base.cornerPos s.toSched x M u t t' i := by
        intro a b
        unfold Ctx.cornerPos
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hji : j = i
        · subst hji
          have : s.corner j j = false := by
            by_contra hh
            have := (hs' j).2.2.2.2 j (by simpa using hh)
            exact lt_irrefl _ this
          simp [this]
        · simp [Function.update_of_ne hji]
      simp only [hc, Function.update_self]
      rw [← Finset.sum_mul_sum]
      exact mul_le_one₀ (labC_dl1 pc ρ _ _ _ _ _ _)
        (Finset.sum_nonneg fun _ _ => Ctx.dlaw_nonneg _ _ _ _ _ _)
        (labC_dl1 pc ρ _ _ _ _ _ _)
  have hA0 : 0 ≤ PMC.jwPP pc ρ x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹ :=
    mul_nonneg hjw (Finset.prod_nonneg fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _))
  calc ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, PMC.lawWPP pc ρ s x M k1 k2 u t t'
      = (PMC.jwPP pc ρ x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) *
        ∑ t ∈ PMC.tboxPP pc s, ∑ t' ∈ PMC.tboxPP pc s, ∏ i,
          ((PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw
          (s.band i) M (s.hi i) (pc.base.cornerPos s.toSched x M u t t' i) (t i) *
          (PMC.labC pc ρ (kOf k1 k2 (s.lab i).1) (s.lab i).2).dlaw (s.band i) M (s.hi i)
            (pc.base.cornerPos s.toSched x M u t t' i) (t' i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        rfl
    _ ≤ (PMC.jwPP pc ρ x M k1 k2 * ∏ h : Fin pc.H, ((pc.base.R h : ℝ))⁻¹) * 1 :=
        mul_le_mul_of_nonneg_left (hdraw u) hA0
    _ = _ := mul_one _

/-- a test implied by an event of `(k₁, k₂, z₀)` has failing mass at most the event's `tmass`. -/
theorem smass_le_tmass (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ}
    (s : PMSched pc.H N q) (hs : PMC.SchedOKPP pc s)
    (Q : ℤ → ℕ → ℕ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (F : ℕ → ℕ → ℤ → Prop)
    (h : ∀ x M k1 k2 u t t', F k1 k2 ((x : ℤ) + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ)) →
      Q x M k1 k2 u t t') :
    smass pc ρ s Q ≤ tmass pc ρ F := by
  unfold smass tmass
  refine sum_le_sum fun k1 _ => sum_le_sum fun k2 _ => sum_le_sum fun x _ =>
    sum_le_sum fun M _ => sum_le_sum fun u _ => ?_
  by_cases hF : F k1 k2 ((x : ℤ) + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ))
  · rw [if_pos hF]
    refine le_of_eq (Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun t' _ => ?_)
    rw [if_pos (h x M k1 k2 u t t' hF)]
  · rw [if_neg hF]
    refine le_trans (sum_le_sum fun t _ => sum_le_sum fun t' _ => ?_)
      (draws_le pc ρ s hs x M k1 k2 u)
    split_ifs
    · exact lawWPP_nonneg pc ρ s _ _ _ _ _ _ _
    · exact le_rfl

theorem zc_false (pc : PCtx) {N : ℕ} (s : Sched pc.H N) (x : ℤ) (M : ℕ) (u : Fin pc.H → ℕ)
    (t t' : Fin N → ℕ) :
    pc.base.zc s x M u t t' (fun _ => false) = x + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ) := by
  simp [Ctx.zc] <;> rfl

theorem aPP_zero (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q)
    (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (ι : Fin q → Bool) :
    aPP pc ρ s x M k1 k2 u t t' (fun _ => false) false ι =
      (((labPG pc.P ρ k1 ι).eval (x + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ)) : ℤ) : ℝ) := by
  unfold aPP
  rw [zc_false]
  rfl

/-- the T3c event at `z₀` (dilate `k₁`, offset `ι`, numerator `l`, modulus `U = b^B`). -/
def T3cEv (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) (ι : Fin q → Bool) (l : ℤ) (k1 : ℕ)
    (z : ℤ) : Prop :=
  (pc.base.Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤ H4.dist1
    ((((Polynomial.C l * (labPG pc.P ρ k1 (lab0 q) - labPG pc.P ρ k1 ι)).eval z : ℤ) : ℝ)
      / (pc.b : ℝ) ^ pc.base.B)

/-- **on the line, the T3c event at `z₀` implies the mixed test** (`t3c_line`). -/
theorem f7_event (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q)
    (x : ℤ) (M k1 k2 : ℕ) (u : Fin pc.H → ℕ) (t t' : Fin N → ℕ) (l n : ℤ) (v : ℕ)
    (ι : Fin q → Bool) (hon : OnLine pc l n v)
    (hev : T3cEv pc ρ ι l k1 (x + ∑ h : Fin pc.H, pc.base.q h M * (u h : ℤ))) :
    T3 pc ρ s x M k1 k2 u t t' l n v (fun _ => false) false ι := by
  right
  rw [aPP_zero, aPP_zero]
  unfold OnLine at hon
  rw [t3c_line _ _ _ _ _ _ hon]
  unfold T3cEv at hev
  convert hev using 3
  simp only [eval_mul, eval_C, eval_sub]
  push_cast
  ring

theorem smass_true (pc : PCtx) {q : ℕ} (ρ : (Fin q → Bool) → ℤ) {N : ℕ} (s : PMSched pc.H N q)
    (Q : ℤ → ℕ → ℕ → ℕ → (Fin pc.H → ℕ) → (Fin N → ℕ) → (Fin N → ℕ) → Prop)
    (h : ∀ x M k1 k2 u t t', Q x M k1 k2 u t t') : smass pc ρ s Q = 0 := by
  unfold smass
  refine Finset.sum_eq_zero fun k1 _ => Finset.sum_eq_zero fun k2 _ => Finset.sum_eq_zero
    fun x _ => Finset.sum_eq_zero fun M _ => Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero
    fun t _ => Finset.sum_eq_zero fun t' _ => if_pos (h _ _ _ _ _ _ _)

theorem card_filter_mem_le (A B : Finset ℕ) :
    (((A.filter (· ∈ B)).card : ℕ) : ℝ) ≤ ((B.card : ℕ) : ℝ) := by
  exact_mod_cast Finset.card_le_card (fun k hk => (Finset.mem_filter.1 hk).2)

/-- the counting step: the uniform density of the T3c event over `(k₁, k₂, x)` is the `k₁`-average
of the `x`-densities; bad `k₁` cost their density, good ones the `x`-bound. -/
theorem count_split (pc : PCtx) (hK : 1 ≤ pc.K) (Bad : Finset ℕ) (c : ℕ → ℕ) (e : ℝ)
    (hc : ∀ k ∈ pc.kbox, c k ≤ pc.xN) (hgood : ∀ k ∈ pc.kbox, k ∉ Bad →
      (c k : ℝ) / (pc.xN : ℕ) ≤ e) (he : 0 ≤ e) (hxN : 0 < pc.xN) :
    (∑ k1 ∈ pc.kbox, ∑ _k2 ∈ pc.kbox, (c k1 : ℝ)) / ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)
      ≤ ((pc.kbox.filter (· ∈ Bad)).card : ℝ) / pc.K + e := by
  have hkc : pc.kbox.card = pc.K := by
    show (Finset.Ico pc.K (2 * pc.K)).card = pc.K
    have := Nat.card_Ico pc.K (2 * pc.K); omega
  have hK0 : (0 : ℝ) < pc.K := by exact_mod_cast hK
  have hx0 : (0 : ℝ) < pc.xN := by exact_mod_cast hxN
  have hper : ∀ k ∈ pc.kbox, (c k : ℝ) ≤ (if k ∈ Bad then (pc.xN : ℝ) else 0) + e * pc.xN := by
    intro k hk
    by_cases hb : k ∈ Bad
    · rw [if_pos hb]
      have : (c k : ℝ) ≤ pc.xN := by exact_mod_cast hc k hk
      nlinarith
    · rw [if_neg hb, zero_add]
      have := hgood k hk hb
      rw [div_le_iff₀ (by exact_mod_cast hxN)] at this
      exact this
  have hsum : ∑ k1 ∈ pc.kbox, (c k1 : ℝ) ≤
      ((pc.kbox.filter (· ∈ Bad)).card : ℝ) * pc.xN + pc.K * (e * pc.xN) := by
    refine (Finset.sum_le_sum hper).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, hkc]
  have e1 : ∑ k1 ∈ pc.kbox, ∑ _k2 ∈ pc.kbox, (c k1 : ℝ) = pc.K * ∑ k1 ∈ pc.kbox, (c k1 : ℝ) := by
    simp only [Finset.sum_const, nsmul_eq_mul, hkc, Finset.mul_sum]
  rw [e1, div_le_iff₀ (by positivity)]
  have : ((pc.kbox.filter (· ∈ Bad)).card / (pc.K : ℝ) + e) * ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2)
      = pc.K * (((pc.kbox.filter (· ∈ Bad)).card : ℝ) * pc.xN + pc.K * (e * pc.xN)) := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left hsum hK0.le

end PMC9

set_option maxHeartbeats 8000000 in
/-- **PROVED**: the per-test bound for the CHANGED test (T3c on the exceptional line, `F7`) from
`Eq4MCPP` (through the pair transfer), with `t3cBadK_holds` and `t3cGood_holds`; `θ`, `ℓ₁ = 10⁻⁵`
before `P`, offset exponent `min(η_tr, 10⁻³)`. -/
theorem eq9F7MCPP_of_eq4 (b : ℕ) (hb : 2 ≤ b) (d : ℕ) (hd : 3 ≤ d) (q : ℕ) (u : ℝ)
    (hu : 0 < u) (h4 : IntMCPD.Eq4MCPP b d q u) : Eq9BndMCPP b d u q PMC9.F7 := by
  have htr := eq9_transferMCPP_of_eq4 b hb d hd q u hu h4
  refine pregimeUP_mono (pregimeUP_and (eq9_basic3MCPP d hd) (pregimeUP_and htr
    (pregimeUP_of_U (lGrowthPU_holds b hb d hd u hu)))) ?_
  rintro pp ⟨⟨hη, hηΔ, hη', hχ, hχ1⟩, ⟨ctr, hctr, ηtr, hηtr, Htr⟩, hLg⟩
  obtain ⟨θY, hθY, HL'⟩ := hLg 1 one_pos
  obtain ⟨ρe, hρe, θb, hθb, HB⟩ := t3cBadK_holds b hb d hd u hu θY hθY
  obtain ⟨θg, hθg, νg, HG⟩ := t3cGood_holds b hb d hd θY hθY ρe hρe
  refine ⟨min (min θb θg) ctr, lt_min (lt_min hθb hθg) hctr, 1 / 100000, by norm_num,
    fun ℓ hℓ hℓ' Nmax => ?_⟩
  refine ⟨min ηtr (1 / 1000), lt_min hηtr (by norm_num), ?_⟩
  intro P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Ct, hCt, νt, Ht⟩ := Htr P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨νL, HL⟩ := HL' P hPd hlead CP hCP ν1 bands hbands
  obtain ⟨Cb, hCb, HBP⟩ := HB P hPd
  obtain ⟨νs, hνs⟩ := claim_eq9_tend b hb (1 / 40) (by norm_num) (2 * d * b + 2)
  refine ⟨Cb + 16 + Ct, by linarith, max (max νt νL) (max νg (max νs 1)),
    fun ν hν K hK ρ hρ N hN s hs l n hl1 hl2 hn1 hn2 v hv ω i ι => ?_⟩
  have hνt : νt ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνL : νL ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνg : νg ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνs' : νs ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  have hν1 : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hν
  set pc : PCtx := ⟨b, P, (pwithCP pp CP).at b ν K, ν, K, bands ν K⟩ with hpc
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hXr : pc.Xr = X := rfl
  have hpow : ∀ e, min (min θb θg) ctr ≤ e → X ^ (-e) ≤ X ^ (-min (min θb θg) ctr) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hRHS0 : 0 ≤ (Cb + 16 + Ct) * pc.Xr ^ (-min (min θb θg) ctr) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hX0.le _)
  by_cases hG : (ω ≠ fun _ => false) ∨ i = true ∨ ι = lab0 q ∨ ¬ PMC9.OnLine pc l n v
  · have h0 : PMC9.F7 pc ρ ℓ N s l n v ω i ι = 0 :=
      PMC9.smass_true pc ρ s _ fun _ _ _ _ _ _ _ => by
        rcases hG with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    rw [h0]; exact hRHS0
  push_neg at hG
  obtain ⟨hω, hi, hι, hon⟩ := hG
  have hi' : i = false := by simpa using hi
  subst hω hi'
  -- step A: to the base event
  have hA : PMC9.F7 pc ρ ℓ N s l n v (fun _ => false) false ι ≤
      PMC9.tmass pc ρ (fun k1 _ z => PMC9.T3cEv pc ρ ι l k1 z) := by
    refine PMC9.smass_le_tmass pc ρ s hs _ _ fun x M k1 k2 uu t t' hev => ?_
    exact Or.inr (Or.inr (Or.inr (Or.inr (PMC9.f7_event pc ρ s x M k1 k2 uu t t' l n v ι hon hev))))
  -- step B: transfer
  have hB := Ht ν hνt K hK ρ (famOKP_mono (by omega) (min_le_left _ _) hρ)
    (fun k1 _ z => PMC9.T3cEv pc ρ ι l k1 z)
  -- the numbers
  have hK1 : 1 ≤ K := Kok_one_le hb hu hK
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl1
  have hρι : ρ (lab0 q) ≠ ρ ι := fun h => hι (hρ.1 h).symm
  have hY : X ^ θY ≤ (pc.base.Y : ℝ) := by
    have h1 : X ^ θY ≤ (pc.L 1 : ℝ) := HL ν hνL K hK
    have h2 := claim_eq9_L_le_Y pc.base hb
    have h3 : 1 < X ^ θY := Real.one_lt_rpow (one_lt_pow₀ hb1 (by omega)) hθY
    by_contra hlt
    push_neg at hlt
    have : max 1 (pc.base.Y : ℝ) < X ^ θY := max_lt h3 hlt
    have : (pc.L 1 : ℝ) ≤ max 1 (pc.base.Y : ℝ) := h2
    linarith
  obtain ⟨hBhalf, -, hBlow⟩ := IntMCD.bB_facts b hb d ν
  have hBB : pc.base.B = Bex d ν := by
    show Bex pc.P.natDegree ν = Bex d ν
    rw [hPd]
  have hbw : (b : ℝ) ^ pc.base.B ≤ X ^ (0.9 : ℝ) := by
    rw [hBB]
    exact hBhalf.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  -- the size condition of `t3cBadK_holds`
  have hsz : |((l * (ρ (lab0 q) - ρ ι) * ((d : ℤ) - 1) : ℤ) : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ)
      ≤ (b : ℝ) ^ pc.base.B := by
    have hηb : min ηtr (1 / 1000) ≤ (0.001 : ℝ) := (min_le_right _ _).trans (by norm_num)
    -- `|l| ≤ X^{0.001}`
    have hLle : (pc.L ℓ : ℝ) ≤ X ^ (ℓ * pp.η1) :=
      claim_eq9_L_le pc.base hb ℓ hℓ.le hη hχ hχ1
    have hl : (|(l : ℝ)|) ≤ X ^ (0.001 : ℝ) := by
      have h1 : ((|l| : ℤ) : ℝ) ≤ (((pc.L ℓ : ℤ) ^ 100 : ℤ) : ℝ) := by exact_mod_cast hl2
      push_cast at h1
      have h2 : (pc.L ℓ : ℝ) ^ 100 ≤ (X ^ (ℓ * pp.η1)) ^ (100 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hLle 100
      rw [← Real.rpow_natCast (X ^ (ℓ * pp.η1)) 100, ← Real.rpow_mul hX0.le] at h2
      refine h1.trans (h2.trans (Real.rpow_le_rpow_of_exponent_le hX1 ?_))
      push_cast
      have : ℓ * pp.η1 ≤ 1 / 100000 * (1 / 1000) :=
        mul_le_mul hℓ'.le hη' hη.le (by norm_num)
      linarith
    -- `|σ| ≤ 2 X^{0.001}`
    have hσ : (|((ρ (lab0 q) - ρ ι : ℤ) : ℝ)|) ≤ 2 * X ^ (0.001 : ℝ) := by
      have e1 : ((|ρ (lab0 q)| : ℤ) : ℝ) ≤ X ^ (0.001 : ℝ) :=
        (hρ.2 (lab0 q)).trans (Real.rpow_le_rpow_of_exponent_le hX1 hηb)
      have e2 : ((|ρ ι| : ℤ) : ℝ) ≤ X ^ (0.001 : ℝ) :=
        (hρ.2 ι).trans (Real.rpow_le_rpow_of_exponent_le hX1 hηb)
      push_cast at e1 e2 ⊢
      have := abs_sub (ρ (lab0 q) : ℝ) (ρ ι)
      linarith
    -- `Y^{0.008} ≤ X^{0.001}`
    have hYle : (pc.base.Y : ℝ) ≤ X ^ pp.η1 := by
      show ((pc.base.R pc.base.H : ℕ) : ℝ) ≤ X ^ pp.η1
      refine (Nat.floor_le (Real.rpow_nonneg hX0.le _)).trans
        (Real.rpow_le_rpow_of_exponent_le hX1 ?_)
      show pp.χ ^ (2 * pc.base.H) * pp.η1 ≤ pp.η1
      have : pp.χ ^ (2 * pc.base.H) ≤ 1 := pow_le_one₀ hχ.le hχ1
      nlinarith
    have hY8 : (pc.base.Y : ℝ) ^ (0.008 : ℝ) ≤ X ^ (0.001 : ℝ) := by
      refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hYle (by norm_num)).trans ?_
      rw [← Real.rpow_mul hX0.le]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
    have hd1 : |(((d : ℤ) - 1 : ℤ) : ℝ)| ≤ d := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
      push_cast
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hprod : |((l * (ρ (lab0 q) - ρ ι) * ((d : ℤ) - 1) : ℤ) : ℝ)| * (pc.base.Y : ℝ) ^ (0.008 : ℝ)
        ≤ X ^ (0.001 : ℝ) * (2 * X ^ (0.001 : ℝ)) * d * X ^ (0.001 : ℝ) := by
      have e : ((l * (ρ (lab0 q) - ρ ι) * ((d : ℤ) - 1) : ℤ) : ℝ) =
          (l : ℝ) * ((ρ (lab0 q) - ρ ι : ℤ) : ℝ) * (((d : ℤ) - 1 : ℤ) : ℝ) := by push_cast; ring
      rw [e, abs_mul, abs_mul]
      have hY0 : 0 ≤ (pc.base.Y : ℝ) ^ (0.008 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      gcongr
    have hX3 : X ^ (0.001 : ℝ) * (2 * X ^ (0.001 : ℝ)) * d * X ^ (0.001 : ℝ)
        = 2 * d * X ^ (0.003 : ℝ) := by
      rw [show (0.003 : ℝ) = 0.001 + 0.001 + 0.001 by norm_num, Real.rpow_add hX0,
        Real.rpow_add hX0]
      ring
    have htend := hνs ν hνs'
    have h40 : X ^ (0.003 : ℝ) * X ^ (1 / 40 : ℝ) ≤ X ^ (1 / 20 : ℝ) := by
      rw [← Real.rpow_add hX0]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have hX3p : 0 < X ^ (0.003 : ℝ) := by positivity
    have hdb : (0 : ℝ) ≤ d := by positivity
    have hlow : X ^ (1 / 20 : ℝ) ≤ b * (b : ℝ) ^ pc.base.B := by rw [hBB]; exact hBlow
    have : b * (2 * d * X ^ (0.003 : ℝ)) ≤ b * (b : ℝ) ^ pc.base.B := by
      have h1 : (2 * d * b + 2 : ℝ) * X ^ (0.003 : ℝ) ≤ X ^ (1 / 40 : ℝ) * X ^ (0.003 : ℝ) :=
        mul_le_mul_of_nonneg_right htend hX3p.le
      nlinarith
    have hbpos : (0 : ℝ) < b := hb0
    have := le_of_mul_le_mul_left this hbpos
    linarith
  -- step C: counting
  have hgoodk : ∀ k ∈ pc.kbox, k ∉ (pc.kbox.filter (fun k : ℕ => ∃ q' : ℕ, 1 ≤ q' ∧
        (q' : ℝ) ≤ X ^ ρe ∧ (b : ℤ) ^ pc.base.B ∣ (q' : ℤ) *
          (l * (labPG P ρ k (lab0 q) - labPG P ρ k ι).leadingCoeff))) →
      ((((Finset.range pc.xN).filter (fun x : ℕ => ¬ PMC9.T3cEv pc ρ ι l k x)).card : ℕ) : ℝ)
        / ((pc.xN : ℕ) : ℝ) ≤ 16 * X ^ (-θg) := by
    intro k hk hnb
    have hk1 : 1 ≤ k := le_trans hK1 (Finset.mem_Ico.1 hk).1
    have hnd : ∀ q' : ℕ, 1 ≤ q' → (q' : ℝ) ≤ X ^ ρe → ¬ ((b : ℤ) ^ pc.base.B ∣ (q' : ℤ) *
        (l * (labPG P ρ k (lab0 q) - labPG P ρ k ι).leadingCoeff)) := by
      intro q' h1 h2 h3
      exact hnb (Finset.mem_filter.2 ⟨hk, q', h1, h2, h3⟩)
    exact HG ν hνg (pc.base.Y : ℝ) hY P hPd ρ ι l pc.base.B k hk1 hl0 hρι hbw hnd
  have hbadk := HBP ν K hK (pc.base.Y : ℝ) hY ρ ι l pc.base.B hl0 hρι hsz
  have hxN : 0 < pc.xN := by
    show 0 < 4 * b * b ^ ν
    have : 0 < b ^ ν := pow_pos (by omega) _
    positivity
  have hC := PMC9.count_split pc hK1 _ (fun k => ((Finset.range pc.xN).filter
      (fun x : ℕ => ¬ PMC9.T3cEv pc ρ ι l k x)).card) (16 * X ^ (-θg))
    (fun k _ => (Finset.card_filter_le _ _).trans (by simp)) hgoodk (by positivity) hxN
  have hK0' : (0 : ℝ) < pc.K := by exact_mod_cast hK1
  have hC' := hC.trans (add_le_add (div_le_div_of_nonneg_right
    (PMC9.card_filter_mem_le _ _) hK0'.le) le_rfl)
  have hbad' : (((pc.kbox.filter (fun k : ℕ => ∃ q' : ℕ, 1 ≤ q' ∧
        (q' : ℝ) ≤ X ^ ρe ∧ (b : ℤ) ^ pc.base.B ∣ (q' : ℤ) *
          (l * (labPG P ρ k (lab0 q) - labPG P ρ k ι).leadingCoeff))).card : ℝ)) / (pc.K : ℝ)
        ≤ Cb * X ^ (-θb) := by
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
    rw [div_le_iff₀ hK0]
    exact hbadk
  -- assemble
  have a1 := mul_le_mul_of_nonneg_left (hpow θb ((min_le_left _ _).trans (min_le_left _ _))) hCb
  have a2 := hpow θg ((min_le_left _ _).trans (min_le_right _ _))
  have a3 := mul_le_mul_of_nonneg_left (hpow ctr (min_le_right _ _)) hCt
  have hB' : PMC9.tmass pc ρ (fun k1 _ z => PMC9.T3cEv pc ρ ι l k1 z) ≤
      (∑ k1 ∈ pc.kbox, ∑ _k2 ∈ pc.kbox, ((((Finset.range pc.xN).filter
        (fun x : ℕ => ¬ PMC9.T3cEv pc ρ ι l k1 x)).card : ℕ) : ℝ)) /
        ((pc.xN : ℝ) * (pc.K : ℝ) ^ 2) + Ct * X ^ (-ctr) := hB
  have a2' := mul_le_mul_of_nonneg_left a2 (by norm_num : (0 : ℝ) ≤ 16)
  have hsplit : (Cb + 16 + Ct) * X ^ (-min (min θb θg) ctr) = Cb * X ^ (-min (min θb θg) ctr)
      + 16 * X ^ (-min (min θb θg) ctr) + Ct * X ^ (-min (min θb θg) ctr) := by ring
  rw [hXr, hsplit]
  calc PMC9.F7 pc ρ ℓ N s l n v (fun _ => false) false ι
      ≤ PMC9.tmass pc ρ (fun k1 _ z => PMC9.T3cEv pc ρ ι l k1 z) := hA
    _ ≤ _ := hB'
    _ ≤ _ := add_le_add hC' le_rfl
    _ ≤ (Cb * X ^ (-θb) + 16 * X ^ (-θg)) + Ct * X ^ (-ctr) :=
        add_le_add (add_le_add hbad' le_rfl) le_rfl
    _ ≤ _ := by linarith

end

end H4P.HL.UR.DC.IntMCP

#print axioms H4P.HL.UR.DC.IntMCP.PMC9.smass_le_tmass
#print axioms H4P.HL.UR.DC.IntMCP.PMC9.f7_event
#print axioms H4P.HL.UR.DC.IntMCP.eq9F7MCPP_of_eq4
