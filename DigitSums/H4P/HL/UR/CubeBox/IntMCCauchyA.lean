import DigitSums.H4P.HL.UR.CubeBox.IntMCGuard2

/-!
# INT (6) for every label on the `S⁺` support: the expansion and one term (G3-CORNERS §5)

**NEW ARGUMENT (G3-CORNERS §5), in Lean.** For the label `P_ι(z) = P(m z + ρ ι)` write the
argument as `m z + ρ ι = x̃ + S̃` with the base point `x̃ = m x + ρ₀` (`ρ₀ = ρ (lab0 q)`, the point
at which `W⁺` lives) and `S̃ = δ + m S`, `δ = ρ ι − ρ₀`, and the shift `W̃ = m w`. Then INT's
expansion (`claim_eq6_decomp` at `x̃`) applies with one more letter `δ`: a product of `L` band
letters `m q_l M u_l`, `j` letters `m Q y` and `t` letters `δ`, times `W̃²`, divided by `b^{p_h}`, is
an integer of size `≤ d U^{L + j + t + 2}` (`U = X^{Δ/10}`, `|δ| ≤ U`) times the `S⁺` slot value
`φ⁺_{(L+2, j, j+t, D)}(x, M) = M^{L+2} m^{L+2+j} P^{[L+2+j+t]}(m x + ρ₀) / b^D` with INT's exponent
`D = p_h − 2a_h − Σ a_l − jA`. So every term is (integer case) `D ≤ 0`, (active case) a slot of
`S⁺` controlled by `W⁺`, or (small case) negligible by `SepOK⁺` (targets `d − r − j' + rμ`).

Here: the letters `MC.tF`, the product lemma `MC.prodF`, the value identity `MC.valF`, the Hasse
bound at `|x̃| ≤ 4X'` (`MC.hasse_bound_abs`), and the one-term bound `MC.termF`.
-/

open Finset Polynomial

namespace H4P.HL.UR.DC.IntMC

open H4P.HL.UR.DC.CubeBox H4P.HL.UR.DC.MultiCorner
open H4 H4.Int H4.IntU
open scoped Classical

namespace MC

/-- the letters of the family expansion: `δ`, and `m ×` INT's letters. -/
def tF {H : ℕ} (b : ℤ) (A : ℕ) (a : Fin H → ℕ) (M : ℤ) (u : Fin H → ℤ) (y : ℤ) (mz δ : ℤ) :
    Option (Option (Fin H)) → ℤ
  | none => δ
  | some c => mz * claim_eq6_t b A a M u y c

theorem prodF {H : ℕ} (b : ℤ) (A : ℕ) (a : Fin H → ℕ) (M : ℤ) (u : Fin H → ℤ) (y : ℤ)
    (mz δ : ℤ) (Ub : ℝ) (hU : 1 ≤ Ub) (hu : ∀ i, |(u i : ℝ)| ≤ Ub) (hy : |(y : ℝ)| ≤ Ub)
    (hδ : |(δ : ℝ)| ≤ Ub) :
    ∀ (N : ℕ) (g : Fin N → Option (Option (Fin H))), ∃ (L : List (Fin H)) (j t : ℕ) (c : ℤ),
      L.length + j + t = N ∧ |(c : ℝ)| ≤ Ub ^ N ∧
      ∏ i, tF b A a M u y mz δ (g i) =
        c * mz ^ (L.length + j) * M ^ L.length * b ^ ((L.map a).sum + j * A) := by
  intro N
  induction N with
  | zero => intro g; exact ⟨[], 0, 0, 1, by simp, by simp, by simp⟩
  | succ N ih =>
    intro g
    obtain ⟨L, j, t, c, hlen, hc, hp⟩ := ih (fun i => g i.succ)
    rw [Fin.prod_univ_succ, hp]
    cases h0 : g 0 with
    | none =>
      refine ⟨L, j, t + 1, c * δ, by omega, ?_, ?_⟩
      · push_cast; rw [abs_mul, pow_succ]
        exact mul_le_mul hc hδ (abs_nonneg _) (by positivity)
      · simp only [tF]; ring
    | some c' =>
      cases c' with
      | none =>
        refine ⟨L, j + 1, t, c * y, by omega, ?_, ?_⟩
        · push_cast; rw [abs_mul, pow_succ]
          exact mul_le_mul hc hy (abs_nonneg _) (by positivity)
        · simp only [tF, claim_eq6_t]; ring
      | some l =>
        refine ⟨l :: L, j, t, c * u l, (by simp; omega), ?_, ?_⟩
        · push_cast; rw [abs_mul, pow_succ]
          exact mul_le_mul hc (hu l) (abs_nonneg _) (by positivity)
        · simp only [tF, claim_eq6_t, List.map_cons, List.sum_cons, List.length_cons]; ring

theorem valF (b : ℕ) (hb : 0 < b) (p ah A α j nL M m : ℕ) (u c κ an : ℤ) :
    ((an * (((m : ℤ) * ((b : ℤ) ^ ah * M * u)) ^ 2 *
        (κ * (c * (m : ℤ) ^ (nL + j) * (M : ℤ) ^ nL * (b : ℤ) ^ (α + j * A)))) : ℤ) : ℝ)
      / (b : ℝ) ^ p =
    (((κ * (c * u ^ 2)) : ℤ) : ℝ) *
      ((M : ℝ) ^ (nL + 2) * (m : ℝ) ^ (nL + 2 + j) * (an : ℝ) /
        (b : ℝ) ^ ((p : ℤ) - 2 * (ah : ℤ) - (α : ℤ) - (j : ℤ) * A)) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hD : (b : ℝ) ^ ((p : ℤ) - 2 * (ah : ℤ) - (α : ℤ) - (j : ℤ) * A) =
      (b : ℝ) ^ p / ((b : ℝ) ^ (2 * ah) * (b : ℝ) ^ α * (b : ℝ) ^ (j * A)) := by
    rw [show ((p : ℤ) - 2 * (ah : ℤ) - (α : ℤ) - (j : ℤ) * A) =
        (p : ℤ) - ((2 * ah + α + j * A : ℕ) : ℤ) by push_cast; ring,
      zpow_sub₀ hb0.ne', zpow_natCast, zpow_natCast, pow_add, pow_add]
  rw [hD]
  push_cast
  field_simp
  ring

/-- the Hasse bound of `claim_eq6_hasse_bound` for `|x| ≤ 4X` (any sign). -/
theorem hasse_bound_abs (P : ℤ[X]) (n : ℕ) (hn : n ≤ P.natDegree) (x : ℤ) (X : ℝ)
    (hX : 1 ≤ X) (hx : |(x : ℝ)| ≤ 4 * X) :
    |(((hasseDeriv n P).eval x : ℤ) : ℝ)| ≤ claim_eq6_KP P * X ^ (P.natDegree - n) := by
  set d := P.natDegree with hd
  have hdeg : (hasseDeriv n P).natDegree = d - n := natDegree_hasseDeriv _ _
  rw [eval_eq_sum_range, hdeg]
  push_cast
  have hX0 : 0 ≤ X := by linarith
  have h1 : ∀ i ∈ range (d - n + 1), |((hasseDeriv n P).coeff i : ℝ) * (x : ℝ) ^ i| ≤
      (2 : ℝ) ^ d * 4 ^ d * X ^ (d - n) * |(P.coeff (i + n) : ℝ)| := by
    intro i hi
    have hi' : i ≤ d - n := by simpa [Nat.lt_succ_iff] using hi
    rw [hasseDeriv_coeff, abs_mul, abs_pow]
    push_cast
    have hc : (((i + n).choose n : ℕ) : ℝ) ≤ 2 ^ d := by
      have : (i + n).choose n ≤ 2 ^ (i + n) := Nat.choose_le_two_pow _ _
      have h2 : (2 : ℕ) ^ (i + n) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this.trans h2
    have hxi : |(x : ℝ)| ^ i ≤ 4 ^ d * X ^ (d - n) := by
      calc |(x : ℝ)| ^ i ≤ (4 * X) ^ i := pow_le_pow_left₀ (abs_nonneg _) hx i
        _ = 4 ^ i * X ^ i := mul_pow _ _ _
        _ ≤ 4 ^ d * X ^ (d - n) :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
            (pow_le_pow_right₀ hX hi') (by positivity) (by positivity)
    have hca : |(((i + n).choose n : ℕ) : ℝ)| = (((i + n).choose n : ℕ) : ℝ) :=
      abs_of_nonneg (by positivity)
    rw [abs_mul, hca]
    calc (((i + n).choose n : ℕ) : ℝ) * |(P.coeff (i + n) : ℝ)| * |(x : ℝ)| ^ i
        ≤ (2 ^ d) * |(P.coeff (i + n) : ℝ)| * (4 ^ d * X ^ (d - n)) := by
          gcongr
      _ = _ := by ring
  calc |∑ i ∈ range (d - n + 1), ((hasseDeriv n P).coeff i : ℝ) * (x : ℝ) ^ i|
      ≤ ∑ i ∈ range (d - n + 1), |((hasseDeriv n P).coeff i : ℝ) * (x : ℝ) ^ i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (d - n + 1), (2 : ℝ) ^ d * 4 ^ d * X ^ (d - n) * |(P.coeff (i + n) : ℝ)| :=
        sum_le_sum h1
    _ = (2 : ℝ) ^ d * 4 ^ d * X ^ (d - n) * ∑ i ∈ range (d - n + 1), |(P.coeff (i + n) : ℝ)| := by
        rw [← mul_sum]
    _ ≤ (2 : ℝ) ^ d * 4 ^ d * X ^ (d - n) * ∑ i ∈ range (d + 1), |(P.coeff i : ℝ)| := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : ∑ i ∈ range (d - n + 1), |(P.coeff (i + n) : ℝ)| =
            ∑ i ∈ Ico n (d + 1), |(P.coeff i : ℝ)| := by
          rw [Finset.sum_Ico_eq_sum_range, show d + 1 - n = d - n + 1 by omega]
          exact sum_congr rfl fun i _ => by rw [add_comm]
        rw [this]
        exact sum_le_sum_of_subset_of_nonneg (fun i hi => by
          simp only [mem_Ico, mem_range] at hi ⊢; omega) (fun _ _ _ => abs_nonneg _)
    _ = claim_eq6_KP P * X ^ (d - n) := by unfold claim_eq6_KP; ring

/-- the constant of the small case for the family: `KP(P) (2b)^d b^d`. -/
noncomputable def KPF (ct : Ctx) : ℝ := claim_eq6_KP ct.P * (2 * (ct.b : ℝ)) ^ ct.d * (ct.b : ℝ) ^ ct.d

theorem KPF_nonneg (ct : Ctx) : 0 ≤ KPF ct := by
  unfold KPF; have := claim_eq6_KP_nonneg ct.P; positivity

/-- the common bound of one family term. -/
noncomputable def BF (ct : Ctx) (c0 : ℝ) : ℝ :=
  (ct.d : ℝ) * ct.Xr ^ (-(19.8 * ct.Δ)) +
      (ct.d : ℝ) * 2 ^ ct.d * KPF ct * (ct.Xr ^ ((ct.d : ℝ) * ct.Δ / 10) * ct.Xr ^ (-c0))

theorem BF_nonneg (ct : Ctx) (c0 : ℝ) (hb : 1 ≤ ct.b) : 0 ≤ BF ct c0 := by
  unfold BF
  have := KPF_nonneg ct
  have : (0 : ℝ) ≤ ct.Xr := by unfold Ctx.Xr; positivity
  positivity

variable (ct : Ctx) {q : ℕ} (m : ℕ) (ρ : (Fin q → Bool) → ℤ)

theorem mem_slotsP_of (r j t : ℕ) (D : ℤ) (h : (r, j, D) ∈ ct.slots) (hn : r + j + t ≤ ct.d) :
    (r, j, j + t, D) ∈ slotsP ct := by
  unfold slotsP
  rw [Finset.mem_image]
  refine ⟨((r, j, D), j + t), ?_, rfl⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨h, by omega⟩, show j ≤ j + t by omega, show r + (j + t) ≤ ct.d by omega⟩

set_option maxHeartbeats 4000000 in
/-- **one term of the family expansion** (G3-CORNERS §5): the `S⁺` slot `(L+2, j, j+t, D)` times
an integer `cm` with `|cm| ≤ d U^{L+j+t+2}`. -/
theorem termF (c0 : ℝ) (l' : ℕ) (hy : claim_eq6_Hyps ct c0 l')
    (hSP : SepOKPlus ct.d ct.pr.m ct.pr.E ct.pr.a0 c0 l')
    (hm1 : 1 ≤ m) (hmb : m ≤ ct.b) (hρ0 : |(ρ (lab0 q) : ℝ)| ≤ ct.Xr)
    (x : ℤ) (hx0 : 0 ≤ x) (hx4 : x < 4 * (ct.Xn : ℤ)) (M : ℕ) (hM : M ∈ ct.Mset)
    (hW : ∀ τ ∈ activeP ct, H4.dist1 (phiP ct m ρ τ x M) < sigP ct τ)
    (h : Fin ct.H) (L : List (Fin ct.H)) (j t : ℕ) (hn : L.length + 2 + j + t ≤ ct.d)
    (cm : ℤ) (hcm : |(cm : ℝ)| ≤ (ct.d : ℝ) * (ct.Xr ^ (ct.Δ / 10)) ^ (L.length + j + t + 2)) :
    H4.dist1 ((cm : ℝ) * phiP ct m ρ (L.length + 2, j, j + t, (ct.bd.p h : ℤ) - 2 * (ct.bd.a h : ℤ)
      - (((L.map (fun l : Fin ct.H => ct.bd.a l)).sum : ℕ) : ℤ) - (j : ℤ) * ct.A) x M)
    ≤ BF ct c0 := by
  have hb := hy.hb
  have hd3 := hy.hd3
  have hν := hy.hν
  have hΔ := hy.hΔ
  have hc0 := hy.hc0
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  have hb0 : (0 : ℝ) < ct.b := by linarith
  have hX1 : 1 ≤ ct.Xr := one_le_pow₀ hb1
  have hX0 : 0 < ct.Xr := by linarith
  have hd0 : (0 : ℝ) < ct.d := by exact_mod_cast (by omega : 0 < ct.d)
  have hKP : 0 ≤ KPF ct := KPF_nonneg ct
  have hB1 : 0 ≤ (ct.d : ℝ) * ct.Xr ^ (-(19.8 * ct.Δ)) := by positivity
  have hB2 : 0 ≤ (ct.d : ℝ) * 2 ^ ct.d * KPF ct *
        (ct.Xr ^ ((ct.d : ℝ) * ct.Δ / 10) * ct.Xr ^ (-c0)) := by positivity
  unfold BF
  have hslot := claim_eq6_slot ct h L j (by omega)
  set D : ℤ := (ct.bd.p h : ℤ) - 2 * (ct.bd.a h : ℤ)
      - (((L.map (fun l : Fin ct.H => ct.bd.a l)).sum : ℕ) : ℤ) - (j : ℤ) * ct.A with hDdef
  have hslotP := mem_slotsP_of ct (L.length + 2) j t D hslot (by omega)
  by_cases hD0 : D ≤ 0
  · -- integer case
    obtain ⟨s, hs⟩ : ∃ s : ℕ, D = -(s : ℤ) := ⟨(-D).toNat, by omega⟩
    have hφ : phiP ct m ρ (L.length + 2, j, j + t, D) x M =
        (((M : ℤ) ^ (L.length + 2) * (m : ℤ) ^ (L.length + 2 + j) *
          (hasseDeriv (L.length + 2 + (j + t)) ct.P).eval ((m : ℤ) * x + ρ (lab0 q)) *
          (ct.b : ℤ) ^ s : ℤ) : ℝ) := by
      unfold phiP
      simp only
      rw [hs, zpow_neg, zpow_natCast]
      push_cast
      field_simp
    rw [hφ, ← Int.cast_mul, claim_eq6_dist1_int]
    linarith
  · have hD0' : 0 < D := not_le.1 hD0
    by_cases hact : (D : ℝ) < (((ct.d : ℝ) - ((L.length + 2 : ℕ) : ℝ) - ((j + t : ℕ) : ℝ) +
        ((L.length + 2 : ℕ) : ℝ) * mu ct.d) * ct.ν)
    · -- active case
      have hmem : (L.length + 2, j, j + t, D) ∈ activeP ct := by
        unfold activeP
        rw [mem_filter]
        exact ⟨hslotP, hD0', hact⟩
      have h1 := hW _ hmem
      have hsig : sigP ct (L.length + 2, j, j + t, D) =
          ct.Xr ^ (-(10 * (((L.length : ℝ) + 2) + ((j : ℝ) + t)) * ct.Δ)) := by
        unfold sigP; push_cast; rfl
      rw [hsig] at h1
      have hN : (2 : ℝ) ≤ (L.length : ℝ) + j + t + 2 := by
        have : (0 : ℝ) ≤ L.length := by positivity
        have : (0 : ℝ) ≤ j := by positivity
        have : (0 : ℝ) ≤ t := by positivity
        linarith
      have hU : (ct.Xr ^ (ct.Δ / 10)) ^ (L.length + j + t + 2) =
          ct.Xr ^ (((L.length : ℝ) + j + t + 2) * (ct.Δ / 10)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
        congr 1; push_cast; ring
      calc H4.dist1 ((cm : ℝ) * phiP ct m ρ (L.length + 2, j, j + t, D) x M)
          ≤ |(cm : ℝ)| * H4.dist1 (phiP ct m ρ (L.length + 2, j, j + t, D) x M) :=
            claim_eq6_dist1_intmul _ _
        _ ≤ |(cm : ℝ)| * ct.Xr ^ (-(10 * (((L.length : ℝ) + 2) + ((j : ℝ) + t)) * ct.Δ)) :=
            mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)
        _ ≤ (ct.d : ℝ) * (ct.Xr ^ (ct.Δ / 10)) ^ (L.length + j + t + 2) *
              ct.Xr ^ (-(10 * (((L.length : ℝ) + 2) + ((j : ℝ) + t)) * ct.Δ)) :=
            mul_le_mul_of_nonneg_right hcm (by positivity)
        _ = (ct.d : ℝ) * ct.Xr ^ (((L.length : ℝ) + j + t + 2) * (ct.Δ / 10) +
              (-(10 * (((L.length : ℝ) + 2) + ((j : ℝ) + t)) * ct.Δ))) := by
            rw [hU, mul_assoc, ← Real.rpow_add hX0]
        _ ≤ (ct.d : ℝ) * ct.Xr ^ (-(19.8 * ct.Δ)) := by
            apply mul_le_mul_of_nonneg_left _ hd0.le
            apply Real.rpow_le_rpow_of_exponent_le hX1
            nlinarith
        _ ≤ _ := le_add_of_nonneg_right hB2
    · -- small case
      have hact' := not_lt.1 hact
      have hm := hy.hm
      have hm0 : (0 : ℝ) < ct.pr.m := by exact_mod_cast hm
      have hmk : (0 : ℝ) < (ct.pr.m : ℝ) ^ ct.pr.k := by positivity
      have hlam : 0 < lam ct.d := by unfold lam; positivity
      have ha0pos : 0 < ct.pr.a0 := lt_of_lt_of_le hlam hy.ha1
      have hν0 : (0 : ℝ) < ct.ν := by exact_mod_cast hν
      have hμ : 0 ≤ mu ct.d := by
        unfold mu; split_ifs
        · norm_num
        · exact hlam.le
      set α : ℕ := (L.map (fun l : Fin ct.H => ct.bd.a l)).sum with hαdef
      set mk : ℝ := (ct.pr.m : ℝ) ^ ct.pr.k with hmkdef
      set lamR : ℝ := lam ct.d with hlamR
      set a0 : ℝ := ct.pr.a0 with ha0
      set σ : ℕ := (L.map hy.ee).sum + hy.ee' h + hy.ee' h with hσdef
      have hσ : σ ∈ nfold (digitSet ct.pr.m ct.pr.E ct.pr.k) (L.length + 2) :=
        claim_eq6_nfold_two _ hy.ee hy.hee L (hy.ee' h) (hy.hee' h)
      have hsep := (hSP ct.pr.k hy.hk (L.length + 2) j (j + t) (by omega) (by omega) (by omega)
        (hy.ll h) (hy.hll h).1 (hy.hll h).2 σ hσ).2
      have hxp_pos : 0 < 2 * lamR * ((hy.ll h : ℝ) + ((hy.ee h : ℝ) - hy.ee' h) / mk) * ct.ν := by
        have := hy.hppos h
        rw [hy.hp h] at this
        exact Nat.ceil_pos.1 this
      have hp1 : 2 * lamR * ((hy.ll h : ℝ) + ((hy.ee h : ℝ) - hy.ee' h) / mk) * ct.ν
          ≤ (ct.bd.p h : ℝ) := by
        rw [hy.hp h]; exact Nat.le_ceil _
      have hp2 : (ct.bd.p h : ℝ) <
          2 * lamR * ((hy.ll h : ℝ) + ((hy.ee h : ℝ) - hy.ee' h) / mk) * ct.ν + 1 := by
        rw [hy.hp h]; exact Nat.ceil_lt_add_one hxp_pos.le
      have hy0 : ∀ i : Fin ct.H, 0 ≤ (a0 + lamR * hy.ee i / mk) * ct.ν := fun i => by
        have := ha0pos; positivity
      have hyl : ∀ i : Fin ct.H, (ct.bd.a i : ℝ) ≤ (a0 + lamR * hy.ee i / mk) * ct.ν := fun i => by
        rw [hy.ha i]; exact Nat.floor_le (hy0 i)
      have hyh : ∀ i : Fin ct.H, (a0 + lamR * hy.ee i / mk) * ct.ν < ct.bd.a i + 1 := fun i => by
        rw [hy.ha i]; exact Nat.lt_floor_add_one _
      have hlist := claim_eq6_list_approx (fun l : Fin ct.H => ct.bd.a l) hy.ee a0 (lamR / mk) ct.ν
        (fun i => by
          have e : a0 + lamR / mk * hy.ee i = a0 + lamR * hy.ee i / mk := by ring
          rw [e]; exact hyl i)
        (fun i => by
          have e : a0 + lamR / mk * hy.ee i = a0 + lamR * hy.ee i / mk := by ring
          rw [e]; exact hyh i) L
      have hA1 : (ct.A : ℝ) ≤ 0.9 * ct.ν := by
        unfold Ctx.A Aex; exact Nat.floor_le (by positivity)
      have hA2 : 0.9 * (ct.ν : ℝ) < ct.A + 1 := by
        unfold Ctx.A Aex; exact Nat.lt_floor_add_one _
      have hDr : (D : ℝ) = (ct.bd.p h : ℝ) - 2 * ct.bd.a h - α - j * ct.A := by
        rw [hDdef]; push_cast; ring
      have hj0 : (0 : ℝ) ≤ j := by positivity
      have hjA1 := mul_le_mul_of_nonneg_left hA1 hj0
      have hjA2 := mul_le_mul_of_nonneg_left hA2.le hj0
      have hNn : (ct.ν : ℝ) * (2 * lamR * (hy.ll h : ℝ) - ((L.length + 2 : ℕ) : ℝ) * a0 - 0.9 * j
            - lamR * σ / mk) =
          2 * lamR * ((hy.ll h : ℝ) + ((hy.ee h : ℝ) - hy.ee' h) / mk) * ct.ν
            - 2 * ((a0 + lamR * hy.ee h / mk) * ct.ν)
            - (L.length * (a0 * ct.ν) + lamR / mk * ct.ν * ((L.map hy.ee).sum : ℕ))
            - j * (0.9 * ct.ν) := by
        simp only [hσdef]; push_cast; field_simp; ring
      have hlist1 := hlist.1
      have hlist2 := hlist.2
      have hyh' := hyl h
      have hyl' := hyh h
      have hdr : ((L.length + 2 : ℕ) : ℝ) + j ≤ ct.d := by
        have : L.length + 2 + j ≤ ct.d := by omega
        exact_mod_cast this
      have hup : (D : ℝ) < (ct.ν : ℝ) * (2 * lamR * (hy.ll h : ℝ) - ((L.length + 2 : ℕ) : ℝ) * a0
            - 0.9 * j - lamR * σ / mk) + 1 + ((L.length + 2 : ℕ) : ℝ) + j := by
        have hr : ((L.length + 2 : ℕ) : ℝ) = L.length + 2 := by push_cast; ring
        rw [hNn, hDr, hr]; linarith
      set Nn : ℝ := 2 * lamR * (hy.ll h : ℝ) - ((L.length + 2 : ℕ) : ℝ) * a0 - 0.9 * j
            - lamR * σ / mk with hNndef
      set T : ℝ := (ct.d : ℝ) - ((L.length + 2 : ℕ) : ℝ) - ((j + t : ℕ) : ℝ) +
        ((L.length + 2 : ℕ) : ℝ) * mu ct.d with hTdef
      have hνc := hy.hνc
      have hNT : -c0 < Nn - T := by
        by_contra hcon
        push Not at hcon
        have h1 : (ct.ν : ℝ) * (Nn - T) ≤ ct.ν * (-c0) := mul_le_mul_of_nonneg_left hcon hν0.le
        have hr : ((L.length + 2 : ℕ) : ℝ) = L.length + 2 := by push_cast; ring
        have hL0 : (0 : ℝ) ≤ L.length := by positivity
        rw [hr] at hup hdr
        have hact'' : T * ct.ν ≤ D := hact'
        nlinarith
      have hsep' : c0 ≤ |Nn - T| := by
        have e : (ct.d : ℝ) - ((L.length + 2 : ℕ) : ℝ) - ((j + t : ℕ) : ℝ) +
            ((L.length + 2 : ℕ) : ℝ) * mu ct.d = T := rfl
        convert hsep using 3
      have hge : c0 ≤ Nn - T := by
        rcases le_abs.1 hsep' with h1 | h1
        · exact h1
        · linarith
      set s : ℕ := ct.d - (L.length + 2 + (j + t)) with hsdef
      have hDfin : ((s : ℝ) + ((L.length + 2 : ℕ) : ℝ) * mu ct.d + c0) * ct.ν ≤ D := by
        have hs : (s : ℝ) = (ct.d : ℝ) - ((L.length + 2 : ℕ) : ℝ) - ((j + t : ℕ) : ℝ) := by
          rw [hsdef, Nat.cast_sub (by omega)]; push_cast; ring
        rw [hs]
        have h1 : (ct.ν : ℝ) * (T + c0) ≤ ct.ν * Nn := mul_le_mul_of_nonneg_left (by linarith) hν0.le
        have hlo : (ct.ν : ℝ) * Nn ≤ D := by
          have hr : ((L.length + 2 : ℕ) : ℝ) = L.length + 2 := by push_cast; ring
          rw [hNndef, hNn, hDr]; nlinarith
        have : ((ct.d : ℝ) - ((L.length + 2 : ℕ) : ℝ) - ((j + t : ℕ) : ℝ) +
            ((L.length + 2 : ℕ) : ℝ) * mu ct.d + c0) = T + c0 := by rw [hTdef]
        rw [this]; linarith
      have hMle : (M : ℝ) ≤ 2 * ct.Xr ^ mu ct.d := by
        unfold Ctx.Mset at hM
        rw [mem_Icc] at hM
        exact (Nat.cast_le.2 hM.2).trans (Nat.floor_le (by positivity))
      -- the base point `x̃ = m x + ρ₀`
      have hx4' : (x : ℝ) ≤ 4 * ct.Xr := by
        have : (x : ℝ) < 4 * ((ct.Xn : ℕ) : ℝ) := by exact_mod_cast hx4
        have e : ((ct.Xn : ℕ) : ℝ) = ct.Xr := by simp [Ctx.Xn, Ctx.Xr]
        rw [e] at this; exact this.le
      have hxr0 : (0 : ℝ) ≤ x := by exact_mod_cast hx0
      have hmR : (m : ℝ) ≤ ct.b := by exact_mod_cast hmb
      have hm0' : (0 : ℝ) ≤ m := by positivity
      set X' : ℝ := 2 * (ct.b : ℝ) * ct.Xr with hX'
      have hX'1 : 1 ≤ X' := by rw [hX']; nlinarith
      have hxt : |((((m : ℤ) * x + ρ (lab0 q) : ℤ)) : ℝ)| ≤ 4 * X' := by
        push_cast
        calc |(m : ℝ) * x + ρ (lab0 q)| ≤ |(m : ℝ) * x| + |(ρ (lab0 q) : ℝ)| := abs_add_le _ _
          _ ≤ ct.b * (4 * ct.Xr) + ct.Xr := by
              rw [abs_of_nonneg (mul_nonneg hm0' hxr0)]
              have := mul_le_mul hmR hx4' hxr0 (by positivity)
              linarith
          _ ≤ 4 * X' := by rw [hX']; nlinarith
      have hasse := hasse_bound_abs ct.P (L.length + 2 + (j + t)) (by show _ ≤ ct.d; omega)
        ((m : ℤ) * x + ρ (lab0 q)) X' hX'1 hxt
      have hXr : ct.Xr = (ct.b : ℝ) ^ ct.ν := rfl
      have hX's : X' ^ s ≤ (2 * (ct.b : ℝ)) ^ ct.d * ((ct.b : ℝ) ^ ct.ν) ^ s := by
        rw [hX', mul_pow, ← hXr]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact pow_le_pow_right₀ (by nlinarith) (by omega)
      set an : ℤ := (hasseDeriv (L.length + 2 + (j + t)) ct.P).eval ((m : ℤ) * x + ρ (lab0 q))
        with han
      have hmpow : (m : ℝ) ^ (L.length + 2 + j) ≤ (ct.b : ℝ) ^ ct.d :=
        (pow_le_pow_left₀ hm0' hmR _).trans (pow_le_pow_right₀ hb1 (by omega))
      have ha' : |(m : ℝ) ^ (L.length + 2 + j) * (an : ℝ)| ≤ KPF ct * ((ct.b : ℝ) ^ ct.ν) ^ s := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have hs' : ct.P.natDegree - (L.length + 2 + (j + t)) = s := rfl
        rw [hs'] at hasse
        calc (m : ℝ) ^ (L.length + 2 + j) * |(an : ℝ)|
            ≤ (ct.b : ℝ) ^ ct.d * (claim_eq6_KP ct.P * ((2 * (ct.b : ℝ)) ^ ct.d *
                ((ct.b : ℝ) ^ ct.ν) ^ s)) :=
              mul_le_mul hmpow (hasse.trans (mul_le_mul_of_nonneg_left hX's
                (claim_eq6_KP_nonneg _))) (abs_nonneg _) (by positivity)
          _ = KPF ct * ((ct.b : ℝ) ^ ct.ν) ^ s := by unfold KPF; ring
      have hMle' : (M : ℝ) ≤ 2 * ((ct.b : ℝ) ^ ct.ν) ^ mu ct.d := by rw [← hXr]; exact hMle
      have hsm := claim_eq6_small ct.b hb ct.ν (L.length + 2) s
        (mu ct.d) c0 (KPF ct) hμ hKP (M : ℝ)
        ((m : ℝ) ^ (L.length + 2 + j) * (an : ℝ)) (Nat.cast_nonneg _) hMle' ha' D hDfin
      have hφ : phiP ct m ρ (L.length + 2, j, j + t, D) x M =
          (M : ℝ) ^ (L.length + 2) * ((m : ℝ) ^ (L.length + 2 + j) * (an : ℝ)) /
            (ct.b : ℝ) ^ D := by
        unfold phiP; simp only; rw [han]; ring
      have hUge : 1 ≤ ct.Xr ^ (ct.Δ / 10) := Real.one_le_rpow hX1 (by positivity)
      have hUN : (ct.Xr ^ (ct.Δ / 10)) ^ (L.length + j + t + 2) ≤ (ct.Xr ^ (ct.Δ / 10)) ^ ct.d :=
        pow_le_pow_right₀ hUge (by omega)
      have h2r : (2 : ℝ) ^ (L.length + 2) ≤ 2 ^ ct.d :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hXc : 0 ≤ ct.Xr ^ (-c0) := by positivity
      have hUd : (ct.Xr ^ (ct.Δ / 10)) ^ ct.d = ct.Xr ^ ((ct.d : ℝ) * ct.Δ / 10) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; congr 1; ring
      rw [← hφ, ← hXr] at hsm
      calc H4.dist1 ((cm : ℝ) * phiP ct m ρ (L.length + 2, j, j + t, D) x M)
          ≤ |(cm : ℝ) * phiP ct m ρ (L.length + 2, j, j + t, D) x M| :=
            claim_eq6_dist1_le_abs' _
        _ = |(cm : ℝ)| * |phiP ct m ρ (L.length + 2, j, j + t, D) x M| := abs_mul _ _
        _ ≤ ((ct.d : ℝ) * (ct.Xr ^ (ct.Δ / 10)) ^ (L.length + j + t + 2)) *
              (2 ^ (L.length + 2) * KPF ct * ct.Xr ^ (-c0)) :=
            mul_le_mul hcm hsm (abs_nonneg _) (by positivity)
        _ ≤ ((ct.d : ℝ) * (ct.Xr ^ (ct.Δ / 10)) ^ ct.d) *
              (2 ^ ct.d * KPF ct * ct.Xr ^ (-c0)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hUN hd0.le)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2r hKP) hXc)
              (by positivity) (by positivity)
        _ = (ct.d : ℝ) * 2 ^ ct.d * KPF ct *
              (ct.Xr ^ ((ct.d : ℝ) * ct.Δ / 10) * ct.Xr ^ (-c0)) := by rw [hUd]; ring
        _ ≤ _ := le_add_of_nonneg_left hB1

end MC

end H4P.HL.UR.DC.IntMC

#print axioms H4P.HL.UR.DC.IntMC.MC.prodF
#print axioms H4P.HL.UR.DC.IntMC.MC.valF
#print axioms H4P.HL.UR.DC.IntMC.MC.hasse_bound_abs
#print axioms H4P.HL.UR.DC.IntMC.MC.termF
