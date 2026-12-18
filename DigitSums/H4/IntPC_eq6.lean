import Mathlib
import DigitSums.H4.IntPairSkeleton

open Finset Polynomial
open scoped Classical
set_option linter.unusedVariables false

namespace H4.IntP

open H4.Int

noncomputable section

lemma claimP_eq6_Pk_deg (P : ℤ[X]) (k : ℕ) (hk : k ≠ 0) :
    (Pk P k).natDegree = P.natDegree := by
  unfold Pk
  rw [natDegree_comp, natDegree_C_mul_X _ (by exact_mod_cast hk), mul_one]

lemma claimP_eq6_congr (c1 c2 : Ctx) (hb : c1.b = c2.b) (hpr : c1.pr = c2.pr)
    (hν : c1.ν = c2.ν) (hbd : c1.bd = c2.bd) (hd : c1.d = c2.d) :
    c1.slots = c2.slots ∧ c1.sig = c2.sig ∧ c1.Mset = c2.Mset ∧ c1.Δ = c2.Δ := by
  obtain ⟨b1, P1, pr1, ν1, bd1⟩ := c1
  obtain ⟨b2, P2, pr2, ν2, bd2⟩ := c2
  simp only at hb hpr hν hbd
  subst hb hpr hν hbd
  unfold Ctx.d at hd
  simp only at hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Ctx.slots, Ctx.d, Ctx.H, Ctx.A, hd]
  · funext τ; simp only [Ctx.sig, Ctx.Δ, Ctx.d, Ctx.Xr, hd]
  · simp only [Ctx.Mset, Ctx.d, Ctx.Xr, hd]
  · simp only [Ctx.Δ, Ctx.d, hd]

lemma claimP_eq6_lab (pc : PCtx) (k : ℕ) (hk : k ≠ 0) :
    (pc.lab k).d = pc.base.d ∧ (pc.lab k).slots = pc.base.slots ∧ (pc.lab k).sig = pc.base.sig ∧
      (pc.lab k).Mset = pc.base.Mset ∧ (pc.lab k).Δ = pc.base.Δ := by
  have hd : (pc.lab k).d = pc.base.d := claimP_eq6_Pk_deg pc.P k hk
  exact ⟨hd, claimP_eq6_congr (pc.lab k) pc.base rfl rfl rfl rfl hd⟩

def claimP_eq6_Kl (P : ℤ[X]) (c : ℝ) : ℝ :=
  2 ^ P.natDegree * c ^ P.natDegree * ∑ n ∈ range (P.natDegree + 1), ∑ i ∈ range (P.natDegree + 1),
    (((i + n).choose n : ℕ) : ℝ) * |(P.coeff (i + n) : ℝ)|

lemma claimP_eq6_Kl_nonneg (P : ℤ[X]) (c : ℝ) (hc : 0 ≤ c) : 0 ≤ claimP_eq6_Kl P c := by
  unfold claimP_eq6_Kl; positivity

lemma claimP_eq6_hK (P : ℤ[X]) (k : ℕ) (hk : k ≠ 0) (X c t : ℝ) (hX : 1 ≤ X) (hc : 1 ≤ c)
    (ht : 0 ≤ t) (hkT : (k : ℝ) ≤ 2 * X ^ t) :
    ∀ z : ℤ, |(z : ℝ)| ≤ c * X → ∀ n ≤ P.natDegree,
      |(((hasseDeriv n (Pk P k)).eval z : ℤ) : ℝ)|
        ≤ claimP_eq6_Kl P c * X ^ ((P.natDegree : ℝ) - n + P.natDegree * t) := by
  intro z hz n hn
  set d := P.natDegree with hdd
  have hX0 : 0 < X := by linarith
  have hT1 : 1 ≤ X ^ t := Real.one_le_rpow hX ht
  have hQd : (Pk P k).natDegree = d := claimP_eq6_Pk_deg P k hk
  have hlt : (hasseDeriv n (Pk P k)).natDegree < d + 1 := by
    have := natDegree_hasseDeriv_le (Pk P k) n; omega
  have hev : (((hasseDeriv n (Pk P k)).eval z : ℤ) : ℝ) = ∑ i ∈ range (d + 1),
      ((((i + n).choose n : ℕ) : ℝ) * (P.coeff (i + n) : ℝ) * (k : ℝ) ^ (i + n)) * (z : ℝ) ^ i := by
    rw [eval_eq_sum_range' hlt]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hasseDeriv_coeff, Pk, comp_C_mul_X_coeff]; push_cast; ring
  set Bd : ℝ := 2 ^ d * c ^ d * (X ^ t) ^ d * X ^ (d - n) with hBd
  have hterm : ∀ i ∈ range (d + 1), |((((i + n).choose n : ℕ) : ℝ) * (P.coeff (i + n) : ℝ) * (k : ℝ) ^ (i + n))
      * (z : ℝ) ^ i| ≤ (((i + n).choose n : ℕ) : ℝ) * |(P.coeff (i + n) : ℝ)| * Bd := by
    intro i hi
    by_cases hin : i + n ≤ d
    · rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast, Nat.abs_cast, hBd]
      have h1 : (k : ℝ) ^ (i + n) ≤ 2 ^ d * (X ^ t) ^ d := by
        calc (k : ℝ) ^ (i + n) ≤ (2 * X ^ t) ^ (i + n) := pow_le_pow_left₀ (by positivity) hkT _
          _ ≤ (2 * X ^ t) ^ d := pow_le_pow_right₀ (by nlinarith) hin
          _ = 2 ^ d * (X ^ t) ^ d := mul_pow _ _ _
      have h2 : |(z : ℝ)| ^ i ≤ c ^ d * X ^ (d - n) := by
        calc |(z : ℝ)| ^ i ≤ (c * X) ^ i := pow_le_pow_left₀ (abs_nonneg _) hz _
          _ ≤ (c * X) ^ (d - n) := pow_le_pow_right₀ (by nlinarith) (by omega)
          _ = c ^ (d - n) * X ^ (d - n) := mul_pow _ _ _
          _ ≤ c ^ d * X ^ (d - n) := mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ hc (by omega)) (by positivity)
      calc (((i + n).choose n : ℕ) : ℝ) * |(P.coeff (i + n) : ℝ)| * (k : ℝ) ^ (i + n) * |(z : ℝ)| ^ i
          ≤ (((i + n).choose n : ℕ) : ℝ) * |(P.coeff (i + n) : ℝ)| * (2 ^ d * (X ^ t) ^ d)
              * (c ^ d * X ^ (d - n)) := by gcongr
        _ = _ := by ring
    · push_neg at hin
      have : P.coeff (i + n) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [this]; simp
  have hsum : ∑ i ∈ range (d + 1), (((i + n).choose n : ℕ) : ℝ) * |(P.coeff (i + n) : ℝ)|
      ≤ ∑ n' ∈ range (d + 1), ∑ i ∈ range (d + 1), (((i + n').choose n' : ℕ) : ℝ) * |(P.coeff (i + n') : ℝ)| :=
    Finset.single_le_sum (f := fun n' => ∑ i ∈ range (d + 1),
      (((i + n').choose n' : ℕ) : ℝ) * |(P.coeff (i + n') : ℝ)|) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (by omega))
  have hXe : X ^ ((d : ℝ) - n + d * t) = X ^ (d - n) * (X ^ t) ^ d := by
    rw [Real.rpow_add hX0, ← Real.rpow_mul_natCast hX0.le, mul_comm t]
    congr 1
    rw [← Nat.cast_sub hn, Real.rpow_natCast]
  rw [hev, hXe]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_mul]
  unfold claimP_eq6_Kl
  rw [← hdd]
  have hB0 : 0 ≤ Bd := by positivity
  calc (∑ i ∈ range (d + 1), (((i + n).choose n : ℕ) : ℝ) * |(P.coeff (i + n) : ℝ)|) * Bd
      ≤ (∑ n' ∈ range (d + 1), ∑ i ∈ range (d + 1), (((i + n').choose n' : ℕ) : ℝ) * |(P.coeff (i + n') : ℝ)|) * Bd :=
        mul_le_mul_of_nonneg_right hsum hB0
    _ = _ := by rw [hBd]; ring

lemma claimP_eq6_W_prod (pc : PCtx) (w : ℝ) (x : ℤ) (M k1 k2 : ℕ) :
    pc.W w x M k1 k2 = ∏ p ∈ pc.activeP ×ˢ (Finset.univ : Finset Bool),
      ptent (w * pc.base.sig p.1) ((pc.lab (kOf k1 k2 p.2)).phi p.1 x M) := by
  unfold PCtx.W
  rw [Finset.prod_product]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [Fintype.prod_bool]
  simp only [kOf, ite_true, Bool.false_eq_true, ite_false]
  ring

lemma claimP_eq6_H_bound (P : ℤ[X]) (pr : Prm) (ν : ℕ) (s : ℝ) (bd : Bands)
    (hB : BandsOKP P pr ν s bd) :
    (bd.H : ℝ) * (Dl P.natDegree pr * ν / 4) ≤ (topP P.natDegree ν s pr.CP : ℝ) := by
  obtain ⟨hH1, hbot, htop, hcont, hall⟩ := hB
  have key : ∀ h, h < bd.H → ((h : ℝ) + 1) * (Dl P.natDegree pr * ν / 4) ≤ (bd.top h : ℝ) - bd.bot 0 := by
    intro h
    induction h with
    | zero => intro hh; have := (hall 0 hh).1; simp only [Nat.cast_zero, zero_add, one_mul]; exact this
    | succ h ih =>
      intro hh
      have h1 := ih (by omega)
      have h2 := (hall (h + 1) hh).1
      have h3 := hcont h hh
      rw [h3] at h1
      push_cast
      linarith
  have := key (bd.H - 1) (by omega)
  rw [htop, hbot] at this
  have e : ((bd.H - 1 : ℕ) : ℝ) + 1 = bd.H := by
    rw [Nat.cast_sub hH1]; ring
  rw [e] at this
  have : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
  linarith

lemma claimP_eq6_small (b : ℕ) (hb : 2 ≤ b) (ν r s : ℕ) (μ c0 KP ee : ℝ) (hμ : 0 ≤ μ)
    (hKP : 0 ≤ KP) (M a : ℝ) (hM0 : 0 ≤ M) (hM : M ≤ 2 * ((b : ℝ) ^ ν) ^ μ)
    (ha : |a| ≤ KP * ((b : ℝ) ^ ν) ^ ((s : ℝ) + ee)) (D : ℤ)
    (hD : ((s : ℝ) + r * μ + ee + c0) * ν ≤ D) :
    |M ^ r * a / (b : ℝ) ^ D| ≤ 2 ^ r * KP * ((b : ℝ) ^ ν) ^ (-c0) := by
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0 : ℝ) < b := by linarith
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  have hXe : ∀ e : ℝ, X ^ e = (b : ℝ) ^ ((ν : ℝ) * e) := by
    intro e
    rw [hXdef, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
  have hbD : X ^ ((s : ℝ) + r * μ + ee + c0) ≤ (b : ℝ) ^ D := by
    rw [hXe, ← Real.rpow_intCast]
    apply Real.rpow_le_rpow_of_exponent_le hb1
    linarith
  have hbDpos : 0 < (b : ℝ) ^ D := zpow_pos hb0 _
  have hM2 : M ^ r ≤ 2 ^ r * X ^ ((r : ℝ) * μ) := by
    calc M ^ r ≤ (2 * X ^ μ) ^ r := pow_le_pow_left₀ hM0 hM r
      _ = 2 ^ r * X ^ ((r : ℝ) * μ) := by
          rw [mul_pow, ← Real.rpow_natCast (X ^ μ) r, ← Real.rpow_mul hX0.le, mul_comm μ]
  rw [abs_div, abs_mul, abs_of_pos hbDpos, abs_of_nonneg (pow_nonneg hM0 r), div_le_iff₀ hbDpos]
  have h1 : M ^ r * |a| ≤ 2 ^ r * X ^ ((r : ℝ) * μ) * (KP * X ^ ((s : ℝ) + ee)) :=
    mul_le_mul hM2 ha (abs_nonneg _) (by positivity)
  have h2 : 2 ^ r * KP * X ^ (-c0) * X ^ ((s : ℝ) + r * μ + ee + c0) =
      2 ^ r * X ^ ((r : ℝ) * μ) * (KP * X ^ ((s : ℝ) + ee)) := by
    have : X ^ (-c0) * X ^ ((s : ℝ) + r * μ + ee + c0) = X ^ ((r : ℝ) * μ) * X ^ ((s : ℝ) + ee) := by
      rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; congr 1; ring
    calc 2 ^ r * KP * X ^ (-c0) * X ^ ((s : ℝ) + r * μ + ee + c0)
        = 2 ^ r * KP * (X ^ (-c0) * X ^ ((s : ℝ) + r * μ + ee + c0)) := by ring
      _ = _ := by rw [this]; ring
  calc M ^ r * |a| ≤ 2 ^ r * X ^ ((r : ℝ) * μ) * (KP * X ^ ((s : ℝ) + ee)) := h1
    _ = 2 ^ r * KP * X ^ (-c0) * X ^ ((s : ℝ) + r * μ + ee + c0) := h2.symm
    _ ≤ 2 ^ r * KP * X ^ (-c0) * (b : ℝ) ^ D :=
        mul_le_mul_of_nonneg_left hbD (by positivity)

set_option maxHeartbeats 4000000 in
lemma claimP_eq6_term (ct : Ctx) (act : Finset (ℕ × ℕ × ℤ)) (tt : ℝ) (hd3 : 3 ≤ ct.d) (hb : 2 ≤ ct.b) (hν : 1 ≤ ct.ν)
    (c0 : ℝ) (hc0 : 0 < c0) (l' : ℕ)
    (hactI : ∀ τ, τ ∈ act ↔ τ ∈ ct.slots ∧ 0 < τ.2.2 ∧
      (τ.2.2 : ℝ) < ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d + ct.d * tt) * ct.ν)
    (hSep : SepOKP ct.d ct.pr.m ct.pr.E ct.pr.a0 c0 l' tt) (hk : l' ≤ ct.pr.k)
    (ha1 : lam ct.d ≤ ct.pr.a0) (hνc : ((ct.d : ℝ) + 1) < c0 * ct.ν)
    (hΔ : 0 < ct.Δ) (hm : 1 ≤ ct.pr.m)
    (ll : Fin ct.H → ℤ) (ee ee' : Fin ct.H → ℕ)
    (hll : ∀ i, 0 ≤ ll i ∧ ll i ≤ lmaxP ct.d)
    (hee : ∀ i, ee i ∈ digitSet ct.pr.m ct.pr.E ct.pr.k)
    (hee' : ∀ i, ee' i ∈ digitSet ct.pr.m ct.pr.E ct.pr.k)
    (hp : ∀ i : Fin ct.H, ct.bd.p i = ⌈2 * lam ct.d * ((ll i : ℝ) +
      ((ee i : ℝ) - ee' i) / (ct.pr.m : ℝ) ^ ct.pr.k) * ct.ν⌉₊)
    (ha : ∀ i : Fin ct.H, ct.bd.a i =
      ⌊(ct.pr.a0 + lam ct.d * ee i / (ct.pr.m : ℝ) ^ ct.pr.k) * ct.ν⌋₊)
    (hppos : ∀ i : Fin ct.H, 0 < ct.bd.p i)
    (x : ℤ) (Kc : ℝ) (hKc : 0 ≤ Kc)
    (hK : ∀ n ≤ ct.d, |(((hasseDeriv n ct.P).eval x : ℤ) : ℝ)| ≤ Kc * ct.Xr ^ ((ct.d : ℝ) - n + ct.d * tt))
    (M : ℕ) (hM : M ∈ ct.Mset)
    (hW : ∀ τ ∈ act, H4.dist1 (ct.phi τ x M) < ct.sig τ)
    (h : Fin ct.H) (L : List (Fin ct.H)) (j : ℕ) (hn : L.length + 2 + j ≤ ct.d)
    (cm : ℤ) (hcm : |(cm : ℝ)| ≤ (ct.d : ℝ) * (ct.Xr ^ (ct.Δ / 10)) ^ (L.length + j + 2)) :
    H4.dist1 ((cm : ℝ) * ct.phi (L.length + 2, j, (ct.bd.p h : ℤ) - 2 * (ct.bd.a h : ℤ)
      - (((L.map (fun l : Fin ct.H => ct.bd.a l)).sum : ℕ) : ℤ) - (j : ℤ) * ct.A) x M)
    ≤ (ct.d : ℝ) * ct.Xr ^ (-(19.8 * ct.Δ)) +
      (ct.d : ℝ) * 2 ^ ct.d * Kc *
        (ct.Xr ^ ((ct.d : ℝ) * ct.Δ / 10) * ct.Xr ^ (-c0)) := by
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  have hb0 : (0 : ℝ) < ct.b := by linarith
  have hX1 : 1 ≤ ct.Xr := one_le_pow₀ hb1
  have hX0 : 0 < ct.Xr := by linarith
  have hd0 : (0 : ℝ) < ct.d := by exact_mod_cast (by omega : 0 < ct.d)
  have hKP : 0 ≤ Kc := hKc
  have hB1 : 0 ≤ (ct.d : ℝ) * ct.Xr ^ (-(19.8 * ct.Δ)) := by positivity
  have hB2 : 0 ≤ (ct.d : ℝ) * 2 ^ ct.d * Kc *
        (ct.Xr ^ ((ct.d : ℝ) * ct.Δ / 10) * ct.Xr ^ (-c0)) := by positivity
  have hslot := claim_eq6_slot ct h L j hn
  set D : ℤ := (ct.bd.p h : ℤ) - 2 * (ct.bd.a h : ℤ)
      - (((L.map (fun l : Fin ct.H => ct.bd.a l)).sum : ℕ) : ℤ) - (j : ℤ) * ct.A with hDdef
  by_cases hD0 : D ≤ 0
  · -- integer case
    obtain ⟨t, ht⟩ : ∃ t : ℕ, D = -(t : ℤ) := ⟨(-D).toNat, by omega⟩
    have hφ : ct.phi (L.length + 2, j, D) x M =
        (((M : ℤ) ^ (L.length + 2) * (hasseDeriv (L.length + 2 + j) ct.P).eval x *
          (ct.b : ℤ) ^ t : ℤ) : ℝ) := by
      unfold Ctx.phi
      simp only
      rw [ht, zpow_neg, zpow_natCast]
      push_cast
      field_simp
    rw [hφ, ← Int.cast_mul, claim_eq6_dist1_int]
    linarith
  · have hD0' : 0 < D := not_le.1 hD0
    by_cases hact : (D : ℝ) < (((ct.d : ℝ) - ((L.length + 2 : ℕ) : ℝ) - j +
        ((L.length + 2 : ℕ) : ℝ) * mu ct.d + ct.d * tt) * ct.ν)
    · -- active case
      have hmem : (L.length + 2, j, D) ∈ act := (hactI _).mpr ⟨hslot, hD0', by simpa using hact⟩
      have h1 := hW _ hmem
      have hsig : ct.sig (L.length + 2, j, D) =
          ct.Xr ^ (-(10 * (((L.length : ℝ) + 2) + j) * ct.Δ)) := by
        unfold Ctx.sig; push_cast; rfl
      rw [hsig] at h1
      have hN : (2 : ℝ) ≤ (L.length : ℝ) + j + 2 := by
        have : (0 : ℝ) ≤ L.length := by positivity
        have : (0 : ℝ) ≤ j := by positivity
        linarith
      have hU : (ct.Xr ^ (ct.Δ / 10)) ^ (L.length + j + 2) =
          ct.Xr ^ (((L.length : ℝ) + j + 2) * (ct.Δ / 10)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
        congr 1; push_cast; ring
      calc H4.dist1 ((cm : ℝ) * ct.phi (L.length + 2, j, D) x M)
          ≤ |(cm : ℝ)| * H4.dist1 (ct.phi (L.length + 2, j, D) x M) :=
            claim_eq6_dist1_intmul _ _
        _ ≤ |(cm : ℝ)| * ct.Xr ^ (-(10 * (((L.length : ℝ) + 2) + j) * ct.Δ)) :=
            mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)
        _ ≤ (ct.d : ℝ) * (ct.Xr ^ (ct.Δ / 10)) ^ (L.length + j + 2) *
              ct.Xr ^ (-(10 * (((L.length : ℝ) + 2) + j) * ct.Δ)) :=
            mul_le_mul_of_nonneg_right hcm (by positivity)
        _ = (ct.d : ℝ) * ct.Xr ^ (((L.length : ℝ) + j + 2) * (ct.Δ / 10) +
              (-(10 * (((L.length : ℝ) + 2) + j) * ct.Δ))) := by
            rw [hU, mul_assoc, ← Real.rpow_add hX0]
        _ ≤ (ct.d : ℝ) * ct.Xr ^ (-(19.8 * ct.Δ)) := by
            apply mul_le_mul_of_nonneg_left _ hd0.le
            apply Real.rpow_le_rpow_of_exponent_le hX1
            nlinarith
        _ ≤ _ := le_add_of_nonneg_right hB2
    · -- small case
      have hact' := not_lt.1 hact
      have hm0 : (0 : ℝ) < ct.pr.m := by exact_mod_cast hm
      have hmk : (0 : ℝ) < (ct.pr.m : ℝ) ^ ct.pr.k := by positivity
      have hlam : 0 < lam ct.d := by unfold lam; positivity
      have ha0pos : 0 < ct.pr.a0 := lt_of_lt_of_le hlam ha1
      have hν0 : (0 : ℝ) < ct.ν := by exact_mod_cast hν
      have hμ : 0 ≤ mu ct.d := by
        unfold mu; split_ifs
        · norm_num
        · exact hlam.le
      set α : ℕ := (L.map (fun l : Fin ct.H => ct.bd.a l)).sum with hαdef
      set mk : ℝ := (ct.pr.m : ℝ) ^ ct.pr.k with hmkdef
      set lamR : ℝ := lam ct.d with hlamR
      set a0 : ℝ := ct.pr.a0 with ha0
      set σ : ℕ := (L.map ee).sum + ee' h + ee' h with hσdef
      have hσ : σ ∈ nfold (digitSet ct.pr.m ct.pr.E ct.pr.k) (L.length + 2) :=
        claim_eq6_nfold_two _ ee hee L (ee' h) (hee' h)
      have hsep := (hSep ct.pr.k hk (L.length + 2) j (by omega) (by omega) (ll h) (hll h).1
        (hll h).2 σ hσ).2
      have hxp_pos : 0 < 2 * lamR * ((ll h : ℝ) + ((ee h : ℝ) - ee' h) / mk) * ct.ν := by
        have := hppos h
        rw [hp h] at this
        exact Nat.ceil_pos.1 this
      have hp1 : 2 * lamR * ((ll h : ℝ) + ((ee h : ℝ) - ee' h) / mk) * ct.ν ≤ (ct.bd.p h : ℝ) := by
        rw [hp h]; exact Nat.le_ceil _
      have hp2 : (ct.bd.p h : ℝ) < 2 * lamR * ((ll h : ℝ) + ((ee h : ℝ) - ee' h) / mk) * ct.ν + 1 := by
        rw [hp h]; exact Nat.ceil_lt_add_one hxp_pos.le
      have hy0 : ∀ i : Fin ct.H, 0 ≤ (a0 + lamR * ee i / mk) * ct.ν := fun i => by
        have := ha0pos; positivity
      have hyl : ∀ i : Fin ct.H, (ct.bd.a i : ℝ) ≤ (a0 + lamR * ee i / mk) * ct.ν := fun i => by
        rw [ha i]; exact Nat.floor_le (hy0 i)
      have hyh : ∀ i : Fin ct.H, (a0 + lamR * ee i / mk) * ct.ν < ct.bd.a i + 1 := fun i => by
        rw [ha i]; exact Nat.lt_floor_add_one _
      have hlist := claim_eq6_list_approx (fun l : Fin ct.H => ct.bd.a l) ee a0 (lamR / mk) ct.ν
        (fun i => by
          have e : a0 + lamR / mk * ee i = a0 + lamR * ee i / mk := by ring
          rw [e]; exact hyl i)
        (fun i => by
          have e : a0 + lamR / mk * ee i = a0 + lamR * ee i / mk := by ring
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
      have hNn : (ct.ν : ℝ) * (2 * lamR * (ll h : ℝ) - ((L.length + 2 : ℕ) : ℝ) * a0 - 0.9 * j
            - lamR * σ / mk) =
          2 * lamR * ((ll h : ℝ) + ((ee h : ℝ) - ee' h) / mk) * ct.ν
            - 2 * ((a0 + lamR * ee h / mk) * ct.ν)
            - (L.length * (a0 * ct.ν) + lamR / mk * ct.ν * ((L.map ee).sum : ℕ))
            - j * (0.9 * ct.ν) := by
        simp only [hσdef]; push_cast; field_simp; ring
      have hlist1 := hlist.1
      have hlist2 := hlist.2
      have hyh' := hyl h
      have hyl' := hyh h
      have hdr : ((L.length + 2 : ℕ) : ℝ) + j ≤ ct.d := by exact_mod_cast hn
      have hlo : (ct.ν : ℝ) * (2 * lamR * (ll h : ℝ) - ((L.length + 2 : ℕ) : ℝ) * a0 - 0.9 * j
            - lamR * σ / mk) ≤ D := by
        rw [hNn, hDr]; nlinarith
      have hup : (D : ℝ) < (ct.ν : ℝ) * (2 * lamR * (ll h : ℝ) - ((L.length + 2 : ℕ) : ℝ) * a0
            - 0.9 * j - lamR * σ / mk) + 1 + ((L.length + 2 : ℕ) : ℝ) + j := by
        have hr : ((L.length + 2 : ℕ) : ℝ) = L.length + 2 := by push_cast; ring
        rw [hNn, hDr, hr]; linarith
      set Nn : ℝ := 2 * lamR * (ll h : ℝ) - ((L.length + 2 : ℕ) : ℝ) * a0 - 0.9 * j
            - lamR * σ / mk with hNndef
      set T : ℝ := (ct.d : ℝ) - ((L.length + 2 : ℕ) : ℝ) - j + ((L.length + 2 : ℕ) : ℝ) * mu ct.d
        + ct.d * tt with hTdef
      have hNT : -c0 < Nn - T := by
        by_contra hcon
        push Not at hcon
        have h1 : (ct.ν : ℝ) * (Nn - T) ≤ ct.ν * (-c0) := mul_le_mul_of_nonneg_left hcon hν0.le
        have hr : ((L.length + 2 : ℕ) : ℝ) = L.length + 2 := by push_cast; ring
        have hL0 : (0 : ℝ) ≤ L.length := by positivity
        rw [hr] at hup hdr
        linarith
      have hge : c0 ≤ Nn - T := by
        have hsep' : c0 ≤ |Nn - T| := hsep
        rcases le_abs.1 hsep' with h1 | h1
        · exact h1
        · linarith
      have hDfin : (((ct.d - (L.length + 2 + j) : ℕ) : ℝ) + ((L.length + 2 : ℕ) : ℝ) * mu ct.d
          + ct.d * tt + c0) * ct.ν ≤ D := by
        have hs : ((ct.d - (L.length + 2 + j) : ℕ) : ℝ) = (ct.d : ℝ) - ((L.length + 2 : ℕ) : ℝ) - j := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hs]
        have h1 : (ct.ν : ℝ) * (T + c0) ≤ ct.ν * Nn := mul_le_mul_of_nonneg_left (by linarith) hν0.le
        have : ((ct.d : ℝ) - ((L.length + 2 : ℕ) : ℝ) - j + ((L.length + 2 : ℕ) : ℝ) * mu ct.d
            + ct.d * tt + c0) = T + c0 := by rw [hTdef]
        rw [this]; linarith
      have hMle : (M : ℝ) ≤ 2 * ct.Xr ^ mu ct.d := by
        unfold Ctx.Mset at hM
        rw [mem_Icc] at hM
        exact (Nat.cast_le.2 hM.2).trans (Nat.floor_le (by positivity))
      have hXr : ct.Xr = (ct.b : ℝ) ^ ct.ν := rfl
      have hasse' : |(((hasseDeriv (L.length + 2 + j) ct.P).eval x : ℤ) : ℝ)| ≤
          Kc * ((ct.b : ℝ) ^ ct.ν) ^ (((ct.d - (L.length + 2 + j) : ℕ) : ℝ) + ct.d * tt) := by
        rw [← hXr, Nat.cast_sub (by omega)]; exact hK _ (by omega)
      have hMle' : (M : ℝ) ≤ 2 * ((ct.b : ℝ) ^ ct.ν) ^ mu ct.d := by rw [← hXr]; exact hMle
      have hsm := claimP_eq6_small ct.b hb ct.ν (L.length + 2) (ct.d - (L.length + 2 + j))
        (mu ct.d) c0 (Kc) (ct.d * tt) hμ hKP (M : ℝ)
        (((hasseDeriv (L.length + 2 + j) ct.P).eval x : ℤ) : ℝ) (Nat.cast_nonneg _) hMle'
        hasse' D hDfin
      have hφ : ct.phi (L.length + 2, j, D) x M =
          (M : ℝ) ^ (L.length + 2) *
            (((hasseDeriv (L.length + 2 + j) ct.P).eval x : ℤ) : ℝ) / (ct.b : ℝ) ^ D := rfl
      have hUge : 1 ≤ ct.Xr ^ (ct.Δ / 10) := Real.one_le_rpow hX1 (by positivity)
      have hUN : (ct.Xr ^ (ct.Δ / 10)) ^ (L.length + j + 2) ≤ (ct.Xr ^ (ct.Δ / 10)) ^ ct.d :=
        pow_le_pow_right₀ hUge (by omega)
      have h2r : (2 : ℝ) ^ (L.length + 2) ≤ 2 ^ ct.d :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hXc : 0 ≤ ct.Xr ^ (-c0) := by positivity
      have hUd : (ct.Xr ^ (ct.Δ / 10)) ^ ct.d = ct.Xr ^ ((ct.d : ℝ) * ct.Δ / 10) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; congr 1; ring
      rw [← hφ, ← hXr] at hsm
      calc H4.dist1 ((cm : ℝ) * ct.phi (L.length + 2, j, D) x M)
          ≤ |(cm : ℝ) * ct.phi (L.length + 2, j, D) x M| := claim_eq6_dist1_le_abs' _
        _ = |(cm : ℝ)| * |ct.phi (L.length + 2, j, D) x M| := abs_mul _ _
        _ ≤ ((ct.d : ℝ) * (ct.Xr ^ (ct.Δ / 10)) ^ (L.length + j + 2)) *
              (2 ^ (L.length + 2) * Kc * ct.Xr ^ (-c0)) :=
            mul_le_mul hcm hsm (abs_nonneg _) (by positivity)
        _ ≤ ((ct.d : ℝ) * (ct.Xr ^ (ct.Δ / 10)) ^ ct.d) *
              (2 ^ ct.d * Kc * ct.Xr ^ (-c0)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hUN hd0.le)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2r hKP) hXc)
              (by positivity) (by positivity)
        _ = (ct.d : ℝ) * 2 ^ ct.d * Kc *
              (ct.Xr ^ ((ct.d : ℝ) * ct.Δ / 10) * ct.Xr ^ (-c0)) := by rw [hUd]; ring
        _ ≤ _ := le_add_of_nonneg_left hB1

structure claimP_eq6_Hyps (ct : Ctx) (tt c0 : ℝ) (l' : ℕ) where
  hd3 : 3 ≤ ct.d
  hb : 2 ≤ ct.b
  hν : 1 ≤ ct.ν
  hc0 : 0 < c0
  hSep : SepOKP ct.d ct.pr.m ct.pr.E ct.pr.a0 c0 l' tt
  hk : l' ≤ ct.pr.k
  ha1 : lam ct.d ≤ ct.pr.a0
  hνc : ((ct.d : ℝ) + 1) < c0 * ct.ν
  hΔ : 0 < ct.Δ
  hm : 1 ≤ ct.pr.m
  ll : Fin ct.H → ℤ
  ee : Fin ct.H → ℕ
  ee' : Fin ct.H → ℕ
  hll : ∀ i, 0 ≤ ll i ∧ ll i ≤ lmaxP ct.d
  hee : ∀ i, ee i ∈ digitSet ct.pr.m ct.pr.E ct.pr.k
  hee' : ∀ i, ee' i ∈ digitSet ct.pr.m ct.pr.E ct.pr.k
  hp : ∀ i : Fin ct.H, ct.bd.p i = ⌈2 * lam ct.d * ((ll i : ℝ) +
      ((ee i : ℝ) - ee' i) / (ct.pr.m : ℝ) ^ ct.pr.k) * ct.ν⌉₊
  ha : ∀ i : Fin ct.H, ct.bd.a i =
      ⌊(ct.pr.a0 + lam ct.d * ee i / (ct.pr.m : ℝ) ^ ct.pr.k) * ct.ν⌋₊
  hppos : ∀ i : Fin ct.H, 0 < ct.bd.p i

/-- the common bound of one term -/
noncomputable def claimP_eq6_B (ct : Ctx) (c0 Kc : ℝ) : ℝ :=
  (ct.d : ℝ) * ct.Xr ^ (-(19.8 * ct.Δ)) +
      (ct.d : ℝ) * 2 ^ ct.d * Kc *
        (ct.Xr ^ ((ct.d : ℝ) * ct.Δ / 10) * ct.Xr ^ (-c0))

set_option maxHeartbeats 4000000 in
lemma claimP_eq6_core (ct : Ctx) (act : Finset (ℕ × ℕ × ℤ)) (tt c0 : ℝ) (l' : ℕ)
    (hactI : ∀ τ, τ ∈ act ↔ τ ∈ ct.slots ∧ 0 < τ.2.2 ∧
      (τ.2.2 : ℝ) < ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d + ct.d * tt) * ct.ν)
    (hy : claimP_eq6_Hyps ct tt c0 l')
    (Hmax : ℕ) (hH : ct.H ≤ Hmax) (e : ℕ) (hde : ct.d = e + 2)
    (x : ℤ) (Kc : ℝ) (hKc : 0 ≤ Kc)
    (hK : ∀ n ≤ ct.d, |(((hasseDeriv n ct.P).eval x : ℤ) : ℝ)| ≤ Kc * ct.Xr ^ ((ct.d : ℝ) - n + ct.d * tt))
    (M : ℕ) (hM : M ∈ ct.Mset)
    (hW : ∀ τ ∈ act, H4.dist1 (ct.phi τ x M) < ct.sig τ)
    (h : Fin ct.H) (u : Fin ct.H → ℤ) (y : ℤ)
    (hu : ∀ i, |(u i : ℝ)| ≤ ct.Xr ^ (ct.Δ / 10)) (hy' : |(y : ℝ)| ≤ ct.Xr ^ (ct.Δ / 10))
    (S w : ℤ) (hSdef : S = (∑ i : Fin ct.H, (if i = h then 0 else ct.q i M * u i)) +
      (ct.Q : ℤ) * y) (hwdef : w = ct.q h M * u h) :
    H4.dist1 (((ct.P.eval (x + S + w) - ct.P.eval (x + S) -
        w * (derivative ct.P).eval (x + S) : ℤ) : ℝ) / (ct.b : ℝ) ^ (ct.bd.p h))
      ≤ (ct.d : ℝ) * ((ct.d : ℝ) * (((Hmax : ℝ) + 1) ^ ct.d * claimP_eq6_B ct c0 Kc)) := by
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by have := hy.hb; omega : 1 ≤ ct.b)
  have hX1 : 1 ≤ ct.Xr := one_le_pow₀ hb1
  have hUge : 1 ≤ ct.Xr ^ (ct.Δ / 10) := Real.one_le_rpow hX1 (by have := hy.hΔ; positivity)
  set U : ℝ := ct.Xr ^ (ct.Δ / 10) with hUdef
  set t := claim_eq6_t (ct.b : ℤ) ct.A (fun l : Fin ct.H => ct.bd.a l) M u y with htdef
  have hSf := claim_eq6_S h (fun i => ct.q i M * u i) ((ct.Q : ℤ) * y) t
    (by simp [htdef, claim_eq6_t, Ctx.Q]) (fun l => by simp [htdef, claim_eq6_t, Ctx.q])
  have hV : S + w = ∑ c, t c := by rw [hSdef, hwdef]; exact hSf.1
  have hS' : S = ∑ c ∈ univ.erase (some h), t c := by rw [hSdef]; exact hSf.2
  have hdec := claim_eq6_decomp ct.P e hde x S w
  have key : ∀ m k, (S + w) ^ (m - k) * S ^ k =
      ∑ g ∈ Fintype.piFinset (fun i : Fin (m - k + k) =>
        if i.val < m - k then (univ : Finset (Option (Fin ct.H))) else univ.erase (some h)),
        ∏ i, t (g i) := by
    intro m k
    rw [hV, hS']
    exact claim_eq6_expand univ (univ.erase (some h)) t (m - k) k
  have hRint : ct.P.eval (x + S + w) - ct.P.eval (x + S) - w * (derivative ct.P).eval (x + S) =
      ∑ m ∈ range (e + 1), ∑ k ∈ range (m + 1), ∑ g ∈ Fintype.piFinset (fun i : Fin (m - k + k) =>
        if i.val < m - k then (univ : Finset (Option (Fin ct.H))) else univ.erase (some h)),
        ((hasseDeriv (m + 2) ct.P).eval x * (w ^ 2 * (((k : ℤ) + 1) * ∏ i, t (g i)))) := by
    rw [hdec]
    refine sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [key m k, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have hBnn : 0 ≤ claimP_eq6_B ct c0 Kc := by
    unfold claimP_eq6_B
    have := hKc
    positivity
  have hterm : ∀ m ∈ range (e + 1), ∀ k ∈ range (m + 1), ∀ g ∈
      Fintype.piFinset (fun i : Fin (m - k + k) =>
        if i.val < m - k then (univ : Finset (Option (Fin ct.H))) else univ.erase (some h)),
      H4.dist1 ((((hasseDeriv (m + 2) ct.P).eval x * (w ^ 2 * (((k : ℤ) + 1) * ∏ i, t (g i))) : ℤ) : ℝ)
        / (ct.b : ℝ) ^ (ct.bd.p h)) ≤ claimP_eq6_B ct c0 Kc := by
    intro m hm k hk g _
    have hm' := mem_range.1 hm
    have hk' := mem_range.1 hk
    obtain ⟨L, j, c, hlen, hc, hp⟩ := claim_eq6_prod (ct.b : ℤ) ct.A
      (fun l : Fin ct.H => ct.bd.a l) M u y U hUge hu hy' (m - k + k) g
    have hmj : m + 2 = L.length + 2 + j := by omega
    have hn : L.length + 2 + j ≤ ct.d := by omega
    have hw : w = (ct.b : ℤ) ^ (ct.bd.a h) * (M : ℤ) * u h := by rw [hwdef]; rfl
    rw [hp, hw, hmj]
    have hval := claim_eq6_val ct.b (by have := hy.hb; omega) (ct.bd.p h) (ct.bd.a h) ct.A
      (L.map (fun l : Fin ct.H => ct.bd.a l)).sum j L.length M (u h) c ((k : ℤ) + 1)
      ((hasseDeriv (L.length + 2 + j) ct.P).eval x)
    rw [hval]
    have hcm : |((((k : ℤ) + 1) * (c * u h ^ 2) : ℤ) : ℝ)| ≤
        (ct.d : ℝ) * U ^ (L.length + j + 2) := by
      push_cast
      rw [abs_mul, abs_mul, abs_pow]
      have hk1 : |((k : ℝ) + 1)| ≤ ct.d := by
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast (by omega : k + 1 ≤ ct.d)
      have hcl : |(c : ℝ)| ≤ U ^ (L.length + j) := by rw [hlen]; exact hc
      calc |(k : ℝ) + 1| * (|(c : ℝ)| * |(u h : ℝ)| ^ 2)
          ≤ (ct.d : ℝ) * (U ^ (L.length + j) * U ^ 2) :=
            mul_le_mul hk1 (mul_le_mul hcl (pow_le_pow_left₀ (abs_nonneg _) (hu h) 2)
              (by positivity) (by positivity)) (by positivity) (by positivity)
        _ = (ct.d : ℝ) * U ^ (L.length + j + 2) := by ring
    exact claimP_eq6_term ct act tt hy.hd3 hy.hb hy.hν c0 hy.hc0 l' hactI hy.hSep hy.hk hy.ha1 hy.hνc hy.hΔ
      hy.hm hy.ll hy.ee hy.ee' hy.hll hy.hee hy.hee' hy.hp hy.ha hy.hppos x Kc hKc hK M hM hW h L j hn
      _ hcm
  rw [hRint]
  simp only [Int.cast_sum, Finset.sum_div]
  refine (claim_eq6_dist1_sum_le _ _).trans ?_
  have hX0 : 0 ≤ ((Hmax : ℝ) + 1) ^ ct.d * claimP_eq6_B ct c0 Kc := by positivity
  have hdR : (0 : ℝ) ≤ ct.d := by positivity
  have step : ∀ m ∈ range (e + 1), H4.dist1 (∑ k ∈ range (m + 1), ∑ g ∈
      Fintype.piFinset (fun i : Fin (m - k + k) =>
        if i.val < m - k then (univ : Finset (Option (Fin ct.H))) else univ.erase (some h)),
      (((hasseDeriv (m + 2) ct.P).eval x * (w ^ 2 * (((k : ℤ) + 1) * ∏ i, t (g i))) : ℤ) : ℝ)
        / (ct.b : ℝ) ^ (ct.bd.p h)) ≤ ct.d * (((Hmax : ℝ) + 1) ^ ct.d * claimP_eq6_B ct c0 Kc) := by
    intro m hm
    have hm' := mem_range.1 hm
    refine (claim_eq6_dist1_sum_le _ _).trans ?_
    calc ∑ k ∈ range (m + 1), H4.dist1 (∑ g ∈
          Fintype.piFinset (fun i : Fin (m - k + k) =>
            if i.val < m - k then (univ : Finset (Option (Fin ct.H))) else univ.erase (some h)),
          (((hasseDeriv (m + 2) ct.P).eval x * (w ^ 2 * (((k : ℤ) + 1) * ∏ i, t (g i))) : ℤ) : ℝ)
            / (ct.b : ℝ) ^ (ct.bd.p h))
        ≤ ∑ k ∈ range (m + 1), (((Hmax : ℝ) + 1) ^ ct.d * claimP_eq6_B ct c0 Kc) := by
          refine sum_le_sum fun k hk => ?_
          have hk' := mem_range.1 hk
          refine (claim_eq6_dist1_sum_le _ _).trans ?_
          calc _ ≤ ∑ g ∈ Fintype.piFinset (fun i : Fin (m - k + k) =>
                if i.val < m - k then (univ : Finset (Option (Fin ct.H))) else univ.erase (some h)),
                claimP_eq6_B ct c0 Kc := sum_le_sum fun g hg => hterm m hm k hk g hg
            _ = _ := by rw [sum_const, nsmul_eq_mul]
            _ ≤ ((Hmax : ℝ) + 1) ^ ct.d * claimP_eq6_B ct c0 Kc := by
                apply mul_le_mul_of_nonneg_right _ hBnn
                have := claim_eq6_card ct.H Hmax (m - k + k) ct.d hH (by omega) (m - k) (some h)
                exact_mod_cast this
      _ = ((m : ℝ) + 1) * (((Hmax : ℝ) + 1) ^ ct.d * claimP_eq6_B ct c0 Kc) := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ ct.d * (((Hmax : ℝ) + 1) ^ ct.d * claimP_eq6_B ct c0 Kc) := by
          apply mul_le_mul_of_nonneg_right _ hX0
          exact_mod_cast (by omega : m + 1 ≤ ct.d)
  calc _ ≤ ∑ m ∈ range (e + 1), (ct.d : ℝ) * (((Hmax : ℝ) + 1) ^ ct.d * claimP_eq6_B ct c0 Kc) :=
        sum_le_sum step
    _ = ((e : ℝ) + 1) * ((ct.d : ℝ) * (((Hmax : ℝ) + 1) ^ ct.d * claimP_eq6_B ct c0 Kc)) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (ct.d : ℝ) * ((ct.d : ℝ) * (((Hmax : ℝ) + 1) ^ ct.d * claimP_eq6_B ct c0 Kc)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (by omega : e + 1 ≤ ct.d)

/-! ## the claim -/

set_option maxHeartbeats 4000000 in
theorem claimP_eq6_holds : claimP_eq6 := by
  intro b hb P hd hlead γ hγ D u hu
  intro m E hE a0 c0 l' ha hc0 CP hCP
  have hm2 : 2 ≤ m := claim_eq6_m_ge _ m E hd hE
  have hd0 : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  have hlam : 0 < lam P.natDegree := by unfold lam; positivity
  set K : ℝ := 2 * lam P.natDegree * ((P.natDegree : ℝ) + 15) / c0 with hK
  refine ⟨⌈K⌉₊, fun k hk hl' => ⟨1, one_pos, fun η1 hη1 _ => ⟨1, one_pos, fun χ hχ _ => ?_⟩⟩⟩
  intro ν1 bands hbands
  set pp : PPrm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpp
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hmk : (0 : ℝ) < (m : ℝ) ^ k := by positivity
  set Δ : ℝ := 2 * lam P.natDegree / (m : ℝ) ^ k with hΔset
  have hΔ : 0 < Δ := by rw [hΔset]; positivity
  have hkK : K < (m : ℝ) ^ k := by
    have h1 : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ k ≤ (m : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hmR k
    have h3 : K ≤ (k : ℝ) := (Nat.le_ceil K).trans (by exact_mod_cast hk)
    linarith
  have hgap : (P.natDegree : ℝ) * Δ / 10 + 15 * Δ < c0 := by
    have h1 : 2 * lam P.natDegree * ((P.natDegree : ℝ) + 15) < (m : ℝ) ^ k * c0 :=
      (div_lt_iff₀ hc0).1 hkK
    have h2 : Δ * ((P.natDegree : ℝ) + 15) < c0 := by
      rw [hΔset, div_mul_eq_mul_div, div_lt_iff₀ hmk]
      linarith
    have h3 : (P.natDegree : ℝ) * Δ ≥ 0 := by positivity
    nlinarith
  set Hmax : ℕ := ⌊4 * (3 * (P.natDegree : ℝ) + 1 + CP) / Δ⌋₊ with hHmax
  set Kc : ℝ := claimP_eq6_Kl P (4 * b) with hKcdef
  have hKc0 : 0 ≤ Kc := claimP_eq6_Kl_nonneg P _ (by positivity)
  set K0 : ℝ := (P.natDegree : ℝ) * ((P.natDegree : ℝ) * (((Hmax : ℝ) + 1) ^ P.natDegree)) with hK0
  have hK00 : 0 ≤ K0 := by positivity
  set K1 : ℝ := K0 * P.natDegree with hK1
  set K2 : ℝ := K0 * P.natDegree * 2 ^ P.natDegree * Kc with hK2
  have hK1p : 0 ≤ K1 := by positivity
  have hK2p : 0 ≤ K2 := by positivity
  obtain ⟨νa, hνa⟩ := claim_eq6_tend b hb (4.8 * Δ) (by positivity) (2 * K1)
  obtain ⟨νb, hνb⟩ := claim_eq6_tend b hb (c0 - (P.natDegree : ℝ) * Δ / 10 - 15 * Δ)
    (by linarith) (2 * K2)
  obtain ⟨νc, hνc⟩ : ∃ νc : ℕ, ∀ ν : ℕ, νc ≤ ν → ((P.natDegree : ℝ) + 1) < c0 * ν := by
    refine ⟨⌈((P.natDegree : ℝ) + 1) / c0⌉₊ + 1, fun ν hν => ?_⟩
    have h1 : ((P.natDegree : ℝ) + 1) / c0 ≤ ⌈((P.natDegree : ℝ) + 1) / c0⌉₊ := Nat.le_ceil _
    have h2 : (⌈((P.natDegree : ℝ) + 1) / c0⌉₊ : ℝ) + 1 ≤ ν := by exact_mod_cast hν
    have := (div_le_iff₀ hc0).1 h1
    nlinarith
  refine ⟨max (max ν1 1) (max νa (max νb νc)),
    fun ν hν KK hKK x hx0 hx4 M hM k1 hk1 k2 hk2 hW ii h uu y hu' hy' => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνone : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hν
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνb' : νb ≤ ν :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hν
  have hνc' : νc ≤ ν :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hν
  set pc : PCtx := ⟨b, P, pp.at b ν KK, ν, KK, bands ν KK⟩ with hpc
  have hKK1 : 1 ≤ KK := Kok_one_le hb hu hKK
  obtain ⟨ht0, ht2⟩ := tv_bounds hb hνone hKK1 hKK.2
  have hB : BandsOKP P (pp.at b ν KK) ν (tv b ν KK) (bands ν KK) := hbands ν hν1 KK hKK
  obtain ⟨ha1, ha2, hS⟩ := ha (tv b ν KK) ht0 ht2
  set X : ℝ := (b : ℝ) ^ ν with hX
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hX1 : 1 ≤ X := one_le_pow₀ hb1.le
  have hX0 : 0 < X := by linarith
  have hXne : X ≠ 1 := by rw [hX]; exact ne_of_gt (one_lt_pow₀ hb1 (by omega))
  have hKX : (KK : ℝ) = X ^ (tv b ν KK) := by
    unfold tv; rw [Real.rpow_logb hX0 hXne (by exact_mod_cast hKK1)]
  have hkmem : ∀ kk ∈ pc.kbox, KK ≤ kk ∧ kk < 2 * KK := fun kk hk => by
    unfold PCtx.kbox at hk; exact Finset.mem_Ico.mp hk
  set kk := kOf k1 k2 ii with hkkdef
  have hkkb : KK ≤ kk ∧ kk < 2 * KK := by
    rw [hkkdef]; unfold kOf; split_ifs
    · exact hkmem k2 hk2
    · exact hkmem k1 hk1
  have hk0 : kk ≠ 0 := by omega
  obtain ⟨hld, hls, hlg, hlM, hlΔ⟩ := claimP_eq6_lab pc kk hk0
  set ct := pc.lab kk with hct
  have hΔct : ct.Δ = Δ := hlΔ
  have hdct : ct.d = P.natDegree := hld
  have hH : ct.H ≤ Hmax := by
    have h1 := claimP_eq6_H_bound P (pp.at b ν KK) ν (tv b ν KK) (bands ν KK) hB
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hνone
    change ((bands ν KK).H : ℝ) * (Δ * ν / 4) ≤ (topP P.natDegree ν (tv b ν KK) CP : ℝ) at h1
    have htop : (topP P.natDegree ν (tv b ν KK) CP : ℝ) ≤ (3 * (P.natDegree : ℝ) + 1 + CP) * ν := by
      unfold topP
      push_cast
      have hc := Nat.ceil_lt_add_one
        (show (0 : ℝ) ≤ (P.natDegree : ℝ) * (1 + tv b ν KK) * ν by positivity)
      have : (P.natDegree : ℝ) * (1 + tv b ν KK) * ν ≤ 3 * P.natDegree * ν := by
        have : (0 : ℝ) ≤ P.natDegree * ν := by positivity
        nlinarith
      have hCP0 : (0 : ℝ) ≤ CP := by positivity
      nlinarith
    apply Nat.le_floor
    rw [le_div_iff₀ hΔ]
    have : ((bands ν KK).H : ℝ) * Δ / 4 * ν ≤ (3 * (P.natDegree : ℝ) + 1 + CP) * ν := by nlinarith
    have := le_of_mul_le_mul_right this (by linarith)
    change ((bands ν KK).H : ℝ) * Δ ≤ 4 * (3 * (P.natDegree : ℝ) + 1 + CP)
    linarith
  have hex := fun i : Fin (bands ν KK).H => (hB.2.2.2.2 i i.2).2.2.2.2
  choose ll hll0 hll1 ee hee ee' hee' hpe hae using hex
  have hppos : ∀ i : Fin (bands ν KK).H, 0 < (bands ν KK).p i := by
    intro i
    obtain ⟨hl1, _, hl3, _⟩ := hB.2.2.2.2 i i.2
    have h1 : (0 : ℝ) < Dl P.natDegree (pp.at b ν KK) * ν / 4 := by
      have : (0 : ℝ) < ν := by exact_mod_cast hνone
      change (0 : ℝ) < Δ * ν / 4
      positivity
    have h2 : (bands ν KK).bot i < (bands ν KK).top i := by
      exact_mod_cast (by linarith : ((bands ν KK).bot i : ℝ) < (bands ν KK).top i)
    omega
  have hy : claimP_eq6_Hyps ct (tv b ν KK) c0 l' :=
    { hd3 := by rw [hdct]; exact hd, hb := hb, hν := hνone, hc0 := hc0,
      hSep := by rw [hdct]; exact hS, hk := hl', ha1 := by rw [hdct]; exact ha1,
      hνc := by rw [hdct]; exact hνc ν hνc', hΔ := by rw [hΔct]; exact hΔ, hm := hE.1,
      ll := ll, ee := ee, ee' := ee',
      hll := fun i => ⟨hll0 i, by rw [hdct]; exact hll1 i⟩, hee := hee, hee' := hee',
      hp := by rw [hdct]; exact hpe, ha := by rw [hdct]; exact hae,
      hppos := hppos }
  have hactI : ∀ τ, τ ∈ pc.activeP ↔ τ ∈ ct.slots ∧ 0 < τ.2.2 ∧
      (τ.2.2 : ℝ) < ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d + ct.d * (tv b ν KK)) * ct.ν := by
    intro τ; rw [hld, hls]; unfold PCtx.activeP; rw [Finset.mem_filter]; rfl
  have hKx : ∀ n ≤ ct.d, |(((hasseDeriv n ct.P).eval x : ℤ) : ℝ)|
      ≤ Kc * ct.Xr ^ ((ct.d : ℝ) - n + ct.d * (tv b ν KK)) := by
    rw [hdct]
    intro n hn
    have hkr : (kk : ℝ) ≤ 2 * X ^ (tv b ν KK) := by
      rw [← hKX]; exact_mod_cast (by omega : kk ≤ 2 * KK)
    have hxr : |(x : ℝ)| ≤ (4 * b) * X := by
      rw [abs_of_nonneg (by exact_mod_cast hx0)]
      have : (x : ℝ) < (pc.xN : ℝ) := by exact_mod_cast hx4
      have e : (pc.xN : ℝ) = 4 * b * X := by
        change ((4 * b * b ^ ν : ℕ) : ℝ) = _; push_cast; rfl
      linarith
    exact claimP_eq6_hK P kk hk0 X (4 * b) (tv b ν KK) hX1 (by linarith) ht0 hkr x hxr n hn
  have hM' : M ∈ ct.Mset := by rw [hlM]; exact hM
  have hW' : ∀ τ ∈ pc.activeP, H4.dist1 (ct.phi τ x M) < ct.sig τ := by
    intro τ hτ
    rw [claimP_eq6_W_prod] at hW
    have h1 := (Finset.prod_ne_zero_iff.mp hW) (τ, ii) (Finset.mem_product.mpr ⟨hτ, Finset.mem_univ _⟩)
    have hpos : 0 < pc.base.sig τ := claim_stability_sig_pos pc.base hb τ
    rw [one_mul] at h1
    rw [hlg]
    exact claim_eq6_ptent _ _ hpos h1
  have hde : ct.d = (P.natDegree - 2) + 2 := by rw [hdct]; omega
  have hu'' : ∀ i, |(uu i : ℝ)| ≤ ct.Xr ^ (ct.Δ / 10) := by rw [hlΔ]; exact hu'
  have hy'' : |(y : ℝ)| ≤ ct.Xr ^ (ct.Δ / 10) := by rw [hlΔ]; exact hy'
  have core := claimP_eq6_core ct pc.activeP (tv b ν KK) c0 l' hactI hy Hmax hH (P.natDegree - 2) hde
    x Kc hKc0 hKx M hM' hW' h uu y hu'' hy''
    ((∑ i : Fin ct.H, (if i = h then 0 else ct.q i M * uu i)) + (ct.Q : ℤ) * y)
    (ct.q h M * uu h) (by congr 1; exact Finset.sum_congr rfl fun i _ => by congr) (by rfl)
  intro z
  have hzS : z = x + ((∑ i : Fin ct.H, (if i = h then 0 else ct.q i M * uu i)) + (ct.Q : ℤ) * y) := by
    show (x + _) + _ = _
    rw [add_assoc]; congr 2; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> first | rfl | (exfalso; tauto)
  rw [hzS]
  refine core.trans ?_
  have hfin := claim_eq6_final ((b : ℝ) ^ ν) Δ c0 K1 K2 P.natDegree hX1 hΔ hK1p hK2p
    (hνa ν hνa') (hνb ν hνb')
  have heq : (ct.d : ℝ) * ((ct.d : ℝ) * (((Hmax : ℝ) + 1) ^ ct.d *
      claimP_eq6_B ct c0 Kc)) =
      K1 * ((b : ℝ) ^ ν) ^ (-(19.8 * Δ)) +
        K2 * (((b : ℝ) ^ ν) ^ ((P.natDegree : ℝ) * Δ / 10) * ((b : ℝ) ^ ν) ^ (-c0)) := by
    unfold claimP_eq6_B
    have e2 : ct.Xr = (b : ℝ) ^ ν := rfl
    rw [hdct, e2, hΔct, hK1, hK2, hK0]
    ring
  rw [heq]
  have e4 : pc.base.Δ = Δ := rfl
  rw [e4]
  exact hfin

end

end H4.IntP
