import DigitSums.H4P.SpecHL

/-!
# HL2b_SingularMoments — blueprint node T0c (moments of the singular series `𝔖_d`)

Paper: `notes/duet/inputs-h4-paper/H4-reframed-v3-r10362.tex` (v3), Section 3, line 263:
"standard divisor-expansion moments give `H^{-1} ∑_{2≤h≤H} 𝔖_d(h)^m ≪_{d,m} 1` for every fixed
`m ≥ 1`".

`𝔖_d` is `H4P.SpecHL.Sd` (Mathlib's unconditional `tprod` over the primes, with the reading R0
`shift h 0 = 0`, so `ν_p(h) = |{0, h, …, h^d} mod p|`).

PROVED (complete proofs, no axioms beyond the standard three):
* `Sd_nonneg` : `0 ≤ 𝔖_d(h)`.
* `Sd_le` : for `h ≥ 2`, `𝔖_d(h) ≤ ∏_{p ∣ D_d(h)} (1 - 1/p)^{-d}`, with
  `D_d(h) = h ∏_{k=1}^{d-1} (h^k - 1)` (a prime `p ∤ D_d(h)` has `ν_p(h) = d + 1`, and then its
  Euler factor is `≤ 1` by Bernoulli's inequality; every Euler factor is `≤ (1 - 1/p)^{-d}`).
* `Sd_moment_bound` : **the paper's claim**: for every `d` and every `m` there is `C = C(d,m)`
  with `H^{-1} ∑_{2≤h≤H} 𝔖_d(h)^m ≤ C` for all `H ≥ 1`. (The paper has `d ≥ 2`, `m ≥ 1`; the
  proof works for every `d, m ∈ ℕ`.) An explicit constant for `H ≥ 4^4` is
  `2 exp(2KE + 2K 2^K (d²+1))`, `K = dm`, `E = d² + 1` (`avg_le_of_large`).
* `Mprod_moment_bound` : the same for the majorant `M_K(h) = ∏_{p ∣ D_d(h)} (1-1/p)^{-K}`
  (every `K`); used by T2 (`HL2b_SingularTail.lean`).

Method (the paper's "divisor expansion", made explicit). Put `y = ⌊log_4 H⌋`, so
`primorial y ≤ 4^y ≤ H`. Primes `p > y` dividing `D_d(h) ≤ H^{d²+1}` number fewer than
`(d²+1)(y+1)`, so they contribute at most `(1+1/y)^{K(d²+1)(y+1)} ≤ e^{2K(d²+1)}`. The primes
`p ≤ y` are expanded as `∏_{p≤y}(1 + g_p 1_{p ∣ D_d(h)}) = ∑_{T ⊆ {p ≤ y}} g_T 1_{q_T ∣ D_d(h)}`
with `q_T = ∏_{p∈T} p ≤ primorial y ≤ H`; the number of `h ≤ H` with `q_T ∣ D_d(h)` is at most
`(d²+1)^{|T|} · 2H/q_T` (CRT, and `D_d` has at most `d² + 1` roots mod `p`), and
`∑_T g_T (d²+1)^{|T|}/q_T = ∏_{p≤y}(1 + g_p (d²+1)/p) ≤ exp(2K2^K(d²+1) ∑ p^{-2})`.
-/

open Finset Filter Real Polynomial

namespace H4P.HL2b

open H4P.SpecHL

/-! ### The polynomial `D_d(h)` and the bad primes -/

/-- `D_d(h) = h ∏_{k=1}^{d-1} (h^k - 1)` (in `ℤ`). -/
def Dpoly (d h : ℕ) : ℤ := (h : ℤ) * ∏ k ∈ Ico 1 d, ((h : ℤ) ^ k - 1)

/-- The Euler factor of `𝔖_d(h)` at `p`. -/
noncomputable def fac (d h p : ℕ) : ℝ := (1 - (nu d h p : ℝ) / p) / (1 - 1 / (p : ℝ)) ^ (d + 1)

/-- `(1 - 1/p)^{-1}`. -/
noncomputable def cfac (p : ℕ) : ℝ := (1 - 1 / (p : ℝ))⁻¹

theorem Sd_eq (d h : ℕ) : Sd d h = ∏' p : Nat.Primes, fac d h p := rfl

theorem nu_le_succ (d h p : ℕ) : nu d h p ≤ d + 1 := by
  unfold nu
  exact card_image_le.trans (card_range _).le

theorem one_le_nu (d h p : ℕ) : 1 ≤ nu d h p := by
  unfold nu
  exact Finset.card_pos.mpr (Finset.Nonempty.image ⟨0, mem_range.mpr (Nat.succ_pos _)⟩ _)

theorem nu_le_p (d h p : ℕ) (hp : p.Prime) : nu d h p ≤ p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  unfold nu
  calc _ ≤ (Finset.univ : Finset (ZMod p)).card := card_le_univ _
    _ = p := by rw [card_univ, ZMod.card]

/-- `D_d(h) mod p` in `ZMod p`. -/
theorem Dpoly_cast (d h p : ℕ) :
    ((Dpoly d h : ℤ) : ZMod p) = (h : ZMod p) * ∏ k ∈ Ico 1 d, ((h : ZMod p) ^ k - 1) := by
  unfold Dpoly; push_cast; rfl

theorem dvd_Dpoly_iff (d h p : ℕ) :
    (p : ℤ) ∣ Dpoly d h ↔ (h : ZMod p) * ∏ k ∈ Ico 1 d, ((h : ZMod p) ^ k - 1) = 0 := by
  rw [← Dpoly_cast, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- A prime with `ν_p(h) < d + 1` divides `D_d(h)`. -/
theorem dvd_of_nu_lt (d h p : ℕ) (hp : p.Prime) (hnu : nu d h p < d + 1) :
    (p : ℤ) ∣ Dpoly d h := by
  have : Fact p.Prime := ⟨hp⟩
  rw [dvd_Dpoly_iff]
  unfold nu at hnu
  have hninj : ¬ Set.InjOn (fun j => ((shift h j : ℕ) : ZMod p)) (range (d + 1)) := by
    intro hinj
    rw [card_image_of_injOn hinj, card_range] at hnu
    exact lt_irrefl _ hnu
  simp only [Set.InjOn, not_forall] at hninj
  obtain ⟨i, hi, j, hj, heq, hne⟩ := hninj
  simp only [coe_range, Set.mem_Iio] at hi hj
  -- wlog i < j
  have key : ∀ a b : ℕ, a < b → b < d + 1 →
      ((shift h a : ℕ) : ZMod p) = ((shift h b : ℕ) : ZMod p) →
      (h : ZMod p) * ∏ k ∈ Ico 1 d, ((h : ZMod p) ^ k - 1) = 0 := by
    intro a b hab hb he
    have hb0 : b ≠ 0 := by omega
    have hsb : shift h b = h ^ b := by simp [shift, hb0]
    rw [hsb] at he
    by_cases ha0 : a = 0
    · subst ha0
      have hs0 : shift h 0 = 0 := by simp [shift]
      rw [hs0] at he
      push_cast at he
      have : (h : ZMod p) = 0 := pow_eq_zero_iff hb0 |>.mp he.symm
      rw [this, zero_mul]
    · have hsa : shift h a = h ^ a := by simp [shift, ha0]
      rw [hsa] at he
      push_cast at he
      by_cases hh : (h : ZMod p) = 0
      · rw [hh, zero_mul]
      · apply mul_eq_zero_of_right
        apply prod_eq_zero (i := b - a)
        · simp only [mem_Ico]; omega
        · have hb' : b = a + (b - a) := by omega
          rw [hb', pow_add] at he
          have : (h : ZMod p) ^ (b - a) = 1 := by
            have hpa : (h : ZMod p) ^ a ≠ 0 := pow_ne_zero _ hh
            exact (mul_eq_left₀ hpa).mp he.symm
          rw [this, sub_self]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key i j hlt hj heq
  · exact key j i hlt hi heq.symm

theorem nu_eq_of_not_dvd (d h p : ℕ) (hp : p.Prime) (hnd : ¬ (p : ℤ) ∣ Dpoly d h) :
    nu d h p = d + 1 := by
  rcases (nu_le_succ d h p).lt_or_eq with hlt | heq
  · exact absurd (dvd_of_nu_lt d h p hp hlt) hnd
  · exact heq

/-! ### Bounds on the Euler factors -/

theorem one_sub_inv_pos {p : ℕ} (hp : 2 ≤ p) : 0 < 1 - 1 / (p : ℝ) := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  rw [sub_pos, div_lt_one (by linarith)]; linarith

theorem fac_nonneg (d h p : ℕ) (hp : p.Prime) : 0 ≤ fac d h p := by
  unfold fac
  have hp2 := hp.two_le
  have hpos := one_sub_inv_pos hp2
  apply div_nonneg _ (pow_nonneg hpos.le _)
  have hle : (nu d h p : ℝ) ≤ p := by exact_mod_cast nu_le_p d h p hp
  have : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [sub_nonneg, div_le_one this]; exact hle

theorem fac_le_cfac (d h p : ℕ) (hp : p.Prime) : fac d h p ≤ cfac p ^ d := by
  unfold fac cfac
  have hpos := one_sub_inv_pos hp.two_le
  have h1 : (1 : ℝ) ≤ nu d h p := by exact_mod_cast one_le_nu d h p
  have : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hnum : 1 - (nu d h p : ℝ) / p ≤ 1 - 1 / (p : ℝ) := by
    have := div_le_div_of_nonneg_right h1 this.le
    linarith
  rw [div_le_iff₀ (pow_pos hpos _), inv_pow, pow_succ, ← mul_assoc,
    inv_mul_cancel₀ (pow_pos hpos _).ne', one_mul]
  exact hnum

theorem fac_le_one (d h p : ℕ) (hp : p.Prime) (hnu : nu d h p = d + 1) : fac d h p ≤ 1 := by
  unfold fac
  have hpos := one_sub_inv_pos hp.two_le
  rw [div_le_one (pow_pos hpos _), hnu]
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hb := one_add_mul_le_pow (a := -(1 / (p : ℝ))) (by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith) (d + 1)
  have e1 : (1 : ℝ) + (d + 1 : ℕ) * -(1 / (p : ℝ)) = 1 - ((d + 1 : ℕ) : ℝ) / p := by ring
  have e2 : (1 : ℝ) + -(1 / (p : ℝ)) = 1 - 1 / p := by ring
  rw [e1, e2] at hb
  exact hb

theorem one_le_cfac {p : ℕ} (hp : 2 ≤ p) : 1 ≤ cfac p := by
  unfold cfac
  have hpos := one_sub_inv_pos hp
  rw [one_le_inv₀ hpos]
  have : (0 : ℝ) ≤ 1 / p := by positivity
  linarith

theorem cfac_eq {p : ℕ} (hp : 2 ≤ p) : cfac p = 1 + 1 / ((p : ℝ) - 1) := by
  unfold cfac
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-! ### The pointwise bound -/

theorem Sd_nonneg (d h : ℕ) : 0 ≤ Sd d h :=
  tprod_nonneg fun p => fac_nonneg d h p p.2

theorem Dpoly_ne_zero (d h : ℕ) (hh : 2 ≤ h) : Dpoly d h ≠ 0 := by
  unfold Dpoly
  apply mul_ne_zero (by exact_mod_cast (show h ≠ 0 by omega))
  rw [prod_ne_zero_iff]
  intro k hk
  simp only [mem_Ico] at hk
  have : (2 : ℤ) ≤ h := by exact_mod_cast hh
  have : (2 : ℤ) ≤ (h : ℤ) ^ k := by
    calc (2 : ℤ) ≤ h := this
      _ = (h : ℤ) ^ 1 := (pow_one _).symm
      _ ≤ (h : ℤ) ^ k := pow_le_pow_right₀ (by linarith) hk.1
  linarith

/-- **Pointwise bound.** For `h ≥ 2`, `𝔖_d(h) ≤ ∏_{p ∣ D_d(h)} (1 - 1/p)^{-d}`. -/
theorem Sd_le (d h : ℕ) (hh : 2 ≤ h) :
    Sd d h ≤ ∏ p ∈ (Dpoly d h).natAbs.primeFactors, cfac p ^ d := by
  set n := (Dpoly d h).natAbs with hn
  have hn0 : n ≠ 0 := by rw [hn]; exact Int.natAbs_ne_zero.mpr (Dpoly_ne_zero d h hh)
  have hB1 : 1 ≤ ∏ p ∈ n.primeFactors, cfac p ^ d :=
    one_le_prod₀ fun p hp => one_le_pow₀ (one_le_cfac (Nat.prime_of_mem_primeFactors hp).two_le)
  rw [Sd_eq]
  refine tprod_le_of_prod_le' hB1 fun S => ?_
  classical
  let Q : Nat.Primes → Prop := fun p => (p : ℕ) ∈ n.primeFactors
  calc ∏ p ∈ S, fac d h p
      ≤ ∏ p ∈ S, (if Q p then cfac p ^ d else 1) := by
        apply Finset.prod_le_prod₀ (fun (p : Nat.Primes) _ => fac_nonneg d h (p : ℕ) p.2)
        intro p _
        split_ifs with hQ
        · exact fac_le_cfac d h p p.2
        · apply fac_le_one d h p p.2
          apply nu_eq_of_not_dvd d h p p.2
          intro hdvd
          apply hQ
          show (p : ℕ) ∈ n.primeFactors
          rw [Nat.mem_primeFactors]
          exact ⟨p.2, Int.natCast_dvd.mp hdvd, hn0⟩
    _ = ∏ p ∈ S.filter Q, cfac p ^ d := by rw [prod_filter]
    _ = ∏ q ∈ (S.filter Q).image ((↑) : Nat.Primes → ℕ), cfac q ^ d := by
        exact (Finset.prod_image (f := fun q : ℕ => cfac q ^ d) (s := S.filter Q)
          (g := ((↑) : Nat.Primes → ℕ))
          (fun x _ y _ hxy => Nat.Primes.coe_nat_injective hxy)).symm
    _ ≤ ∏ p ∈ n.primeFactors, cfac p ^ d := by
        apply prod_le_prod_of_subset_of_one_le₀
        · intro q hq
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
          exact (mem_filter.mp hp).2
        · intro q _
          exact pow_nonneg (le_trans zero_le_one (one_le_cfac (by
            rename_i hq
            obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
            exact p.2.two_le))) _
        · intro p hp _
          exact one_le_pow₀ (one_le_cfac (Nat.prime_of_mem_primeFactors hp).two_le)

/-! ### Counting the `h` with `q ∣ D_d(h)` -/

/-- Divisibility of `D_d(h)` by `p` depends only on `h mod p`. -/
theorem dvd_Dpoly_mod (d h p q : ℕ) (hpq : p ∣ q) :
    (p : ℤ) ∣ Dpoly d (h % q) ↔ (p : ℤ) ∣ Dpoly d h := by
  rw [dvd_Dpoly_iff, dvd_Dpoly_iff]
  have : ((h % q : ℕ) : ZMod p) = (h : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod_of_dvd h hpq)
  rw [this]

/-- `D_d` has at most `d² + 1` roots modulo a prime `p`. -/
theorem card_roots_Dpoly_le (d p : ℕ) (hp : p.Prime) :
    ((range p).filter (fun x => (p : ℤ) ∣ Dpoly d x)).card ≤ d * d + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  classical
  set Qp : (ZMod p)[X] := X * ∏ k ∈ Ico 1 d, (X ^ k - C 1) with hQp
  have hQ0 : Qp ≠ 0 := by
    rw [hQp]
    apply mul_ne_zero X_ne_zero
    rw [prod_ne_zero_iff]
    intro k hk
    simp only [mem_Ico] at hk
    exact X_pow_sub_C_ne_zero (by omega) _
  have hdeg : Qp.natDegree ≤ d * d + 1 := by
    rw [hQp]
    calc (X * ∏ k ∈ Ico 1 d, (X ^ k - C (1 : ZMod p))).natDegree
        ≤ (X : (ZMod p)[X]).natDegree + (∏ k ∈ Ico 1 d, (X ^ k - C (1 : ZMod p))).natDegree :=
          natDegree_mul_le
      _ ≤ 1 + ∑ k ∈ Ico 1 d, (X ^ k - C (1 : ZMod p)).natDegree := by
          gcongr
          · exact natDegree_X_le
          · exact natDegree_prod_le _ _
      _ ≤ 1 + ∑ k ∈ Ico 1 d, d := by
          gcongr with k hk
          simp only [mem_Ico] at hk
          rw [natDegree_X_pow_sub_C]; omega
      _ ≤ d * d + 1 := by
          rw [sum_const, Nat.card_Ico, smul_eq_mul]
          have : (d - 1) * d ≤ d * d := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          omega
  calc ((range p).filter (fun x => (p : ℤ) ∣ Dpoly d x)).card
      = (((range p).filter (fun x => (p : ℤ) ∣ Dpoly d x)).image (fun x : ℕ => (x : ZMod p))).card := by
        rw [card_image_of_injOn]
        intro a ha b hb hab
        simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at ha hb
        have := congrArg ZMod.val hab
        simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at this
        exact this
    _ ≤ Qp.roots.toFinset.card := by
        apply card_le_card
        intro z hz
        simp only [Finset.mem_image, mem_filter, mem_range] at hz
        obtain ⟨x, ⟨_, hx⟩, rfl⟩ := hz
        rw [Multiset.mem_toFinset, mem_roots hQ0, IsRoot.def, hQp]
        rw [dvd_Dpoly_iff] at hx
        simp only [eval_mul, eval_X, eval_prod, eval_sub, eval_pow, eval_C]
        exact hx
    _ ≤ Multiset.card Qp.roots := Multiset.toFinset_card_le _
    _ ≤ Qp.natDegree := card_roots' _
    _ ≤ d * d + 1 := hdeg

/-- CRT count: for a finite set `T` of primes with product `q`, the number of residues `r < q`
with `p ∣ D_d(r)` for all `p ∈ T` is at most `(d² + 1)^{|T|}`. -/
theorem card_residues_le (d : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ((range (∏ p ∈ T, p)).filter (fun r => ∀ p ∈ T, (p : ℤ) ∣ Dpoly d r)).card
      ≤ (d * d + 1) ^ T.card := by
  classical
  set q := ∏ p ∈ T, p
  let tgt := T.pi (fun p => (range p).filter (fun x => (p : ℤ) ∣ Dpoly d x))
  let φ : ℕ → (∀ p ∈ T, ℕ) := fun r p _ => r % p
  calc _ ≤ tgt.card := by
        apply card_le_card_of_injOn φ
        · intro r hr
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hr
          rw [mem_coe, Finset.mem_pi]
          intro p hp
          simp only [φ, mem_filter, mem_range]
          refine ⟨Nat.mod_lt _ (hT p hp).pos, ?_⟩
          exact (dvd_Dpoly_mod d r p p dvd_rfl).mpr (hr.2 p hp)
        · intro r hr r' hr' hrr
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hr hr'
          have hmod : ∀ p ∈ T, r % p = r' % p := fun p hp => congrFun (congrFun hrr p) hp
          have key : ∀ a b : ℕ, a ≤ b → b < q → (∀ p ∈ T, a % p = b % p) → a = b := by
            intro a b hab hb hm
            have hdvd : q ∣ b - a := Finset.prod_primes_dvd (b - a) (fun p hp => (hT p hp).prime)
              (fun p hp => (Nat.modEq_iff_dvd' hab).mp (hm p hp))
            have : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
            omega
          rcases le_total r r' with h | h
          · exact key r r' h hr'.1 hmod
          · exact (key r' r h hr.1 fun p hp => (hmod p hp).symm).symm
    _ = ∏ p ∈ T, ((range p).filter (fun x => (p : ℤ) ∣ Dpoly d x)).card := Finset.card_pi _ _
    _ ≤ (d * d + 1) ^ T.card :=
        Finset.prod_le_pow_card _ _ _ fun p hp => card_roots_Dpoly_le d p (hT p hp)

/-- The number of `1 ≤ h ≤ H` with `q_T ∣ D_d(h)` is at most `(d²+1)^{|T|} (⌊H/q_T⌋ + 1)`. -/
theorem card_h_le (d H : ℕ) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ((Icc 1 H).filter (fun h => ∀ p ∈ T, (p : ℤ) ∣ Dpoly d h)).card
      ≤ (d * d + 1) ^ T.card * (H / ∏ p ∈ T, p + 1) := by
  classical
  set q := ∏ p ∈ T, p
  have hq : 0 < q := Finset.prod_pos fun p hp => (hT p hp).pos
  let G := (range q).filter (fun r => ∀ p ∈ T, (p : ℤ) ∣ Dpoly d r)
  calc _ ≤ (G ×ˢ range (H / q + 1)).card := by
        apply card_le_card_of_injOn (fun h => (h % q, h / q))
        · intro h hh
          simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hh
          simp only [coe_product, Set.mem_prod, mem_coe, G, mem_filter, mem_range]
          refine ⟨⟨Nat.mod_lt _ hq, fun p hp => ?_⟩, ?_⟩
          · exact (dvd_Dpoly_mod d h p q (Finset.dvd_prod_of_mem _ hp)).mpr (hh.2 p hp)
          · exact Nat.lt_succ_of_le (Nat.div_le_div_right hh.1.2)
        · intro a _ b _ hab
          simp only [Prod.mk.injEq] at hab
          rw [← Nat.div_add_mod a q, ← Nat.div_add_mod b q, hab.1, hab.2]
    _ = G.card * (H / q + 1) := by rw [card_product, card_range]
    _ ≤ (d * d + 1) ^ T.card * (H / q + 1) :=
        Nat.mul_le_mul_right _ (card_residues_le d T hT)

/-! ### Size of `D_d(h)` and the local weights -/

theorem Dpoly_natAbs_le (d h : ℕ) (hh : 1 ≤ h) : (Dpoly d h).natAbs ≤ h ^ (d * d + 1) := by
  unfold Dpoly
  rw [Int.natAbs_mul, Int.natAbs_prod, Int.natAbs_natCast]
  have hk : ∀ k ∈ Ico 1 d, ((h : ℤ) ^ k - 1).natAbs ≤ h ^ d := by
    intro k hk
    simp only [mem_Ico] at hk
    have h1 : 1 ≤ h ^ k := Nat.one_le_pow _ _ hh
    have : ((h : ℤ) ^ k - 1) = ((h ^ k - 1 : ℕ) : ℤ) := by push_cast [h1]; ring
    rw [this, Int.natAbs_natCast]
    calc h ^ k - 1 ≤ h ^ k := Nat.sub_le _ _
      _ ≤ h ^ d := Nat.pow_le_pow_right hh hk.2.le
  calc h * ∏ k ∈ Ico 1 d, ((h : ℤ) ^ k - 1).natAbs ≤ h * (h ^ d) ^ (Ico 1 d).card :=
        Nat.mul_le_mul_left _ (Finset.prod_le_pow_card _ _ _ hk)
    _ ≤ h * (h ^ d) ^ d := by
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_right (Nat.one_le_pow _ _ hh)
        simp
    _ = h ^ (d * d + 1) := by rw [← pow_mul]; ring

/-- `0 ≤ (1-1/p)^{-K} - 1 ≤ 2K 2^K / p` for `p ≥ 2`. -/
theorem g_bound (K p : ℕ) (hp : 2 ≤ p) :
    0 ≤ cfac p ^ K - 1 ∧ cfac p ^ K - 1 ≤ 2 * K * 2 ^ K / p := by
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
  constructor
  · have := one_le_pow₀ (n := K) (one_le_cfac hp); linarith
  set x : ℝ := 1 / ((p : ℝ) - 1) with hx
  have hx0 : 0 ≤ x := by rw [hx]; apply div_nonneg zero_le_one; linarith
  have hx1 : x ≤ 1 := by rw [hx, div_le_one (by linarith)]; linarith
  have hx2 : x ≤ 2 / p := by
    rw [hx, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have hc : cfac p = x + 1 := by rw [cfac_eq hp, hx]; ring
  have hgeom := geom_sum_mul_add x K
  rw [hc, ← hgeom]
  have hsum : ∑ i ∈ range K, (x + 1) ^ i ≤ K * 2 ^ K := by
    calc ∑ i ∈ range K, (x + 1) ^ i ≤ ∑ _i ∈ range K, (2 : ℝ) ^ K := by
          apply sum_le_sum
          intro i hi
          calc (x + 1) ^ i ≤ 2 ^ i := pow_le_pow_left₀ (by linarith) (by linarith) _
            _ ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) (mem_range.mp hi).le
      _ = K * 2 ^ K := by rw [sum_const, card_range, nsmul_eq_mul]
  have hs0 : 0 ≤ ∑ i ∈ range K, (x + 1) ^ i := sum_nonneg fun i _ => by positivity
  calc (∑ i ∈ range K, (x + 1) ^ i) * x + 1 - 1 = (∑ i ∈ range K, (x + 1) ^ i) * x := by ring
    _ ≤ (K * 2 ^ K) * (2 / p) := mul_le_mul hsum hx2 hx0 (by positivity)
    _ = 2 * K * 2 ^ K / p := by ring

/-! ### Primes above `y` and primes up to `y` -/

/-- Primes `p > y ≥ 4` dividing `n < 4^{E(y+1)}` contribute at most `e^{2KE}`. -/
theorem large_part_le (y E K n : ℕ) (hy : 4 ≤ y) (hn : n ≠ 0) (hnE : n < 4 ^ (E * (y + 1))) :
    ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ y), cfac p ^ K ≤ Real.exp (2 * K * E) := by
  set L := n.primeFactors.filter (fun p => ¬ p ≤ y)
  have hcard : L.card < E * (y + 1) := by
    have h1 : 4 ^ L.card ≤ y ^ L.card := Nat.pow_le_pow_left hy _
    have h2 : y ^ L.card ≤ ∏ p ∈ L, p :=
      Finset.pow_card_le_prod _ _ _ fun p hp => by
        simp only [L, mem_filter] at hp; omega
    have h3 : ∏ p ∈ L, p ≤ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_le_prod_of_subset_of_one_le (filter_subset _ _)
        fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le
    have h4 : ∏ p ∈ n.primeFactors, p ≤ n :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
    have h5 : 4 ^ L.card < 4 ^ (E * (y + 1)) := by omega
    exact (Nat.pow_lt_pow_iff_right (a := 4) (by norm_num)).mp h5
  have hyr : (4 : ℝ) ≤ y := by exact_mod_cast hy
  have hy0 : (0 : ℝ) < y := by linarith
  have hc : ∀ p ∈ L, cfac p ≤ 1 + 1 / (y : ℝ) := by
    intro p hp
    simp only [L, mem_filter] at hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp.1).two_le
    rw [cfac_eq hp2]
    have : (y : ℝ) + 1 ≤ p := by exact_mod_cast (show y + 1 ≤ p by omega)
    have : 1 / ((p : ℝ) - 1) ≤ 1 / (y : ℝ) := one_div_le_one_div_of_le hy0 (by linarith)
    linarith
  have hb1 : (1 : ℝ) ≤ 1 + 1 / (y : ℝ) := by
    have : (0 : ℝ) ≤ 1 / (y : ℝ) := by positivity
    linarith
  calc ∏ p ∈ L, cfac p ^ K ≤ ∏ _p ∈ L, (1 + 1 / (y : ℝ)) ^ K := by
        apply Finset.prod_le_prod₀
        · intro p hp
          simp only [L, mem_filter] at hp
          exact pow_nonneg (le_trans zero_le_one
            (one_le_cfac (Nat.prime_of_mem_primeFactors hp.1).two_le)) _
        · intro p hp
          exact pow_le_pow_left₀ (le_trans zero_le_one
            (one_le_cfac (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le)) (hc p hp) _
    _ = (1 + 1 / (y : ℝ)) ^ (K * L.card) := by rw [prod_const, ← pow_mul]
    _ ≤ (1 + 1 / (y : ℝ)) ^ (K * (E * (y + 1))) :=
        pow_le_pow_right₀ hb1 (Nat.mul_le_mul_left _ hcard.le)
    _ ≤ (Real.exp (1 / (y : ℝ))) ^ (K * (E * (y + 1))) := by
        apply pow_le_pow_left₀ (by linarith)
        have := Real.add_one_le_exp (1 / (y : ℝ)); linarith
    _ = Real.exp (1 / (y : ℝ) * ((K * (E * (y + 1)) : ℕ) : ℝ)) := (Real.exp_mul_natCast _ _).symm
    _ ≤ Real.exp (2 * K * E) := by
        apply Real.exp_le_exp.mpr
        push_cast
        have hKE : (0 : ℝ) ≤ K * E := by positivity
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hy0]
        nlinarith

/-- The primes `p ≤ y` dividing `D_d(h)`, expanded over subsets of the primes `≤ y`. -/
theorem small_part_eq (d h y K : ℕ) (hn0 : (Dpoly d h).natAbs ≠ 0) :
    ∏ p ∈ (Dpoly d h).natAbs.primeFactors.filter (fun p => p ≤ y), cfac p ^ K
      = ∑ T ∈ ((range (y + 1)).filter Nat.Prime).powerset,
          (if ∀ p ∈ T, (p : ℤ) ∣ Dpoly d h then ∏ p ∈ T, (cfac p ^ K - 1) else 0) := by
  classical
  have hset : (Dpoly d h).natAbs.primeFactors.filter (fun p => p ≤ y)
      = ((range (y + 1)).filter Nat.Prime).filter (fun p : ℕ => (p : ℤ) ∣ Dpoly d h) := by
    ext p
    simp only [mem_filter, Nat.mem_primeFactors, mem_range, Int.natCast_dvd]
    constructor
    · rintro ⟨⟨hp, hd, _⟩, hy⟩; exact ⟨⟨by omega, hp⟩, hd⟩
    · rintro ⟨⟨hy, hp⟩, hd⟩; exact ⟨⟨hp, hd, hn0⟩, by omega⟩
  rw [hset, prod_filter]
  rw [show ∏ p ∈ (range (y + 1)).filter Nat.Prime,
        (if (p : ℤ) ∣ Dpoly d h then cfac p ^ K else 1)
      = ∏ p ∈ (range (y + 1)).filter Nat.Prime,
        (1 + if (p : ℤ) ∣ Dpoly d h then cfac p ^ K - 1 else 0) from
      prod_congr rfl fun p _ => by split_ifs <;> ring]
  rw [prod_one_add]
  exact sum_congr rfl fun T _ => prod_ite_zero

/-! ### The moment bound -/

/-- The majorant `M_K(h) = ∏_{p ∣ D_d(h)} (1-1/p)^{-K}`. -/
noncomputable def Mprod (d K h : ℕ) : ℝ := ∏ p ∈ (Dpoly d h).natAbs.primeFactors, cfac p ^ K

theorem one_le_Mprod (d K h : ℕ) : 1 ≤ Mprod d K h :=
  one_le_prod₀ fun _p hp => one_le_pow₀ (one_le_cfac (Nat.prime_of_mem_primeFactors hp).two_le)

/-- Average of the majorant `M_K`, for `H ≥ 4^4`, with `E = d² + 1`:
`H^{-1} ∑_{2≤h≤H} M_K(h) ≤ 2 exp(2KE + 2K 2^K E)`. -/
theorem avg_Mprod_le_of_large (d K H : ℕ) (hH : 4 ^ 4 ≤ H) :
    (1 / (H : ℝ)) * ∑ h ∈ Icc 2 H, Mprod d K h
      ≤ 2 * Real.exp (2 * (K : ℕ) * (d * d + 1 : ℕ)
          + 2 * (K : ℕ) * 2 ^ K * (d * d + 1 : ℕ)) := by
  classical
  set E := d * d + 1 with hE
  set y := Nat.log 4 H with hy
  have hH0 : H ≠ 0 := by omega
  have hy4 : 4 ≤ y := Nat.le_log_of_pow_le (by norm_num) hH
  have h4y : 4 ^ y ≤ H := Nat.pow_log_le_self 4 hH0
  have hHy : H < 4 ^ (y + 1) := Nat.lt_pow_succ_log_self (by norm_num) H
  set Py := (range (y + 1)).filter Nat.Prime with hPy
  have hprim : ∏ p ∈ Py, p ≤ H := by
    have h1 : primorial y < 4 ^ y := primorial_lt_four_pow y (by omega)
    have h2 : primorial y = ∏ p ∈ Py, p := rfl
    omega
  have hHr : (0 : ℝ) < H := by exact_mod_cast Nat.pos_of_ne_zero hH0
  -- the local weight
  set g : ℕ → ℝ := fun p => cfac p ^ K - 1 with hg
  have hgP : ∀ p ∈ Py, 0 ≤ g p ∧ g p ≤ 2 * K * 2 ^ K / p := fun p hp =>
    g_bound K p (mem_filter.mp hp).2.two_le
  set A : ℝ := 2 * K * 2 ^ K * E with hA
  -- Step 1: pointwise
  have hpt : ∀ h ∈ Icc 2 H, Mprod d K h ≤ Real.exp (2 * K * E) *
      ∑ T ∈ Py.powerset, (if ∀ p ∈ T, (p : ℤ) ∣ Dpoly d h then ∏ p ∈ T, g p else 0) := by
    intro h hh
    rw [mem_Icc] at hh
    set n := (Dpoly d h).natAbs with hn
    have hn0 : n ≠ 0 := Int.natAbs_ne_zero.mpr (Dpoly_ne_zero d h hh.1)
    have hnE : n < 4 ^ (E * (y + 1)) := by
      calc n ≤ h ^ E := Dpoly_natAbs_le d h (by omega)
        _ ≤ H ^ E := Nat.pow_le_pow_left hh.2 _
        _ < (4 ^ (y + 1)) ^ E := Nat.pow_lt_pow_left hHy (by omega)
        _ = 4 ^ (E * (y + 1)) := by rw [← pow_mul, mul_comm]
    calc Mprod d K h = ∏ p ∈ n.primeFactors, cfac p ^ K := rfl
      _ = (∏ p ∈ n.primeFactors.filter (fun p => p ≤ y), cfac p ^ K) *
            ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ y), cfac p ^ K :=
          (prod_filter_mul_prod_filter_not _ _ _).symm
      _ ≤ (∏ p ∈ n.primeFactors.filter (fun p => p ≤ y), cfac p ^ K) * Real.exp (2 * K * E) := by
          apply mul_le_mul_of_nonneg_left (large_part_le y E K n hy4 hn0 hnE)
          exact prod_nonneg fun p hp => pow_nonneg (le_trans zero_le_one
            (one_le_cfac (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le)) _
      _ = Real.exp (2 * K * E) *
            ∑ T ∈ Py.powerset, (if ∀ p ∈ T, (p : ℤ) ∣ Dpoly d h then ∏ p ∈ T, g p else 0) := by
          rw [mul_comm, small_part_eq d h y K hn0]
  -- Step 2: each subset `T`
  have hT : ∀ T ∈ Py.powerset,
      ∑ h ∈ Icc 2 H, (if ∀ p ∈ T, (p : ℤ) ∣ Dpoly d h then ∏ p ∈ T, g p else 0)
        ≤ 2 * H * ∏ p ∈ T, (g p * E / p) := by
    intro T hTP
    rw [mem_powerset] at hTP
    have hTprime : ∀ p ∈ T, p.Prime := fun p hp => (mem_filter.mp (hTP hp)).2
    set q := ∏ p ∈ T, p with hq
    have hq0 : 0 < q := prod_pos fun p hp => (hTprime p hp).pos
    have hqH : q ≤ H := le_trans (Finset.prod_le_prod_of_subset_of_one_le hTP
      fun p hp _ => (mem_filter.mp hp).2.one_lt.le) hprim
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
    have hG : 0 ≤ ∏ p ∈ T, g p := prod_nonneg fun p hp => (hgP p (hTP hp)).1
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcount : ((Icc 2 H).filter (fun h => ∀ p ∈ T, (p : ℤ) ∣ Dpoly d h)).card
        ≤ E ^ T.card * (H / q + 1) := by
      refine le_trans (card_le_card ?_) (card_h_le d H T hTprime)
      intro h hh
      simp only [mem_filter, mem_Icc] at hh ⊢
      exact ⟨⟨by omega, hh.1.2⟩, hh.2⟩
    have hcountR : (((Icc 2 H).filter (fun h => ∀ p ∈ T, (p : ℤ) ∣ Dpoly d h)).card : ℝ)
        ≤ (E : ℝ) ^ T.card * (2 * H / q) := by
      have h1 : (((H / q : ℕ) : ℝ)) ≤ (H : ℝ) / q := Nat.cast_div_le
      have h2 : (1 : ℝ) ≤ (H : ℝ) / q := by
        rw [le_div_iff₀ hqr]; simp only [one_mul]; exact_mod_cast hqH
      calc _ ≤ ((E ^ T.card * (H / q + 1) : ℕ) : ℝ) := by exact_mod_cast hcount
        _ = (E : ℝ) ^ T.card * (((H / q : ℕ) : ℝ) + 1) := by push_cast; ring
        _ ≤ (E : ℝ) ^ T.card * (2 * H / q) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have : (2 * (H : ℝ)) / q = H / q + H / q := by ring
            linarith
    calc _ ≤ (E : ℝ) ^ T.card * (2 * H / q) * ∏ p ∈ T, g p := mul_le_mul_of_nonneg_right hcountR hG
      _ = 2 * H * ((∏ p ∈ T, g p) * (E : ℝ) ^ T.card / q) := by ring
      _ = 2 * H * ∏ p ∈ T, (g p * E / p) := by
          congr 1
          rw [prod_div_distrib, prod_mul_distrib, prod_const, hq, Nat.cast_prod]
  -- Step 3: sum over `T`
  have hsumT : ∑ T ∈ Py.powerset, ∏ p ∈ T, (g p * E / p) ≤ Real.exp A := by
    rw [← prod_one_add]
    have hnn : ∀ p ∈ Py, 0 ≤ g p * E / p := fun p hp => by
      have := (hgP p hp).1; positivity
    calc ∏ p ∈ Py, (1 + g p * E / p)
        ≤ Real.exp (∑ p ∈ Py, g p * E / p) := by
          rw [Real.exp_sum]
          apply Finset.prod_le_prod₀ (fun p hp => by have := hnn p hp; linarith)
          intro p hp
          have := Real.add_one_le_exp (g p * E / p); linarith
      _ ≤ Real.exp A := by
          apply Real.exp_le_exp.mpr
          calc ∑ p ∈ Py, g p * E / p ≤ ∑ p ∈ Py, A * ((p : ℝ) ^ 2)⁻¹ := by
                apply sum_le_sum
                intro p hp
                have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
                have hpp : (0 : ℝ) < p := by linarith
                have hb := (hgP p hp).2
                have hE0 : (0 : ℝ) ≤ E := by positivity
                calc g p * E / p ≤ (2 * K * 2 ^ K / p) * E / p := by gcongr
                  _ = A * ((p : ℝ) ^ 2)⁻¹ := by rw [hA]; field_simp
            _ = A * ∑ p ∈ Py, ((p : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
            _ ≤ A * 1 := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                calc ∑ p ∈ Py, ((p : ℝ) ^ 2)⁻¹ ≤ ∑ i ∈ Ioo 1 (y + 1), ((i : ℝ) ^ 2)⁻¹ := by
                      apply sum_le_sum_of_subset_of_nonneg
                      · intro p hp
                        simp only [hPy, mem_filter, mem_range] at hp
                        simp only [mem_Ioo]
                        exact ⟨hp.2.one_lt, hp.1⟩
                      · intro i _ _; positivity
                  _ ≤ 2 / (1 + 1) := sum_Ioo_inv_sq_le 1 (y + 1)
                  _ = 1 := by norm_num
            _ = A := mul_one A
  -- Assembly
  calc (1 / (H : ℝ)) * ∑ h ∈ Icc 2 H, Mprod d K h
      ≤ (1 / (H : ℝ)) * ∑ h ∈ Icc 2 H, Real.exp (2 * K * E) *
          ∑ T ∈ Py.powerset, (if ∀ p ∈ T, (p : ℤ) ∣ Dpoly d h then ∏ p ∈ T, g p else 0) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hpt) (by positivity)
    _ = (1 / (H : ℝ)) * Real.exp (2 * K * E) * ∑ T ∈ Py.powerset, ∑ h ∈ Icc 2 H,
          (if ∀ p ∈ T, (p : ℤ) ∣ Dpoly d h then ∏ p ∈ T, g p else 0) := by
        rw [← mul_sum, sum_comm]; ring
    _ ≤ (1 / (H : ℝ)) * Real.exp (2 * K * E) * ∑ T ∈ Py.powerset, 2 * H * ∏ p ∈ T, (g p * E / p) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hT) (by positivity)
    _ = 2 * Real.exp (2 * K * E) * ∑ T ∈ Py.powerset, ∏ p ∈ T, (g p * E / p) := by
        rw [← mul_sum]; field_simp
    _ ≤ 2 * Real.exp (2 * K * E) * Real.exp A :=
        mul_le_mul_of_nonneg_left hsumT (by positivity)
    _ = 2 * Real.exp (2 * K * E + A) := by rw [Real.exp_add]; ring

/-- **T0c for `H ≥ 4^4`, explicit constant.** With `K = dm` and `E = d² + 1`,
`H^{-1} ∑_{2≤h≤H} 𝔖_d(h)^m ≤ 2 exp(2KE + 2K 2^K E)`. -/
theorem avg_le_of_large (d m H : ℕ) (hH : 4 ^ 4 ≤ H) :
    (1 / (H : ℝ)) * ∑ h ∈ Icc 2 H, Sd d h ^ m
      ≤ 2 * Real.exp (2 * (d * m : ℕ) * (d * d + 1 : ℕ)
          + 2 * (d * m : ℕ) * 2 ^ (d * m) * (d * d + 1 : ℕ)) := by
  refine le_trans ?_ (avg_Mprod_le_of_large d (d * m) H hH)
  have hH0 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro h hh
  rw [mem_Icc] at hh
  calc Sd d h ^ m ≤ (∏ p ∈ (Dpoly d h).natAbs.primeFactors, cfac p ^ d) ^ m :=
        pow_le_pow_left₀ (Sd_nonneg d h) (Sd_le d h hh.1) m
    _ = Mprod d (d * m) h := by
        unfold Mprod; rw [← prod_pow]; simp_rw [← pow_mul]

/-- The majorant has bounded averages: for every `d, K` there is `C` with
`H^{-1} ∑_{2≤h≤H} M_K(h) ≤ C` for all `H ≥ 1`. -/
theorem Mprod_moment_bound (d K : ℕ) :
    ∃ C : ℝ, ∀ H : ℕ, 1 ≤ H → (1 / (H : ℝ)) * ∑ h ∈ Icc 2 H, Mprod d K h ≤ C := by
  refine ⟨max (2 * Real.exp (2 * (K : ℕ) * (d * d + 1 : ℕ)
          + 2 * (K : ℕ) * 2 ^ K * (d * d + 1 : ℕ)))
        (∑ h ∈ Icc 2 (4 ^ 4), Mprod d K h), fun H hH => ?_⟩
  rcases le_or_gt (4 ^ 4) H with hbig | hsmall
  · exact (avg_Mprod_le_of_large d K H hbig).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hnn : ∀ h, 0 ≤ Mprod d K h := fun h => le_trans zero_le_one (one_le_Mprod d K h)
    have hsum0 : 0 ≤ ∑ h ∈ Icc 2 H, Mprod d K h := sum_nonneg fun h _ => hnn h
    have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
    calc (1 / (H : ℝ)) * ∑ h ∈ Icc 2 H, Mprod d K h ≤ 1 * ∑ h ∈ Icc 2 H, Mprod d K h := by
          apply mul_le_mul_of_nonneg_right _ hsum0
          rw [div_le_one (by linarith)]; exact hHr
      _ ≤ ∑ h ∈ Icc 2 (4 ^ 4), Mprod d K h := by
          rw [one_mul]
          apply sum_le_sum_of_subset_of_nonneg
          · intro h; simp only [mem_Icc]; omega
          · intro h _ _; exact hnn h

/-- **T0c (`H4-reframed-v3`, line 263).** For every `d` and `m` there is a constant `C` with
`H^{-1} ∑_{2≤h≤H} 𝔖_d(h)^m ≤ C` for every `H ≥ 1`. -/
theorem Sd_moment_bound (d m : ℕ) :
    ∃ C : ℝ, ∀ H : ℕ, 1 ≤ H → (1 / (H : ℝ)) * ∑ h ∈ Icc 2 H, Sd d h ^ m ≤ C := by
  refine ⟨max (2 * Real.exp (2 * (d * m : ℕ) * (d * d + 1 : ℕ)
          + 2 * (d * m : ℕ) * 2 ^ (d * m) * (d * d + 1 : ℕ)))
        (∑ h ∈ Icc 2 (4 ^ 4), Sd d h ^ m), fun H hH => ?_⟩
  rcases le_or_gt (4 ^ 4) H with hbig | hsmall
  · exact (avg_le_of_large d m H hbig).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hnn : ∀ h, 0 ≤ Sd d h ^ m := fun h => pow_nonneg (Sd_nonneg d h) m
    have hsum0 : 0 ≤ ∑ h ∈ Icc 2 H, Sd d h ^ m := sum_nonneg fun h _ => hnn h
    have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
    calc (1 / (H : ℝ)) * ∑ h ∈ Icc 2 H, Sd d h ^ m ≤ 1 * ∑ h ∈ Icc 2 H, Sd d h ^ m := by
          apply mul_le_mul_of_nonneg_right _ hsum0
          rw [div_le_one (by linarith)]; exact hHr
      _ ≤ ∑ h ∈ Icc 2 (4 ^ 4), Sd d h ^ m := by
          rw [one_mul]
          apply sum_le_sum_of_subset_of_nonneg
          · intro h; simp only [mem_Icc]; omega
          · intro h _ _; exact hnn h

end H4P.HL2b

#print axioms H4P.HL2b.Sd_nonneg
#print axioms H4P.HL2b.Sd_le
#print axioms H4P.HL2b.card_h_le
#print axioms H4P.HL2b.avg_le_of_large
#print axioms H4P.HL2b.Sd_moment_bound
#print axioms H4P.HL2b.Mprod_moment_bound
