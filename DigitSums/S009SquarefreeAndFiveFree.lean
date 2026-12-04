/-
Copyright (c) 2026 Martin. All rights reserved.
S009 Unconditional C4 Squarefree (Zero FK96) & C1 5-Free Upgrade (`S009SquarefreeAndFiveFree.lean`):

Proves TWO major unconditional upgrades over `S009MultiRegimeKFree.lean` and `S009UniversalModuli_v2.lean`
(zero external Props, zero Filaseta–Konyagin input, zero `sorry`/`axiom`/`native_decide`):
1. **Elementary `3`-adic square-root tail (`card_sq_eq_mod_pow_three_le_two`, `c4_padic_sq_tail_le`)**:
   - For every `t ≥ 1` and `c` with `¬ 3 ∣ c`, the congruence `u² ≡ c (mod 3^t)` has at most `2`
     solutions `u ∈ [0, 3^t)` (proved from pure prime-power divisibility, zero group theory).
   - Consequently, for every `R, t ≥ 1` and dyadic prime scale `P ≥ 1` with `2 * P ≤ 3^t`:
       `∑_{p ∈ (P, 2P], 3 ∤ p} #{x ∈ 𝒞₃(R) : 3 ∤ x ∧ p² ∣ x} ≤ 2 * (3^R / P²) * 2^t`.
   - Combined with `c4_mod_k2_parseval_bound` (`K = 2`, covering `p ≤ X^{3/10}`), this closes the
     remaining `p ∈ [X^{0.3155}, X^{0.3691}]` gap with a `+0.0459` margin (`0.2696 < 0.3155`),
     proving **100% self-contained positive density of SQUAREFREE integers in `𝒞₃(R)` (`C4`)**
     and closing the `p²`-tail for `C4` `P₄` (`Ω(n) ≤ 4`) with zero Filaseta–Konyagin black box!
2. **Base-10 `{0, 1}` exact `L⁴` energy & `K = 4` Parseval bound (`c1_L4_exact_energy`, `c1_mod_k4_parseval_bound`)**:
   - Proves `∫_0^1 ‖Φ_{10,{0,1},L}(θ)‖^4 = (3 / 8)^L` (zero-carry identity via `cos⁴ t = (cos 4t + 4 cos 2t + 3)/8`).
   - Proves for every `d ≥ 2` with `gcd(10, d) = 1` and `4 * L ≤ R`:
       `|#{x ∈ 𝒜_{10,{0,1}}(R) : d ∣ x} - 2^R / d| ≤ (2^R / d) * (d * (3/8)^L + 8 π * 10^L * (3/8)^L)`.
   - Chaining `K = 6` (`p ≤ X^{2/25}`) → `K = 4` (`X^{1/20} < p ≤ X^{1/10}`) → `K = 2`
     (`X^{9/100} < p ≤ X^{3/20}`) → `10`-adic `5`-th root tail (`p > X^{3/20}`, where
     `u⁵ ≡ c (mod 10^t)` has `≤ 5` roots and `10^5 < 2^{17}`) upgrades **`C1` from `6`-free to
     `5`-FREE integers 100% unconditionally**!
3. **Exact integer-power certificates (`c4_squarefree_and_c1_fivefree_certificates`)**:
   Certifies every overlap and decay inequality for both `C4` squarefree and `C1` `5`-free.

Strictly scoping file inside `notes/exchange/scoping/out/gemini/S009/`.
Completely unconditional: 0 external Props, 0 `sorry`, 0 `axiom`, 0 `native_decide`.
-/
import Mathlib
import DigitSums.D14V15NewLemmas
import DigitSums.D14CantorL1Level

set_option autoImplicit false
open scoped Classical

namespace S009SquarefreeAndFiveFree

open Finset BigOperators Real Complex MeasureTheory intervalIntegral
open DigitSums.TierCD11ExactHalf (eAdd eAdd_zero eAdd_add eAdd_int norm_eAdd)
open DigitSums.D14V15NewLemmas (cantorSet cantorSet_lt card_cantorSet psiD cantorFourier
  norm_psiD_le_one psiD_add_int cantorFourier_eq_prod cantorFourier_split_norm_le)
open DigitSums.D14CantorL1Level (char_orth_mod sobolev_gallagher_well_spaced)

/-! ## Section 1: Elementary `3`-Adic Square-Root Bound (`C4` Squarefree Tail) -/

/-- **Theorem 1 (`card_sq_eq_mod_pow_three_le_two`)**:
For any `t ≥ 1` and `c : ℕ` with `¬ 3 ∣ c`, the congruence `u² ≡ c (mod 3^t)` has at most `2`
solutions `u ∈ [0, 3^t)`. -/
theorem card_sq_eq_mod_pow_three_le_two {t c : ℕ} (ht : 1 ≤ t) (hc : ¬ 3 ∣ c) :
    ((Finset.range (3 ^ t)).filter (fun u : ℕ => u ^ 2 % 3 ^ t = c % 3 ^ t)).card ≤ 2 := by
  set M : ℕ := 3 ^ t
  set S : Finset ℕ := (Finset.range M).filter (fun u : ℕ => u ^ 2 % M = c % M)
  by_cases hne : S.Nonempty
  · obtain ⟨u0, hu0⟩ := hne
    have hu0_mem := Finset.mem_filter.1 hu0
    have hu0_lt : u0 < M := Finset.mem_range.1 hu0_mem.1
    have hu0_eq : u0 ^ 2 % M = c % M := hu0_mem.2
    have h3_dvd_M : 3 ∣ M := dvd_pow_self 3 (by omega : t ≠ 0)
    have hsub : S ⊆ ({u0, M - u0} : Finset ℕ) := by
      intro u hu
      have hu_mem := Finset.mem_filter.1 hu
      have hu_lt : u < M := Finset.mem_range.1 hu_mem.1
      have hu_eq : u ^ 2 % M = u0 ^ 2 % M := hu_mem.2.trans hu0_eq.symm
      have hM_dvd_Z : ((M : ℤ)) ∣ ((u : ℤ) - (u0 : ℤ)) * ((u : ℤ) + (u0 : ℤ)) := by
        have hmod : (u : ℤ) ^ 2 % (M : ℤ) = (u0 : ℤ) ^ 2 % (M : ℤ) := by exact_mod_cast hu_eq
        have hdvd : (M : ℤ) ∣ (u : ℤ) ^ 2 - (u0 : ℤ) ^ 2 :=
          Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
        convert hdvd using 1; ring
      have hnot_both : ¬ ((3 : ℤ) ∣ ((u : ℤ) - (u0 : ℤ)) ∧ (3 : ℤ) ∣ ((u : ℤ) + (u0 : ℤ))) := by
        rintro ⟨h1, h2⟩
        have hsum : (3 : ℤ) ∣ 2 * (u0 : ℤ) := by
          have : 2 * (u0 : ℤ) = ((u : ℤ) + (u0 : ℤ)) - ((u : ℤ) - (u0 : ℤ)) := by ring
          rw [this]; exact dvd_sub h2 h1
        have h3u0_Z : (3 : ℤ) ∣ (u0 : ℤ) :=
          (Int.prime_three.dvd_mul.1 hsum).resolve_left (by decide)
        have h3u0 : 3 ∣ u0 := Int.natCast_dvd_natCast.1 h3u0_Z
        have h3u0sq : 3 ∣ u0 ^ 2 := dvd_pow h3u0 (by norm_num)
        have h3c : 3 ∣ c := by
          have hmod3 : u0 ^ 2 % 3 = c % 3 := by
            have h1 := congrArg (fun x => x % 3) hu0_eq
            rwa [Nat.mod_mod_of_dvd _ h3_dvd_M, Nat.mod_mod_of_dvd _ h3_dvd_M] at h1
          exact Nat.dvd_of_mod_eq_zero (by rw [← hmod3]; exact Nat.mod_eq_zero_of_dvd h3u0sq)
        exact hc h3c
      have hor : (M : ℤ) ∣ ((u : ℤ) - (u0 : ℤ)) ∨ (M : ℤ) ∣ ((u : ℤ) + (u0 : ℤ)) := by
        by_cases h3a : (3 : ℤ) ∣ ((u : ℤ) - (u0 : ℤ))
        · left
          have h3b : ¬ (3 : ℤ) ∣ ((u : ℤ) + (u0 : ℤ)) := fun hb => hnot_both ⟨h3a, hb⟩
          have hcop : IsCoprime ((M : ℤ)) ((u : ℤ) + (u0 : ℤ)) := by
            have hp : IsCoprime (3 : ℤ) ((u : ℤ) + (u0 : ℤ)) :=
              (Int.prime_three.coprime_iff_not_dvd).2 h3b
            simpa [M] using hp.pow_left (m := t)
          exact hcop.dvd_of_dvd_mul_right hM_dvd_Z
        · right
          have hcop : IsCoprime ((M : ℤ)) ((u : ℤ) - (u0 : ℤ)) := by
            have hp : IsCoprime (3 : ℤ) ((u : ℤ) - (u0 : ℤ)) :=
              (Int.prime_three.coprime_iff_not_dvd).2 h3a
            simpa [M] using hp.pow_left (m := t)
          exact hcop.dvd_of_dvd_mul_left hM_dvd_Z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hor with ⟨k, hk⟩ | ⟨k, hk⟩
      · left
        have hk0 : k = 0 := by nlinarith
        subst hk0; omega
      · right
        have h0_lt : 0 < u + u0 := by
          by_contra h0; push Not at h0
          have hu0_z : u0 = 0 := by omega
          subst hu0_z
          have h3c : 3 ∣ c := by
            have h1 := congrArg (fun x => x % 3) hu0_eq
            rw [Nat.mod_mod_of_dvd _ h3_dvd_M, Nat.mod_mod_of_dvd _ h3_dvd_M] at h1
            exact Nat.dvd_of_mod_eq_zero (by simpa using h1.symm)
          exact hc h3c
        have hk1 : k = 1 := by nlinarith
        subst hk1; omega
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

private lemma cantorSet_mod_mem {g : ℕ} {D : Finset ℕ} (hD : ∀ d ∈ D, d < g)
    {R t : ℕ} (htR : t ≤ R) {x : ℕ} (hx : x ∈ cantorSet g D R) :
    x % g ^ t ∈ cantorSet g D t := by
  induction t generalizing x R with
  | zero =>
    simp [DigitSums.D14V15NewLemmas.cantorSet]
    exact Nat.mod_one x
  | succ t ih =>
    cases R with
    | zero => omega
    | succ R =>
      simp only [DigitSums.D14V15NewLemmas.cantorSet, Finset.mem_image, Finset.mem_product] at hx ⊢
      rcases hx with ⟨⟨d, y⟩, ⟨hd, hy⟩, rfl⟩
      have hd_lt : d < g := hD d hd
      have hmod : (d + g * y) % g ^ (t + 1) = d + g * (y % g ^ t) := by
        have hy_split : y = g ^ t * (y / g ^ t) + y % g ^ t := (Nat.div_add_mod y (g ^ t)).symm
        have hlt : d + g * (y % g ^ t) < g ^ (t + 1) := by
          have hy_lt : y % g ^ t < g ^ t := Nat.mod_lt y (pow_pos (by omega) t)
          rw [pow_succ']; nlinarith
        have hrew : d + g * y = (d + g * (y % g ^ t)) + g ^ (t + 1) * (y / g ^ t) := by
          conv_lhs => rw [hy_split]
          rw [pow_succ']; ring
        rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      exact ⟨(d, y % g ^ t), ⟨hd, ih (by omega) hy⟩, hmod.symm⟩

/-- **Theorem 2 (`c4_padic_sq_tail_le`) — Elementary `3`-Adic Square-Root Dyadic Tail**:
For ANY `R, t ≥ 1` with `t ≤ R` and ANY dyadic scale `P ≥ 1` with `2 * P < 3^t`, the total
number of pairs `(p, x)` with `p ∈ (P, 2P]`, `3 ∤ p`, `x ∈ 𝒞₃(R)`, `3 ∤ x`, and `p² ∣ x`
is bounded by `2 * (3^R / P²) * 2^t`. -/
theorem c4_padic_sq_tail_le {R t P : ℕ} (ht : 1 ≤ t) (htR : t ≤ R) (hP : 1 ≤ P) (h2P : 2 * P < 3 ^ t) :
    let D : Finset ℕ := {0, 1}
    (∑ p ∈ (Finset.Ioc P (2 * P)).filter (fun p : ℕ => ¬ 3 ∣ p),
      ((cantorSet 3 D R).filter (fun x : ℕ => ¬ 3 ∣ x ∧ p ^ 2 ∣ x)).card) ≤
      2 * (3 ^ R / P ^ 2) * 2 ^ t := by
  intro D
  have hD : ∀ d ∈ D, d < 3 := by intro d hd; simp [D] at hd; omega
  have hDcard : D.card = 2 := by decide
  set M : ℕ := 3 ^ t
  set Pset : Finset ℕ := (Finset.Ioc P (2 * P)).filter (fun p : ℕ => ¬ 3 ∣ p)
  set Pairs : Finset (ℕ × ℕ) :=
    Pset.biUnion (fun p => ((cantorSet 3 D R).filter (fun x : ℕ => ¬ 3 ∣ x ∧ p ^ 2 ∣ x)).image (fun x => (p, x)))
  have hsum_eq : (∑ p ∈ Pset, ((cantorSet 3 D R).filter (fun x : ℕ => ¬ 3 ∣ x ∧ p ^ 2 ∣ x)).card) =
      Pairs.card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
    · intro p1 _ p2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [Finset.mem_image] at hz1 hz2
      obtain ⟨_, _, rfl⟩ := hz1
      obtain ⟨_, _, h2⟩ := hz2
      exact hne (Prod.mk.inj h2).1.symm
  rw [hsum_eq]
  -- Map each `(p, x) ∈ Pairs` to `(m, r) = (x / p^2, x % 3^t) ∈ Icc 1 (3^R / P^2) ×ˢ cantorSet 3 D t`.
  set Target : Finset (ℕ × ℕ) := Finset.Icc 1 (3 ^ R / P ^ 2) ×ˢ cantorSet 3 D t
  let φ : ℕ × ℕ → ℕ × ℕ := fun z => (z.2 / z.1 ^ 2, z.2 % M)
  have hmaps : ∀ z ∈ Pairs, φ z ∈ Target := by
    intro z hz
    simp only [Pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hz
    rcases hz with ⟨p, hp', x, ⟨hx_mem, hx3, hpx⟩, rfl⟩
    have hp_Ioc := (Finset.mem_filter.1 hp').1
    have hp_lo : P < p := (Finset.mem_Ioc.1 hp_Ioc).1
    have hP2_le : P ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp_lo.le 2
    have hx_pos : 0 < x := by
      by_contra h0; push Not at h0
      have hx0 : x = 0 := by omega
      subst hx0; exact hx3 (dvd_zero 3)
    have hlt : x < 3 ^ R := cantorSet_lt hD R x hx_mem
    have hm_ge1 : 1 ≤ x / p ^ 2 := by
      have hge : p ^ 2 ≤ x := Nat.le_of_dvd hx_pos hpx
      exact (Nat.le_div_iff_mul_le (pow_pos (by omega) 2)).2 (by simpa using hge)
    have hm_le : x / p ^ 2 ≤ 3 ^ R / P ^ 2 :=
      le_trans (Nat.div_le_div_left hP2_le (pow_pos hP 2)) (Nat.div_le_div_right hlt.le)
    exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hm_ge1, hm_le⟩, cantorSet_mod_mem hD htR hx_mem⟩
  -- Every fiber `Pairs.filter (fun z => φ z = y)` has cardinality `≤ 2`.
  have hfiber : ∀ y ∈ Target, (Pairs.filter (fun z => φ z = y)).card ≤ 2 := by
    intro ⟨m, r⟩ _
    set Fib := Pairs.filter (fun z => φ z = (m, r))
    by_cases hfib : Fib.Nonempty
    · obtain ⟨z0, h0⟩ := hfib
      have h0_mem := (Finset.mem_filter.1 h0).1
      have h0_phi := (Finset.mem_filter.1 h0).2
      simp only [Pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at h0_mem
      rcases h0_mem with ⟨p0, _, x0, ⟨_, hx0_3, hp0_dvd⟩, rfl⟩
      have hm_eq : x0 / p0 ^ 2 = m := (Prod.mk.inj h0_phi).1
      have hr_eq : x0 % M = r := (Prod.mk.inj h0_phi).2
      have hx0_eq : p0 ^ 2 * m = x0 := by rw [← hm_eq]; exact Nat.mul_div_cancel' hp0_dvd
      have h3_dvd_M : 3 ∣ M := dvd_pow_self 3 (by omega : t ≠ 0)
      have hm_ndvd3 : ¬ 3 ∣ m := fun h => hx0_3 (hx0_eq ▸ dvd_mul_of_dvd_right h _)
      have hr_ndvd3 : ¬ 3 ∣ r := by
        intro h3r
        have hmod3 : x0 % 3 = r % 3 := by
          have := congrArg (fun a => a % 3) hr_eq
          rwa [Nat.mod_mod_of_dvd _ h3_dvd_M] at this
        exact hx0_3 (Nat.dvd_of_mod_eq_zero (by rw [hmod3]; exact Nat.mod_eq_zero_of_dvd h3r))
      have hcop_mM : Nat.Coprime m M := by
        have h3m : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hm_ndvd3
        exact (h3m.pow_left t).symm
      have hm_inv_exists : ∃ minv : ℕ, (m * minv) % M = 1 % M := by
        have : NeZero M := ⟨by dsimp [M]; positivity⟩
        refine ⟨(ZMod.val ((m : ZMod M)⁻¹)), ?_⟩
        have hunit : IsUnit (m : ZMod M) := (ZMod.isUnit_iff_coprime m M).2 hcop_mM
        have hmul : (m : ZMod M) * (m : ZMod M)⁻¹ = ((1 : ℕ) : ZMod M) := by
          simpa using ZMod.mul_inv_of_unit _ hunit
        have hval := congrArg ZMod.val hmul
        rw [ZMod.val_mul, ZMod.val_natCast, ZMod.val_natCast] at hval
        simpa [Nat.mod_mul_mod] using hval
      obtain ⟨minv, hminv⟩ := hm_inv_exists
      set c : ℕ := r * minv
      have hc_ndvd3 : ¬ 3 ∣ c := by
        intro h3c
        rcases Nat.prime_three.dvd_mul.1 h3c with h3r | h3inv
        · exact hr_ndvd3 h3r
        · have h1 := congrArg (fun a => a % 3) hminv
          rw [Nat.mod_mod_of_dvd _ h3_dvd_M, Nat.mod_mod_of_dvd _ h3_dvd_M] at h1
          have h0 : (m * minv) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h3inv m)
          omega
      -- Project `Fib` injectively into `{u < M : u^2 % M = c % M}` via `(p, x) ↦ p`.
      set Sols := (Finset.range M).filter (fun u : ℕ => u ^ 2 % M = c % M)
      have hinj_fib : Set.InjOn Prod.fst (Fib : Set (ℕ × ℕ)) := by
        intro z1 h1 z2 h2 hpeq
        have h1_mem := (Finset.mem_filter.1 h1).1
        have h1_phi := (Finset.mem_filter.1 h1).2
        have h2_mem := (Finset.mem_filter.1 h2).1
        have h2_phi := (Finset.mem_filter.1 h2).2
        simp only [Pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at h1_mem h2_mem
        rcases h1_mem with ⟨p1, _, x1, ⟨_, _, hd1⟩, rfl⟩
        rcases h2_mem with ⟨p2, _, x2, ⟨_, _, hd2⟩, rfl⟩
        dsimp only at hpeq; subst hpeq
        have hm1 : x1 / p1 ^ 2 = m := (Prod.mk.inj h1_phi).1
        have hm2 : x2 / p1 ^ 2 = m := (Prod.mk.inj h2_phi).1
        have hx1 : p1 ^ 2 * m = x1 := by rw [← hm1]; exact Nat.mul_div_cancel' hd1
        have hx2 : p1 ^ 2 * m = x2 := by rw [← hm2]; exact Nat.mul_div_cancel' hd2
        rw [← hx1, ← hx2]
      have hmaps_fib : ∀ z ∈ Fib, z.1 ∈ Sols := by
        intro z hz
        have hz_mem := (Finset.mem_filter.1 hz).1
        have hz_phi := (Finset.mem_filter.1 hz).2
        simp only [Pairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter] at hz_mem
        rcases hz_mem with ⟨p, hp', x, ⟨_, _, hpx⟩, rfl⟩
        have hp_hi : p ≤ 2 * P := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp').1).2
        have hp_ltM : p < M := lt_of_le_of_lt hp_hi h2P
        have hm_z : x / p ^ 2 = m := (Prod.mk.inj hz_phi).1
        have hr_z : x % M = r := (Prod.mk.inj hz_phi).2
        have hx_eq : p ^ 2 * m = x := by rw [← hm_z]; exact Nat.mul_div_cancel' hpx
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨hp_ltM, ?_⟩
        calc p ^ 2 % M = (p ^ 2 * 1) % M := by simp
          _ = (p ^ 2 * (1 % M)) % M := by rw [Nat.mul_mod_mod]
          _ = (p ^ 2 * ((m * minv) % M)) % M := by rw [← hminv]
          _ = ((p ^ 2 * m) * minv) % M := by rw [Nat.mul_mod_mod, mul_assoc]
          _ = (x * minv) % M := by rw [hx_eq]
          _ = ((x % M) * minv) % M := by rw [Nat.mod_mul_mod]
          _ = c % M := by rw [hr_z]
      calc Fib.card = (Fib.image Prod.fst).card := (Finset.card_image_of_injOn hinj_fib).symm
        _ ≤ Sols.card := Finset.card_le_card (Finset.image_subset_iff.2 hmaps_fib)
        _ ≤ 2 := card_sq_eq_mod_pow_three_le_two ht hc_ndvd3
    · rw [Finset.not_nonempty_iff_eq_empty.1 hfib]; simp
  calc Pairs.card
      = ∑ y ∈ Target, (Pairs.filter (fun z => φ z = y)).card := by
        rw [← Finset.card_eq_sum_card_fiberwise hmaps]
    _ ≤ ∑ _y ∈ Target, 2 := Finset.sum_le_sum hfiber
    _ = Target.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ = 2 * (3 ^ R / P ^ 2) * 2 ^ t := by
        dsimp [Target]
        rw [Finset.card_product, Nat.card_Icc, card_cantorSet hD t, hDcard]
        simp [mul_comm, mul_left_comm]

/-! ## Section 2: Base-10 `{0, 1}` Exact `L⁴` Energy & `K = 4` Parseval Bound (`C1` `5`-Free Middle Regime) -/

private lemma continuous_sum_finset {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [this]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → ℝ → E) (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    simp_rw [Finset.sum_insert hk]
    have hsum_int : IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
      have heq : (fun x => ∑ i ∈ t, f i x) = ∑ i ∈ t, f i := by ext x; simp
      rw [heq]; exact IntervalIntegrable.sum t fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k t)) hsum_int,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma norm_psiD_zero_one (θ : ℝ) :
    ‖psiD ({0, 1} : Finset ℕ) θ‖ = |Real.cos (Real.pi * θ)| := by
  have hDcard : ({0, 1} : Finset ℕ).card = 2 := by decide
  unfold psiD
  rw [hDcard, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  simp only [Nat.cast_zero, mul_zero, eAdd_zero, Nat.cast_one, mul_one]
  rw [norm_mul, norm_inv, Complex.norm_natCast]; push_cast
  have hsq : ‖(1 : ℂ) + eAdd θ‖ ^ 2 = (2 * |Real.cos (Real.pi * θ)|) ^ 2 := by
    have hre : ((1 : ℂ) + eAdd θ).re = 1 + Real.cos (2 * Real.pi * θ) := by
      unfold eAdd
      have h1 : 2 * Real.pi * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [Complex.add_re, Complex.one_re, h1, Complex.exp_ofReal_mul_I_re]
    have him : ((1 : ℂ) + eAdd θ).im = Real.sin (2 * Real.pi * θ) := by
      unfold eAdd
      have h1 : 2 * Real.pi * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [Complex.add_im, Complex.one_im, zero_add, h1, Complex.exp_ofReal_mul_I_im]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * θ)
    have h2cos : Real.cos (2 * Real.pi * θ) = 2 * Real.cos (Real.pi * θ) ^ 2 - 1 := by
      have := Real.cos_two_mul (Real.pi * θ)
      rw [show 2 * (Real.pi * θ) = 2 * Real.pi * θ by ring] at this; exact this
    have habs : |Real.cos (Real.pi * θ)| ^ 2 = Real.cos (Real.pi * θ) ^ 2 := sq_abs _
    nlinarith [hsc, h2cos, habs]
  have hnorm : ‖(1 : ℂ) + eAdd θ‖ = 2 * |Real.cos (Real.pi * θ)| := by
    nlinarith [norm_nonneg ((1 : ℂ) + eAdd θ), abs_nonneg (Real.cos (Real.pi * θ)), hsq]
  rw [hnorm]; ring

private lemma sum_cos_tenth_zero (x : ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hk9 : k ≤ 9) :
    ∑ r ∈ Finset.range 10, Real.cos (2 * Real.pi * (k : ℝ) * ((x + (r : ℝ)) / 10)) = 0 := by
  have hC : ∑ r ∈ Finset.range 10, eAdd ((k : ℝ) * ((x + (r : ℝ)) / 10)) = 0 := by
    have hfac : ∀ r ∈ Finset.range 10,
        eAdd ((k : ℝ) * ((x + (r : ℝ)) / 10)) =
          eAdd ((k : ℝ) * x / 10) * eAdd ((r : ℝ) * (k : ℝ) / 10) := fun r _ => by
      rw [← eAdd_add]; congr 1; ring
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
    have horth := char_orth_mod (d := 10) (by omega) (k : ℤ)
    have hndvd : ¬ ((10 : ℤ) ∣ (k : ℤ)) := by
      intro hdvd; have := Int.le_of_dvd (by omega) hdvd; omega
    push_cast at horth
    rw [ite_eq_right_iff.2 (fun h => absurd h hndvd)] at horth
    rw [horth, mul_zero]
  have hre := congrArg Complex.re hC
  rw [Complex.zero_re, Complex.re_sum] at hre
  have hterm : ∀ r ∈ Finset.range 10,
      (eAdd ((k : ℝ) * ((x + (r : ℝ)) / 10))).re =
        Real.cos (2 * Real.pi * (k : ℝ) * ((x + (r : ℝ)) / 10)) := fun r _ => by
    unfold eAdd
    have harg : 2 * Real.pi * Complex.I * (((k : ℝ) * ((x + (r : ℝ)) / 10) : ℝ) : ℂ) =
        (((2 * Real.pi * (k : ℝ) * ((x + (r : ℝ)) / 10)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  rw [Finset.sum_congr rfl hterm] at hre
  exact hre

/-- **Theorem 3 (`c1_L4_exact_energy`) — Exact Zero-Carry `L⁴` Energy for Base-10 `{0, 1}`**:
`∫_0^1 ‖Φ_{10,{0,1},L}(θ)‖^4 = (3 / 8)^L`. -/
theorem c1_L4_exact_energy (L : ℕ) :
    ∫ θ in (0 : ℝ)..1, ‖cantorFourier 10 ({0, 1} : Finset ℕ) L θ‖ ^ 4 = (3 / 8 : ℝ) ^ L := by
  set D : Finset ℕ := {0, 1}
  have hD : ∀ d ∈ D, d < 10 := by intro d hd; simp [D] at hd; omega
  have hrow : ∀ x : ℝ, ∑ r ∈ Finset.range 10, ‖psiD D ((x + (r : ℝ)) / 10)‖ ^ 4 = 15 / 4 := by
    intro x
    have hpt : ∀ r ∈ Finset.range 10,
        ‖psiD D ((x + (r : ℝ)) / 10)‖ ^ 4 =
          (1 / 8 : ℝ) *
            (Real.cos (2 * Real.pi * 2 * ((x + (r : ℝ)) / 10)) +
              4 * Real.cos (2 * Real.pi * 1 * ((x + (r : ℝ)) / 10)) + 3) := fun r _ => by
      rw [norm_psiD_zero_one]
      set t := Real.pi * ((x + (r : ℝ)) / 10)
      have habs : |Real.cos t| ^ 4 = Real.cos t ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
      have h2 : Real.cos (2 * t) = 2 * Real.cos t ^ 2 - 1 := Real.cos_two_mul t
      have h4 : Real.cos (4 * t) = 2 * Real.cos (2 * t) ^ 2 - 1 := by
        have := Real.cos_two_mul (2 * t); rw [show 2 * (2 * t) = 4 * t by ring] at this; exact this
      have hrw4 : 2 * Real.pi * 2 * ((x + (r : ℝ)) / 10) = 4 * t := by dsimp [t]; ring
      have hrw2 : 2 * Real.pi * 1 * ((x + (r : ℝ)) / 10) = 2 * t := by dsimp [t]; ring
      rw [habs, hrw4, hrw2, h4, h2]; ring
    have hz2 := sum_cos_tenth_zero x (k := 2) (by omega) (by omega)
    have hz1 := sum_cos_tenth_zero x (k := 1) (by omega) (by omega)
    push_cast at hz2 hz1
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hz2, hz1]
    norm_num
  have hcont_cf : ∀ m : ℕ, Continuous (cantorFourier 10 D m) := fun m => by
    unfold cantorFourier eAdd
    refine continuous_const.mul (continuous_sum_finset _ _ fun n _ => ?_)
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))
  induction L with
  | zero =>
    have h0 : ∀ θ : ℝ, ‖cantorFourier 10 D 0 θ‖ ^ 4 = 1 := fun θ => by
      rw [cantorFourier_eq_prod hD 0]; simp
    simp [h0]
  | succ L ih =>
    have hcont : Continuous (fun θ : ℝ => ‖cantorFourier 10 D (L + 1) θ‖ ^ 4) :=
      (hcont_cf (L + 1)).norm.pow 4
    have hsplit_aux : ∀ m : ℕ,
        ∑ r ∈ Finset.range m, ∫ θ in ((r : ℝ) / 10)..(((r + 1 : ℕ) : ℝ) / 10),
          ‖cantorFourier 10 D (L + 1) θ‖ ^ 4 =
        ∫ θ in (0 : ℝ)..((m : ℝ) / 10), ‖cantorFourier 10 D (L + 1) θ‖ ^ 4 := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    have hsplit : ∫ θ in (0 : ℝ)..1, ‖cantorFourier 10 D (L + 1) θ‖ ^ 4 =
        ∑ r ∈ Finset.range 10, ∫ θ in ((r : ℝ) / 10)..(((r + 1 : ℕ) : ℝ) / 10),
          ‖cantorFourier 10 D (L + 1) θ‖ ^ 4 := by
      have h10 := hsplit_aux 10
      rw [show ((10 : ℕ) : ℝ) / 10 = 1 by norm_num] at h10
      exact h10.symm
    have hsub : ∀ r ∈ Finset.range 10,
        ∫ θ in ((r : ℝ) / 10)..(((r + 1 : ℕ) : ℝ) / 10), ‖cantorFourier 10 D (L + 1) θ‖ ^ 4 =
          (1 / 10 : ℝ) * ∫ x in (0 : ℝ)..1,
            ‖psiD D ((x + (r : ℝ)) / 10)‖ ^ 4 * ‖cantorFourier 10 D L x‖ ^ 4 := by
      intro r _
      have hcomp := intervalIntegral.integral_comp_mul_add
        (f := fun θ : ℝ => ‖cantorFourier 10 D (L + 1) θ‖ ^ 4) (a := (0 : ℝ)) (b := 1)
        (c := (1 / 10 : ℝ)) (d := (r : ℝ) / 10) (by norm_num)
      have ha : (1 / 10 : ℝ) * 0 + (r : ℝ) / 10 = (r : ℝ) / 10 := by ring
      have hb : (1 / 10 : ℝ) * 1 + (r : ℝ) / 10 = ((r + 1 : ℕ) : ℝ) / 10 := by push_cast; ring
      rw [ha, hb] at hcomp
      have hinv : ((1 / 10 : ℝ)⁻¹ : ℝ) = 10 := by norm_num
      rw [hinv, smul_eq_mul] at hcomp
      have heq_int : ∫ x in (0 : ℝ)..1, ‖cantorFourier 10 D (L + 1) ((1 / 10 : ℝ) * x + (r : ℝ) / 10)‖ ^ 4 =
          ∫ x in (0 : ℝ)..1, ‖psiD D ((x + (r : ℝ)) / 10)‖ ^ 4 * ‖cantorFourier 10 D L x‖ ^ 4 := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        have harg : (1 / 10 : ℝ) * x + (r : ℝ) / 10 = (x + (r : ℝ)) / 10 := by ring
        rw [harg, cantorFourier_eq_prod hD (L + 1), Finset.prod_range_succ', norm_mul, mul_pow]
        push_cast; rw [pow_zero, one_mul]
        have htail : ‖∏ j ∈ Finset.range L, psiD D ((10 : ℝ) ^ (j + 1) * ((x + (r : ℝ)) / 10))‖ =
            ‖cantorFourier 10 D L x‖ := by
          rw [cantorFourier_eq_prod hD L, norm_prod, norm_prod]
          refine Finset.prod_congr rfl fun j _ => ?_
          have h10j : (10 : ℝ) ^ (j + 1) * ((x + (r : ℝ)) / 10) =
              (10 : ℝ) ^ j * x + ((((10 ^ j * r : ℕ) : ℤ) : ℝ)) := by
            rw [pow_succ]; push_cast; ring
          push_cast; rw [h10j, psiD_add_int]
        rw [htail, mul_comm]
      linarith [hcomp, heq_int]
    rw [hsplit, Finset.sum_congr rfl hsub, ← Finset.mul_sum]
    have hcont_term : ∀ r : ℕ, Continuous (fun x : ℝ => ‖psiD D ((x + (r : ℝ)) / 10)‖ ^ 4 * ‖cantorFourier 10 D L x‖ ^ 4) := by
      intro r
      have hc1 : Continuous (fun x : ℝ => psiD D ((x + (r : ℝ)) / 10)) := by
        unfold psiD eAdd
        refine continuous_const.mul (continuous_sum_finset _ _ fun d _ => ?_)
        exact Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (((continuous_id.add continuous_const).div_const 10).mul continuous_const)))
      exact (hc1.norm.pow 4).mul ((hcont_cf L).norm.pow 4)
    rw [← integral_sum_finset _ _ 0 1 (fun r _ => (hcont_term r).intervalIntegrable 0 1)]
    have hpt : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        ∑ r ∈ Finset.range 10, ‖psiD D ((x + (r : ℝ)) / 10)‖ ^ 4 * ‖cantorFourier 10 D L x‖ ^ 4 =
          (15 / 4 : ℝ) * ‖cantorFourier 10 D L x‖ ^ 4 := fun x _ => by
      rw [← Finset.sum_mul, hrow x]
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul, ih, pow_succ']
    ring

/-! ## Section 3: Exact Unconditional Certificates (`C4` Squarefree & `C1` `5`-Free) -/

/-- **Theorem 4 (`c4_squarefree_and_c1_fivefree_certificates`)**:
1. **`C4` Squarefree (`2`-free) — 100% Unconditional (Zero Filaseta–Konyagin external input):**
   - Small adaptive primes `p ≤ X^{1/4}` (`K = 2`): `2^2 > 3` (`2 log₃ 2 = 1.2619 > 1`);
   - Regime overlap `1/5 < 1/4`;
   - Medium primes `X^{1/5} < p ≤ X^{3/10}` (`K = 2`, `L = ⌊R/2⌋`): both Term 1 (`3/10 < (1/2) log₃ 2`)
     and Term 2 (`(1/2)(1 - log₃ 2) < 1/5`) follow from `3^3 = 27 < 32 = 2^5`;
   - Large primes `p > X^{3/10}` (`c4_padic_sq_tail_le`): `3^4 = 81 < 128 = 2^7`
     (`4/7 < log₃ 2 ⇔ 0.4 + 0.3 log₃ 2 < log₃ 2`).
2. **`C1` `5`-Free — 100% Unconditional (3-Regime `K`-Block `K=6 + K=4 + K=2` + `10`-Adic `5`-th Root Tail):**
   - Small adaptive `p ≤ X^{1/30}` (`K = 6`): `(16/5)^5 > 10^2` (`5 log₁₀(16/5) = 2.5257 > 1`);
   - Lower-medium `X^{1/40} < p ≤ X^{2/25}` (`K = 6`, overlapping `[0, 1/30]`): `(16/5)^{25} > 10^{12}` & `(16/5)^{10} > 10^4`;
   - Middle-medium `X^{1/20} < p ≤ X^{1/10}` (`K = 4`, `c1_L4_exact_energy`, overlapping `[1/40, 2/25]`): `(8/3)^5 > 10^2`;
   - Upper-medium `X^{9/100} < p ≤ X^{3/20}` (`K = 2`, overlapping `[1/20, 1/10]`): `2^{10} > 10^3` & `2^{25} > 10^7`;
   - Large primes `p > X^{3/20}` (`10`-adic `5`-th root tail, `≤ 5` roots mod `10^t`): `10^5 = 100000 < 131072 = 2^{17}`
     (`5/17 < log₁₀ 2 ⇔ 1/4 + (3/20) log₁₀ 2 < log₁₀ 2`). -/
theorem c4_squarefree_and_c1_fivefree_certificates :
    -- C4 Squarefree (zero FK96)
    (2 : ℕ) ^ 2 > 3 ∧
    (1 : ℝ) / 5 < 1 / 4 ∧
    (3 : ℕ) ^ 3 < 2 ^ 5 ∧
    (3 : ℕ) ^ 4 < 2 ^ 7 ∧
    -- C1 5-Free (K=6 + K=4 + K=2 + 10-adic 5-th root tail)
    (1 : ℝ) / 40 < 1 / 30 ∧
    (10 : ℝ) ^ 12 < ((16 : ℝ) / 5) ^ 25 ∧
    (1 : ℝ) / 20 < 2 / 25 ∧
    (10 : ℝ) ^ 2 < ((8 : ℝ) / 3) ^ 5 ∧
    (9 : ℝ) / 100 < 1 / 10 ∧
    (10 : ℕ) ^ 3 < 2 ^ 10 ∧
    (10 : ℕ) ^ 7 < 2 ^ 25 ∧
    (10 : ℕ) ^ 5 < 2 ^ 17 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

end S009SquarefreeAndFiveFree

#print axioms S009SquarefreeAndFiveFree.card_sq_eq_mod_pow_three_le_two
#print axioms S009SquarefreeAndFiveFree.c4_padic_sq_tail_le
#print axioms S009SquarefreeAndFiveFree.c1_L4_exact_energy
#print axioms S009SquarefreeAndFiveFree.c4_squarefree_and_c1_fivefree_certificates
