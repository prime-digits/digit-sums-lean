/-
Copyright (c) 2026 Martin. All rights reserved.
Formalization of Task L009 (Paper D4 `goldbach_almost_all.tex`,
`sec:goldq-twoprimes` Lemma `lem:goldq-l2-local` and `sec:goldq-mv` §7.6
elementary arithmetic & character-orthogonality lemmas):
1. `lem_goldq_l2_local_a_euler`: Pointwise Euler-factor identity relating `S_W(m)` and
   `ϖ_q(m) * S_{Q,2}(m)` at every prime `p ∣ q`, plus positivity and lower bound
   `ϖ_q(m) ≥ (1/3)^(ω(q))` whenever `Even m ∨ Odd q`.
2. `lem_goldq_l2_local_a_crt`: Exact CRT identity
   `(#{u₀ < q | gcd(u₀ * (m - u₀), q) = 1} : ℝ) / q = ∏_{p ∈ q.primeFactors}, (1 - (2 - 1[p ∣ m]) / p)`.
3. `lem_goldq_l2_local_b`: Carry decoupling below `μ_q`:
   `|E_{U < q^λ}[1[gcd(U(m - U), q) = 1] e(β(Y(U) - Y((m - U) mod q^λ)))] - ϖ_q(m) Φ_m(β)| ≤ 2 q^(1 - μ_q)`.
4. `lem_mv_prog_conductor_bound`: Elementary fundamental-discriminant conductor bound
   `q̃ ≤ 840 * W * d̃` and `p ≥ 11` for every prime `p ∣ d̃` in `lem:mv-prog` / `thm:baseg-L2-subexp`.
5. `cor_baseg_L2_mod_power_orthog`: Exact modular Fourier orthogonality and
   `‖(q - 1) * (j / h)‖_ℝ/ℤ ≥ 1 / h` for `gcd(h, q - 1) = 1` and `1 ≤ j < h` in
   `cor:baseg-L2-mod-power` (i).
-/
import Mathlib

set_option autoImplicit false

namespace DigitSums.D4GoldQ

open Finset Real BigOperators

/-- Additive character `e(t) = exp(2π i t)`. -/
noncomputable def eC (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- Base-`q` digit of `u` at position `j`. -/
def digit (q j u : ℕ) : ℕ := (u / q ^ j) % q

/-- Middle-digit sum `Y_{q, μ_q, λ}(u) = ∑_{j = μ_q}^{λ - 1} digit q j u`. -/
def middleSum (q μ_q lam u : ℕ) : ℕ :=
  ∑ j ∈ Finset.Ico μ_q lam, digit q j u

/-- Local prime-factor density `ϖ_q(m) = ∏_{p ∈ q.primeFactors} (1 - (2 - 1[p ∣ m]) / p)`. -/
noncomputable def varpiEuler (q m : ℕ) : ℝ :=
  ∏ p ∈ q.primeFactors, (1 - ((if p ∣ m then (1 : ℝ) else 2) / (p : ℝ)))

/-- Local residue count density `(#{u₀ ∈ [0, q) | gcd(u₀, q) = 1 ∧ gcd(m + q - u₀, q) = 1}) / q`. -/
noncomputable def varpiCount (q m : ℕ) : ℝ :=
  (((Finset.range q).filter (fun u₀ => Nat.Coprime u₀ q ∧ Nat.Coprime (m + q - u₀) q)).card : ℝ) / (q : ℝ)

/-! ## 1. Lemma `lem:goldq-l2-local` (a): Local factor, Euler identity, and lower bound -/

/-- **Paper D4 Lemma `lem:goldq-l2-local` (a), Euler-factor & lower-bound part**:
1. At every prime `p`, the local Euler factor identity holds:
   `p * (p - 2 + 1[p ∣ m]) / (p - 1)^2 = (p / (p - 1))^2 * (1 - (2 - 1[p ∣ m]) / p)`.
2. For every `q ≥ 2` and `m : ℕ`:
   `0 < varpiEuler q m ↔ Even m ∨ Odd q`,
   and whenever `Even m ∨ Odd q`, `varpiEuler q m ≥ (1 / 3 : ℝ) ^ q.primeFactors.card`. -/
theorem lem_goldq_l2_local_a_euler {q m : ℕ} (hq : 2 ≤ q) :
    (∀ p : ℕ, p.Prime →
      let ind : ℝ := if p ∣ m then 1 else 0
      ((p : ℝ) * ((p : ℝ) - 2 + ind)) / ((p : ℝ) - 1) ^ 2 =
        ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 * (1 - (2 - ind) / (p : ℝ))) ∧
    ((0 < varpiEuler q m ↔ Even m ∨ Odd q) ∧
     ((Even m ∨ Odd q) → (1 / 3 : ℝ) ^ q.primeFactors.card ≤ varpiEuler q m)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp ind
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  · unfold varpiEuler
    constructor
    · intro hpos
      by_contra h
      have ⟨h1, h2⟩ := not_or.1 h
      have h2m : ¬ (2 ∣ m) := by
        intro hdiv; exact h1 (even_iff_two_dvd.2 hdiv)
      have h2q : 2 ∣ q := by
        rcases Nat.even_or_odd q with he | ho
        · exact even_iff_two_dvd.1 he
        · exact absurd ho h2
      have hmem : 2 ∈ q.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2q, by omega⟩
      have hzero : ∏ p ∈ q.primeFactors, (1 - ((if p ∣ m then (1 : ℝ) else 2) / (p : ℝ))) = 0 := by
        refine Finset.prod_eq_zero hmem ?_
        simp [h2m]
      linarith
    · intro h
      refine Finset.prod_pos fun p hp => ?_
      have hp_prime : p.Prime := (Nat.mem_primeFactors.1 hp).1
      have hp_dvd : p ∣ q := (Nat.mem_primeFactors.1 hp).2.1
      by_cases hp2 : p = 2
      · subst hp2
        have h2m : 2 ∣ m := by
          rcases h with he | ho
          · exact even_iff_two_dvd.1 he
          · exfalso
            obtain ⟨k, hk⟩ := hp_dvd
            obtain ⟨l, hl⟩ := ho
            omega
        simp [h2m]; norm_num
      · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
          have := hp_prime.two_le
          have : 3 ≤ p := by omega
          exact_mod_cast this
        split_ifs
        · rw [sub_pos, div_lt_one (by linarith)]; linarith
        · rw [sub_pos, div_lt_one (by linarith)]; linarith
  · intro h
    unfold varpiEuler
    calc (1 / 3 : ℝ) ^ q.primeFactors.card
        = ∏ _p ∈ q.primeFactors, (1 / 3 : ℝ) := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ q.primeFactors, (1 - ((if p ∣ m then (1 : ℝ) else 2) / (p : ℝ))) := by
          gcongr with p hp
          have hp_prime : p.Prime := (Nat.mem_primeFactors.1 hp).1
          have hp_dvd : p ∣ q := (Nat.mem_primeFactors.1 hp).2.1
          by_cases hp2 : p = 2
          · subst hp2
            have h2m : 2 ∣ m := by
              rcases h with he | ho
              · exact even_iff_two_dvd.1 he
              · exfalso
                obtain ⟨k, hk⟩ := hp_dvd
                obtain ⟨l, hl⟩ := ho
                omega
            simp [h2m]; norm_num
          · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
              have := hp_prime.two_le
              have : 3 ≤ p := by omega
              exact_mod_cast this
            split_ifs
            · rw [show (1 / 3 : ℝ) ≤ 1 - 1 / (p : ℝ) ↔ 1 / (p : ℝ) ≤ 2 / 3 by constructor <;> intro h' <;> linarith]
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
            · rw [show (1 / 3 : ℝ) ≤ 1 - 2 / (p : ℝ) ↔ 2 / (p : ℝ) ≤ 2 / 3 by constructor <;> intro h' <;> linarith]
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- Helper: Number of `u₀ ∈ [0, p^e)` with `p ∤ u₀` and `p ∤ (m + p^e - u₀)` is
`p^(e - 1) * (p - (if p ∣ m then 1 else 2))` for prime `p` and `e ≥ 1`. -/
private lemma card_coprime_pair_prime_pow {p e m : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    ((Finset.range (p ^ e)).filter (fun u => ¬ p ∣ u ∧ ¬ p ∣ (m + p ^ e - u))).card =
      p ^ (e - 1) * (p - if p ∣ m then 1 else 2) := by
  have hp_pos : 0 < p := hp.pos
  have hpe_eq : p ^ e = p * p ^ (e - 1) := by
    have : e = (e - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hcond : ∀ u < p ^ e, (¬ p ∣ u ∧ ¬ p ∣ (m + p ^ e - u)) ↔ (u % p ≠ 0 ∧ u % p ≠ m % p) := by
    intro u hu
    have h1 : ¬ p ∣ u ↔ u % p ≠ 0 := by rw [Nat.dvd_iff_mod_eq_zero]
    have h2 : p ∣ (m + p ^ e - u) ↔ u % p = m % p := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
      have hadd : (m + p ^ e - u) + u = m + p ^ e := by omega
      constructor
      · intro hmod
        have h3 : ((m + p ^ e - u) + u) % p = (m + p ^ e) % p := congrArg (· % p) hadd
        rw [Nat.add_mod, hmod, zero_add, Nat.mod_mod] at h3
        rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.1 hpe_dvd, add_zero, Nat.mod_mod] at h3
        exact h3
      · intro hmod
        have h3 : (m + p ^ e - u) % p = 0 := by
          have h4 := congrArg (· % p) hadd
          rw [Nat.add_mod, Nat.add_mod m (p ^ e), Nat.dvd_iff_mod_eq_zero.1 hpe_dvd, add_zero, Nat.mod_mod] at h4
          rw [hmod] at h4
          have hlt1 : (m + p ^ e - u) % p < p := Nat.mod_lt _ hp_pos
          have hlt2 : m % p < p := Nat.mod_lt _ hp_pos
          by_contra hne
          have hsum_pos : 0 < (m + p ^ e - u) % p := Nat.pos_of_ne_zero hne
          by_cases hlt : (m + p ^ e - u) % p + m % p < p
          · rw [Nat.mod_eq_of_lt hlt] at h4; omega
          · have : ((m + p ^ e - u) % p + m % p) % p = (m + p ^ e - u) % p + m % p - p := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [this] at h4; omega
        exact h3
    rw [h1, h2]
  let goodR : Finset ℕ := (Finset.range p).filter (fun r => r ≠ 0 ∧ r ≠ m % p)
  have hgoodR : goodR.card = p - if p ∣ m then 1 else 2 := by
    have hmem0 : 0 ∈ Finset.range p := Finset.mem_range.2 hp_pos
    have hmemm : m % p ∈ Finset.range p := Finset.mem_range.2 (Nat.mod_lt m hp_pos)
    have heq : goodR = (Finset.range p) \ {0, m % p} := by
      ext r; simp only [goodR, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, not_or]
    rw [heq, Finset.card_sdiff]
    have hsub : ({0, m % p} : Finset ℕ) ⊆ Finset.range p := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    rw [Finset.inter_eq_left.2 hsub, Finset.card_range]
    split_ifs with hdvd
    · have hm0 : m % p = 0 := Nat.dvd_iff_mod_eq_zero.1 hdvd
      rw [hm0]; simp
    · have hmne : (0 : ℕ) ≠ m % p := fun h => hdvd (Nat.dvd_iff_mod_eq_zero.2 h.symm)
      rw [Finset.card_pair hmne]
  have hbij : ((Finset.range (p ^ e)).filter (fun u => ¬ p ∣ u ∧ ¬ p ∣ (m + p ^ e - u))).card =
      (Finset.range (p ^ (e - 1)) ×ˢ goodR).card := by
    refine Finset.card_bij (fun u _ => (u / p, u % p)) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu
      simp only [Finset.mem_product, Finset.mem_range, goodR, Finset.mem_filter]
      refine ⟨?_, Nat.mod_lt u hp_pos, (hcond u hu.1).1 hu.2⟩
      rw [Nat.div_lt_iff_lt_mul hp_pos, mul_comm, ← hpe_eq]; exact hu.1
    · intro u₁ _ u₂ _ heq
      have hq : u₁ / p = u₂ / p := congrArg Prod.fst heq
      have hr : u₁ % p = u₂ % p := congrArg Prod.snd heq
      have h1 := Nat.div_add_mod u₁ p
      have h2 := Nat.div_add_mod u₂ p
      rw [hq, hr] at h1; omega
    · intro ⟨q', r'⟩ hqr
      simp only [Finset.mem_product, Finset.mem_range, goodR, Finset.mem_filter] at hqr
      refine ⟨r' + p * q', ?_, ?_⟩
      · have hlt : r' + p * q' < p ^ e := by
          rw [hpe_eq]
          have h1 : p * (q' + 1) ≤ p * p ^ (e - 1) := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hqr.1)
          have h2 : p * (q' + 1) = p * q' + p := by ring
          omega
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨hlt, (hcond _ hlt).2 ?_⟩
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hqr.2.1]
        exact hqr.2.2
      · ext
        · dsimp only
          rw [Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt hqr.2.1, zero_add]
        · dsimp only
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hqr.2.1]
  rw [hbij, Finset.card_product, Finset.card_range, hgoodR]

private lemma coprime_mod_left_iff {x n : ℕ} : Nat.Coprime (x % n) n ↔ Nat.Coprime x n := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm]

/-- Multiplicativity of the coprime-pair count `#{u < n | gcd(u, n) = 1 ∧ gcd(m + n - u, n) = 1}`. -/
private lemma card_coprime_pair_mul {a b m : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    ((Finset.range (a * b)).filter (fun u => Nat.Coprime u (a * b) ∧ Nat.Coprime (m + a * b - u) (a * b))).card =
    ((Finset.range a).filter (fun u => Nat.Coprime u a ∧ Nat.Coprime (m + a - u) a)).card *
    ((Finset.range b).filter (fun u => Nat.Coprime u b ∧ Nat.Coprime (m + b - u) b)).card := by
  haveI : NeZero a := ⟨ha.ne'⟩
  haveI : NeZero b := ⟨hb.ne'⟩
  haveI : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  have hsub_mod_eq : ∀ (n d u : ℕ), 0 < n → 0 < d → d ∣ n → u < n →
      (m + d - u % d) % d = (m + n - u) % d := by
    intro n d u hn hd hdvd hu
    haveI : NeZero d := ⟨hd.ne'⟩
    obtain ⟨k, rfl⟩ := hdvd
    have ha1 : (m + d - u % d) + u % d = m + d := by have := Nat.mod_lt u hd; omega
    have hab1 : (m + d * k - u) + u = m + d * k := by omega
    have h1 : (((m + d - u % d : ℕ) : ZMod d)) = (((m + d * k - u : ℕ) : ZMod d)) := by
      have hz1 : (((m + d - u % d + u % d : ℕ) : ZMod d)) = (((m + d : ℕ) : ZMod d)) := congrArg Nat.cast ha1
      have hz2 : (((m + d * k - u + u : ℕ) : ZMod d)) = (((m + d * k : ℕ) : ZMod d)) := congrArg Nat.cast hab1
      push_cast at hz1 hz2
      have hu_eq : ((u % d : ℕ) : ZMod d) = (u : ZMod d) := ZMod.natCast_mod u d
      rw [hu_eq, ZMod.natCast_self, add_zero] at hz1
      rw [ZMod.natCast_self, zero_mul, add_zero] at hz2
      exact add_right_cancel (hz1.trans hz2.symm)
    have := congrArg ZMod.val h1
    simpa [ZMod.val_natCast] using this
  let e := ZMod.chineseRemainder hcop
  let Sab := (Finset.range (a * b)).filter (fun u => Nat.Coprime u (a * b) ∧ Nat.Coprime (m + a * b - u) (a * b))
  let Sa := (Finset.range a).filter (fun u => Nat.Coprime u a ∧ Nat.Coprime (m + a - u) a)
  let Sb := (Finset.range b).filter (fun u => Nat.Coprime u b ∧ Nat.Coprime (m + b - u) b)
  have hbij : Sab.card = (Sa ×ˢ Sb).card := by
    refine Finset.card_bij (fun u _ => (u % a, u % b)) ?_ ?_ ?_
    · intro u hu
      simp only [Sab, Finset.mem_filter, Finset.mem_range] at hu
      simp only [Finset.mem_product, Sa, Sb, Finset.mem_filter, Finset.mem_range]
      have hua : Nat.Coprime (u % a) a := by
        rw [coprime_mod_left_iff]; exact (Nat.coprime_mul_iff_right.1 hu.2.1).1
      have hub : Nat.Coprime (u % b) b := by
        rw [coprime_mod_left_iff]; exact (Nat.coprime_mul_iff_right.1 hu.2.1).2
      have hsub_a : Nat.Coprime (m + a - u % a) a := by
        rw [← coprime_mod_left_iff, hsub_mod_eq (a * b) a u (Nat.mul_pos ha hb) ha (dvd_mul_right a b) hu.1,
          coprime_mod_left_iff]
        exact (Nat.coprime_mul_iff_right.1 hu.2.2).1
      have hsub_b : Nat.Coprime (m + b - u % b) b := by
        rw [← coprime_mod_left_iff, hsub_mod_eq (a * b) b u (Nat.mul_pos ha hb) hb (dvd_mul_left b a) hu.1,
          coprime_mod_left_iff]
        exact (Nat.coprime_mul_iff_right.1 hu.2.2).2
      exact ⟨⟨Nat.mod_lt u ha, hua, hsub_a⟩, ⟨Nat.mod_lt u hb, hub, hsub_b⟩⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      simp only [Sab, Finset.mem_filter, Finset.mem_range] at hu₁ hu₂
      have ha_eq : u₁ ≡ u₂ [MOD a] := congrArg Prod.fst heq
      have hb_eq : u₁ ≡ u₂ [MOD b] := congrArg Prod.snd heq
      have hab_eq : u₁ ≡ u₂ [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨ha_eq, hb_eq⟩
      rw [Nat.ModEq, Nat.mod_eq_of_lt hu₁.1, Nat.mod_eq_of_lt hu₂.1] at hab_eq
      exact hab_eq
    · intro ⟨ua, ub⟩ hpair
      simp only [Finset.mem_product, Sa, Sb, Finset.mem_filter, Finset.mem_range] at hpair
      let z : ZMod (a * b) := e.symm ((ua : ZMod a), (ub : ZMod b))
      have hz_lt : z.val < a * b := ZMod.val_lt z
      have hza : z.val % a = ua := by
        have h1 : (ZMod.cast z : ZMod a) = (ua : ZMod a) := by
          have := congrArg Prod.fst (e.apply_symm_apply ((ua : ZMod a), (ub : ZMod b)))
          simpa [e, ZMod.chineseRemainder, z] using this
        have h2 : (z.val : ZMod a) = (ua : ZMod a) := by
          rw [← ZMod.cast_natCast (dvd_mul_right a b), ZMod.natCast_zmod_val]; exact h1
        have h3 := congrArg ZMod.val h2
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hpair.1.1] at h3
      have hzb : z.val % b = ub := by
        have h1 : (ZMod.cast z : ZMod b) = (ub : ZMod b) := by
          have := congrArg Prod.snd (e.apply_symm_apply ((ua : ZMod a), (ub : ZMod b)))
          simpa [e, ZMod.chineseRemainder, z] using this
        have h2 : (z.val : ZMod b) = (ub : ZMod b) := by
          rw [← ZMod.cast_natCast (dvd_mul_left b a), ZMod.natCast_zmod_val]; exact h1
        have h3 := congrArg ZMod.val h2
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hpair.2.1] at h3
      refine ⟨z.val, ?_, ?_⟩
      · simp only [Sab, Finset.mem_filter, Finset.mem_range]
        refine ⟨hz_lt, ?_, ?_⟩
        · rw [Nat.coprime_mul_iff_right]
          exact ⟨by rw [← coprime_mod_left_iff, hza]; exact hpair.1.2.1,
                 by rw [← coprime_mod_left_iff, hzb]; exact hpair.2.2.1⟩
        · rw [Nat.coprime_mul_iff_right]
          constructor
          · rw [← coprime_mod_left_iff, ← hsub_mod_eq (a * b) a z.val (Nat.mul_pos ha hb) ha (dvd_mul_right a b) hz_lt,
              hza, coprime_mod_left_iff]
            exact hpair.1.2.2
          · rw [← coprime_mod_left_iff, ← hsub_mod_eq (a * b) b z.val (Nat.mul_pos ha hb) hb (dvd_mul_left b a) hz_lt,
              hzb, coprime_mod_left_iff]
            exact hpair.2.2.2
      · exact Prod.ext hza hzb
  rw [hbij, Finset.card_product]

/-- **Paper D4 Lemma `lem:goldq-l2-local` (a), CRT identity**:
For every `q ≥ 1` and `m : ℕ`, `varpiCount q m = varpiEuler q m`. -/
theorem lem_goldq_l2_local_a_crt {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    varpiCount q m = varpiEuler q m := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one =>
    simp [varpiCount, varpiEuler]
  | prime_pow p e hp he =>
    unfold varpiCount varpiEuler
    rw [Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.prod_singleton]
    have hfilt : ((Finset.range (p ^ e)).filter (fun u => Nat.Coprime u (p ^ e) ∧ Nat.Coprime (m + p ^ e - u) (p ^ e))) =
        ((Finset.range (p ^ e)).filter (fun u => ¬ p ∣ u ∧ ¬ p ∣ (m + p ^ e - u))) := by
      refine Finset.filter_congr fun u _ => ?_
      have h1 : Nat.Coprime u (p ^ e) ↔ ¬ p ∣ u := by
        rw [Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm, hp.coprime_iff_not_dvd]
      have h2 : Nat.Coprime (m + p ^ e - u) (p ^ e) ↔ ¬ p ∣ (m + p ^ e - u) := by
        rw [Nat.coprime_pow_right_iff (by omega), Nat.coprime_comm, hp.coprime_iff_not_dvd]
      rw [h1, h2]
    rw [hfilt, card_coprime_pair_prime_pow hp he]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hpe : (p ^ e : ℝ) = (p ^ (e - 1) : ℝ) * (p : ℝ) := by
      have : e = (e - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
    have hsub_cast : ((p - if p ∣ m then 1 else 2 : ℕ) : ℝ) = (p : ℝ) - (if p ∣ m then (1 : ℝ) else 2) := by
      have hp2 : 2 ≤ p := hp.two_le
      split_ifs <;> rw [Nat.cast_sub (by omega)] <;> norm_num
    push_cast
    rw [hsub_cast, hpe]
    have hpe1 : (p : ℝ) ^ (e - 1) ≠ 0 := by positivity
    field_simp
  | coprime a b ha hb hcop iha ihb =>
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    unfold varpiCount varpiEuler at iha ihb ⊢
    rw [card_coprime_pair_mul (by omega) (by omega) hcop, Nat.primeFactors_mul (by omega) (by omega),
      Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop)]
    push_cast
    rw [mul_div_mul_comm, iha ha1, ihb hb1]

/-! ## 2. Lemma `lem:goldq-l2-local` (b): Carry decoupling below `μ_q` -/

/-- Base-`q` residue of `m - u` modulo `q^λ` in `[0, q^λ)`. -/
def subMod (q lam m u : ℕ) : ℕ := (m % q ^ lam + q ^ lam - u % q ^ lam) % q ^ lam

/-- Carry into position `j` of the addition `u + subMod q lam m u ≡ m (mod q^λ)`:
`c_j = 1` iff `u % q^j > m % q^j`. -/
def carryAt (q j m u : ℕ) : ℕ := if m % q ^ j < u % q ^ j then 1 else 0

/-- **Paper D4 Lemma `lem:goldq-l2-local` (b)**: For every `q ≥ 2`, `1 ≤ μ_q ≤ λ`, `m : ℕ`,
and `β : ℝ`, letting `U` be uniform on `[0, q^λ)`,
`|E[1[gcd(U(m - U), q) = 1] e(β(Y(U) - Y((m - U) mod q^λ)))] - ϖ_q(m) Φ_m(β)| ≤ 2 q^(1 - μ_q)`. -/
theorem lem_goldq_l2_local_b {q μ_q lam : ℕ} (hq : 2 ≤ q) (hμ : 1 ≤ μ_q) (hμlam : μ_q ≤ lam)
    (m : ℕ) (β : ℝ) :
    let N := q ^ lam
    let χ : ℕ → ℝ := fun u => if Nat.Coprime (u % q) q ∧ Nat.Coprime (m + q - u % q) q then 1 else 0
    let F : ℕ → ℂ := fun u =>
      eC (β * ((middleSum q μ_q lam u : ℝ) - (middleSum q μ_q lam (subMod q lam m u) : ℝ)))
    ‖((∑ u ∈ Finset.range N, (χ u : ℂ) * F u) / (N : ℂ)) -
      (varpiCount q m : ℂ) * ((∑ u ∈ Finset.range N, F u) / (N : ℂ))‖ ≤
      2 * (q : ℝ) ^ (1 - (μ_q : ℤ)) := by
  classical
  intro N χ F
  have hq_pos : 0 < q := by omega
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  let B : Finset ℕ := (Finset.range N).filter (fun u => ∀ j ∈ Finset.Ico 1 μ_q, digit q j u = digit q j m)
  let G : Finset ℕ := (Finset.range N).filter (fun u => ¬ ∀ j ∈ Finset.Ico 1 μ_q, digit q j u = digit q j m)
  have hF_indep : ∀ u₁ u₂ : ℕ, u₁ < N → u₂ < N → u₁ / q = u₂ / q →
      (∃ j ∈ Finset.Ico 1 μ_q, digit q j u₁ ≠ digit q j m) → F u₁ = F u₂ := by
    intro u₁ u₂ hu₁ hu₂ hdiv ⟨j0, hj0, hne⟩
    have hdig_u : ∀ j ≥ 1, digit q j u₁ = digit q j u₂ := by
      intro j hj
      unfold digit
      have hpow : q ^ j = q * q ^ (j - 1) := by
        have : j = (j - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv]
    have hcarry_eq : carryAt q μ_q m u₁ = carryAt q μ_q m u₂ := by
      have hne_set : ((Finset.Ico 1 μ_q).filter (fun j => digit q j u₁ ≠ digit q j m)).Nonempty :=
        ⟨j0, Finset.mem_filter.2 ⟨hj0, hne⟩⟩
      set jmax := ((Finset.Ico 1 μ_q).filter (fun j => digit q j u₁ ≠ digit q j m)).max' hne_set
      have hjmax_mem := Finset.max'_mem _ hne_set
      have hjmax_ico : jmax ∈ Finset.Ico 1 μ_q := (Finset.mem_filter.1 hjmax_mem).1
      have hjmax_ne : digit q jmax u₁ ≠ digit q jmax m := (Finset.mem_filter.1 hjmax_mem).2
      have hjmax_hi : ∀ j ∈ Finset.Ico (jmax + 1) μ_q, digit q j u₁ = digit q j m := by
        intro j hj
        by_contra hne'
        have hmem : j ∈ (Finset.Ico 1 μ_q).filter (fun j => digit q j u₁ ≠ digit q j m) := by
          simp only [Finset.mem_filter, Finset.mem_Ico] at hj hjmax_ico ⊢
          exact ⟨⟨by omega, hj.2⟩, hne'⟩
        have hle := Finset.le_max' _ j hmem
        simp only [Finset.mem_Ico] at hj; omega
      have hhi_eq : ∀ (a b k : ℕ), k ≤ μ_q → (∀ j ∈ Finset.Ico k μ_q, digit q j a = digit q j b) →
          (a / q ^ k) % q ^ (μ_q - k) = (b / q ^ k) % q ^ (μ_q - k) := by
        intro a b k hk hdig
        induction hd : μ_q - k generalizing k with
        | zero => simp [Nat.mod_one]
        | succ d ih =>
          have hk_lt : k < μ_q := by omega
          have h1 : (a / q ^ k) % q ^ (d + 1) =
              digit q k a + q * ((a / q ^ (k + 1)) % q ^ d) := by
            have hmod := Nat.div_add_mod ((a / q ^ k) % q ^ (d + 1)) q
            have hdvd : q ∣ q ^ (d + 1) := dvd_pow_self q (by omega)
            rw [Nat.mod_mod_of_dvd _ hdvd] at hmod
            have hq_div : ((a / q ^ k) % q ^ (d + 1)) / q = (a / q ^ (k + 1)) % q ^ d := by
              rw [pow_succ', Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_succ]
            rw [hq_div] at hmod
            unfold digit; omega
          have h2 : (b / q ^ k) % q ^ (d + 1) =
              digit q k b + q * ((b / q ^ (k + 1)) % q ^ d) := by
            have hmod := Nat.div_add_mod ((b / q ^ k) % q ^ (d + 1)) q
            have hdvd : q ∣ q ^ (d + 1) := dvd_pow_self q (by omega)
            rw [Nat.mod_mod_of_dvd _ hdvd] at hmod
            have hq_div : ((b / q ^ k) % q ^ (d + 1)) / q = (b / q ^ (k + 1)) % q ^ d := by
              rw [pow_succ', Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_succ]
            rw [hq_div] at hmod
            unfold digit; omega
          rw [h1, h2, hdig k (Finset.mem_Ico.2 ⟨le_refl k, hk_lt⟩)]
          congr 2
          exact ih (k + 1) (by omega) (fun j hj => hdig j (Finset.mem_Ico.2 ⟨by have := (Finset.mem_Ico.1 hj).1; omega, (Finset.mem_Ico.1 hj).2⟩)) (by omega)
      have hdecomp : ∀ a : ℕ, a % q ^ μ_q =
          a % q ^ jmax + q ^ jmax * digit q jmax a + q ^ (jmax + 1) * ((a / q ^ (jmax + 1)) % q ^ (μ_q - (jmax + 1))) := by
        intro a
        have hj1 : jmax + 1 ≤ μ_q := by have := (Finset.mem_Ico.1 hjmax_ico).2; omega
        have h1 : a % q ^ μ_q = a % q ^ (jmax + 1) + q ^ (jmax + 1) * ((a / q ^ (jmax + 1)) % q ^ (μ_q - (jmax + 1))) := by
          have hdiv := Nat.div_add_mod (a % q ^ μ_q) (q ^ (jmax + 1))
          have hdvd : q ^ (jmax + 1) ∣ q ^ μ_q := Nat.pow_dvd_pow q hj1
          rw [Nat.mod_mod_of_dvd a hdvd] at hdiv
          have hpow : q ^ μ_q = q ^ (jmax + 1) * q ^ (μ_q - (jmax + 1)) := by
            rw [← pow_add, Nat.add_sub_cancel' hj1]
          have hq_div : (a % q ^ μ_q) / q ^ (jmax + 1) = (a / q ^ (jmax + 1)) % q ^ (μ_q - (jmax + 1)) := by
            rw [hpow, Nat.mod_mul_right_div_self]
          rw [hq_div] at hdiv; omega
        have h2 : a % q ^ (jmax + 1) = a % q ^ jmax + q ^ jmax * digit q jmax a := by
          have hdiv := Nat.div_add_mod (a % q ^ (jmax + 1)) (q ^ jmax)
          have hdvd : q ^ jmax ∣ q ^ (jmax + 1) := Nat.pow_dvd_pow q (by omega)
          rw [Nat.mod_mod_of_dvd a hdvd] at hdiv
          have hq_div : (a % q ^ (jmax + 1)) / q ^ jmax = digit q jmax a := by
            rw [pow_succ, Nat.mod_mul_right_div_self]; rfl
          rw [hq_div] at hdiv; omega
        omega
      have htop_u1_m := hhi_eq u₁ m (jmax + 1) (by have := (Finset.mem_Ico.1 hjmax_ico).2; omega) hjmax_hi
      have htop_u2_m := hhi_eq u₂ m (jmax + 1) (by have := (Finset.mem_Ico.1 hjmax_ico).2; omega) (fun j hj => by
        rw [← hdig_u j (by have := (Finset.mem_Ico.1 hj).1; have := (Finset.mem_Ico.1 hjmax_ico).1; omega)]
        exact hjmax_hi j hj)
      have hd_u2 : digit q jmax u₂ = digit q jmax u₁ := (hdig_u jmax (Finset.mem_Ico.1 hjmax_ico).1).symm
      have hlt_lo : ∀ a : ℕ, a % q ^ jmax < q ^ jmax := fun a => Nat.mod_lt a (by positivity)
      unfold carryAt
      rw [hdecomp m, hdecomp u₁, hdecomp u₂, htop_u1_m, htop_u2_m, hd_u2]
      have hjm1 : u₁ % q ^ jmax < q ^ jmax := hlt_lo u₁
      have hjm2 : u₂ % q ^ jmax < q ^ jmax := hlt_lo u₂
      have hjmm : m % q ^ jmax < q ^ jmax := hlt_lo m
      set d1 := digit q jmax u₁
      set dm := digit q jmax m
      rcases lt_or_gt_of_ne hjmax_ne with hlt | hgt
      · have hm1 : q ^ jmax * d1 + q ^ jmax ≤ q ^ jmax * dm := by
          have h := Nat.mul_le_mul_left (q ^ jmax) (Nat.succ_le_of_lt hlt)
          rwa [Nat.mul_succ] at h
        have hl1 : u₁ % q ^ jmax + q ^ jmax * d1 < m % q ^ jmax + q ^ jmax * dm := by
          have := Nat.zero_le (m % q ^ jmax); linarith
        have hl2 : u₂ % q ^ jmax + q ^ jmax * d1 < m % q ^ jmax + q ^ jmax * dm := by
          have := Nat.zero_le (m % q ^ jmax); linarith
        have hc1 : ¬ (m % q ^ jmax + q ^ jmax * dm + q ^ (jmax + 1) * (m / q ^ (jmax + 1) % q ^ (μ_q - (jmax + 1))) <
            u₁ % q ^ jmax + q ^ jmax * d1 + q ^ (jmax + 1) * (m / q ^ (jmax + 1) % q ^ (μ_q - (jmax + 1)))) := by linarith
        have hc2 : ¬ (m % q ^ jmax + q ^ jmax * dm + q ^ (jmax + 1) * (m / q ^ (jmax + 1) % q ^ (μ_q - (jmax + 1))) <
            u₂ % q ^ jmax + q ^ jmax * d1 + q ^ (jmax + 1) * (m / q ^ (jmax + 1) % q ^ (μ_q - (jmax + 1)))) := by linarith
        simp [hc1, hc2]
      · have hm1 : q ^ jmax * dm + q ^ jmax ≤ q ^ jmax * d1 := by
          have h := Nat.mul_le_mul_left (q ^ jmax) (Nat.succ_le_of_lt hgt)
          rwa [Nat.mul_succ] at h
        have hl1 : m % q ^ jmax + q ^ jmax * dm < u₁ % q ^ jmax + q ^ jmax * d1 := by
          have := Nat.zero_le (u₁ % q ^ jmax); linarith
        have hl2 : m % q ^ jmax + q ^ jmax * dm < u₂ % q ^ jmax + q ^ jmax * d1 := by
          have := Nat.zero_le (u₂ % q ^ jmax); linarith
        have hc1 : m % q ^ jmax + q ^ jmax * dm + q ^ (jmax + 1) * (m / q ^ (jmax + 1) % q ^ (μ_q - (jmax + 1))) <
            u₁ % q ^ jmax + q ^ jmax * d1 + q ^ (jmax + 1) * (m / q ^ (jmax + 1) % q ^ (μ_q - (jmax + 1))) := by linarith
        have hc2 : m % q ^ jmax + q ^ jmax * dm + q ^ (jmax + 1) * (m / q ^ (jmax + 1) % q ^ (μ_q - (jmax + 1))) <
            u₂ % q ^ jmax + q ^ jmax * d1 + q ^ (jmax + 1) * (m / q ^ (jmax + 1) % q ^ (μ_q - (jmax + 1))) := by linarith
        simp [hc1, hc2]
    have hsub_div : subMod q lam m u₁ / q ^ μ_q = subMod q lam m u₂ / q ^ μ_q := by
      have hdiv_formula : ∀ u < N, subMod q lam m u / q ^ μ_q =
          (m % N / q ^ μ_q + q ^ (lam - μ_q) - u / q ^ μ_q - carryAt q μ_q m u) % q ^ (lam - μ_q) := by
        intro u hu
        have hpow : N = q ^ μ_q * q ^ (lam - μ_q) := by
          dsimp [N]; rw [← pow_add, Nat.add_sub_cancel' hμlam]
        have hdvd : q ^ μ_q ∣ N := by rw [hpow]; exact dvd_mul_right _ _
        have hm_mod : m % N % q ^ μ_q = m % q ^ μ_q := Nat.mod_mod_of_dvd m hdvd
        have hu_mod : u % N = u := Nat.mod_eq_of_lt hu
        set qm := m % N / q ^ μ_q
        set qu := u / q ^ μ_q
        set Q := q ^ (lam - μ_q)
        have hm_dec : q ^ μ_q * qm + m % q ^ μ_q = m % N := by
          have := Nat.div_add_mod (m % N) (q ^ μ_q); rwa [hm_mod] at this
        have hu_dec : q ^ μ_q * qu + u % q ^ μ_q = u := Nat.div_add_mod u (q ^ μ_q)
        have hqm_lt : qm < Q := by
          rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hpow]; exact Nat.mod_lt m hN_pos
        have hqu_lt : qu < Q := by
          rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← hpow]; exact hu
        have hmod_lt_m : m % q ^ μ_q < q ^ μ_q := Nat.mod_lt m (by positivity)
        have hmod_lt_u : u % q ^ μ_q < q ^ μ_q := Nat.mod_lt u (by positivity)
        unfold subMod carryAt
        change (m % N + N - u % N) % N / q ^ μ_q = (qm + Q - qu - if m % q ^ μ_q < u % q ^ μ_q then 1 else 0) % Q
        rw [hu_mod]
        split_ifs with hlt
        · have hrew : m % N + N - u =
              (m % q ^ μ_q + q ^ μ_q - u % q ^ μ_q) + q ^ μ_q * (qm + Q - qu - 1) := by
            apply Nat.sub_eq_of_eq_add
            have h1 : qm + Q - qu - 1 + (qu + 1) = qm + Q := by
              rw [Nat.sub_sub]; exact Nat.sub_add_cancel (by have := Nat.zero_le qm; linarith)
            have h2 : q ^ μ_q * (qm + Q - qu - 1) + q ^ μ_q * qu + q ^ μ_q = q ^ μ_q * qm + N := by
              calc q ^ μ_q * (qm + Q - qu - 1) + q ^ μ_q * qu + q ^ μ_q
                  = q ^ μ_q * (qm + Q - qu - 1 + (qu + 1)) := by ring
                _ = q ^ μ_q * (qm + Q) := by rw [h1]
                _ = q ^ μ_q * qm + N := by rw [mul_add, ← hpow]
            have hsub : (m % q ^ μ_q + q ^ μ_q - u % q ^ μ_q) + u % q ^ μ_q = m % q ^ μ_q + q ^ μ_q := by
              exact Nat.sub_add_cancel (by have := Nat.zero_le (m % q ^ μ_q); linarith)
            linarith
          have hrem_lt : m % q ^ μ_q + q ^ μ_q - u % q ^ μ_q < q ^ μ_q := by
            exact Nat.sub_lt_left_of_lt_add (by have := Nat.zero_le (m % q ^ μ_q); linarith) (by linarith)
          rw [hrew, hpow, Nat.mod_mul_right_div_self,
            Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hrem_lt, zero_add]
        · have hrew : m % N + N - u =
              (m % q ^ μ_q - u % q ^ μ_q) + q ^ μ_q * (qm + Q - qu) := by
            apply Nat.sub_eq_of_eq_add
            have h1 : qm + Q - qu + qu = qm + Q := by
              exact Nat.sub_add_cancel (by have := Nat.zero_le qm; linarith)
            have h2 : q ^ μ_q * (qm + Q - qu) + q ^ μ_q * qu = q ^ μ_q * qm + N := by
              calc q ^ μ_q * (qm + Q - qu) + q ^ μ_q * qu
                  = q ^ μ_q * (qm + Q - qu + qu) := by ring
                _ = q ^ μ_q * (qm + Q) := by rw [h1]
                _ = q ^ μ_q * qm + N := by rw [mul_add, ← hpow]
            have hsub : (m % q ^ μ_q - u % q ^ μ_q) + u % q ^ μ_q = m % q ^ μ_q := by
              exact Nat.sub_add_cancel (Nat.le_of_not_lt hlt)
            linarith
          have hrem_lt : m % q ^ μ_q - u % q ^ μ_q < q ^ μ_q := by
            exact lt_of_le_of_lt (Nat.sub_le _ _) hmod_lt_m
          rw [hrew, hpow, Nat.mod_mul_right_div_self,
            Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hrem_lt, zero_add, Nat.sub_zero]
      have hu_div_eq : u₁ / q ^ μ_q = u₂ / q ^ μ_q := by
        have hpow : q ^ μ_q = q * q ^ (μ_q - 1) := by
          have : μ_q = (μ_q - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv]
      rw [hdiv_formula u₁ hu₁, hdiv_formula u₂ hu₂, hu_div_eq, hcarry_eq]
    have hmid_u : middleSum q μ_q lam u₁ = middleSum q μ_q lam u₂ := by
      refine Finset.sum_congr rfl fun j hj => hdig_u j (by have := (Finset.mem_Ico.1 hj).1; omega)
    have hmid_v : middleSum q μ_q lam (subMod q lam m u₁) = middleSum q μ_q lam (subMod q lam m u₂) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      unfold digit
      have hpow : q ^ j = q ^ μ_q * q ^ (j - μ_q) := by
        rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_Ico.1 hj).1]
      rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hsub_div]
    dsimp [F]; rw [hmid_u, hmid_v]
  have hG_eq : ∑ u ∈ G, (χ u : ℂ) * F u = (varpiCount q m : ℂ) * ∑ u ∈ G, F u := by
    let qhi := q ^ (lam - 1)
    have hN_split : N = q * qhi := by
      dsimp [N, qhi]; have : lam = (lam - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    let G_hi : Finset ℕ := (Finset.range qhi).filter (fun t => ¬ ∀ j ∈ Finset.Ico 1 μ_q, digit q j (q * t) = digit q j m)
    have hsum_G : ∀ g : ℕ → ℂ, ∑ u ∈ G, g u = ∑ t ∈ G_hi, ∑ r ∈ Finset.range q, g (r + q * t) := by
      intro g
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun u _ => (u / q, u % q)) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [G, Finset.mem_filter, Finset.mem_range] at hu
        simp only [Finset.mem_product, G_hi, Finset.mem_filter, Finset.mem_range]
        refine ⟨⟨?_, ?_⟩, Nat.mod_lt u hq_pos⟩
        · rw [Nat.div_lt_iff_lt_mul hq_pos, mul_comm, ← hN_split]; exact hu.1
        · intro hall; apply hu.2; intro j hj
          have hdig : digit q j u = digit q j (q * (u / q)) := by
            unfold digit
            have hpow : q ^ j = q * q ^ (j - 1) := by
              have : j = (j - 1) + 1 := by have := (Finset.mem_Ico.1 hj).1; omega
              conv_lhs => rw [this, pow_succ']
            rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.mul_div_right _ hq_pos]
          rw [hdig]; exact hall j hj
      · intro u₁ _ u₂ _ heq
        have h1 := Nat.div_add_mod u₁ q
        have h2 := Nat.div_add_mod u₂ q
        have hq' := congrArg Prod.fst heq
        have hr' := congrArg Prod.snd heq
        dsimp only at hq' hr'
        rw [hq', hr'] at h1; omega
      · intro ⟨t, r⟩ htr
        simp only [Finset.mem_product, G_hi, Finset.mem_filter, Finset.mem_range] at htr
        refine ⟨r + q * t, ?_, ?_⟩
        · have hlt : r + q * t < N := by
            rw [hN_split]
            have h1 : q * (t + 1) ≤ q * qhi := Nat.mul_le_mul_left q (Nat.succ_le_of_lt htr.1.1)
            have h2 : q * (t + 1) = q * t + q := by ring
            omega
          simp only [G, Finset.mem_filter, Finset.mem_range]
          refine ⟨hlt, fun hall => htr.1.2 fun j hj => ?_⟩
          have hdig : digit q j (r + q * t) = digit q j (q * t) := by
            unfold digit
            have hpow : q ^ j = q * q ^ (j - 1) := by
              have : j = (j - 1) + 1 := by have := (Finset.mem_Ico.1 hj).1; omega
              conv_lhs => rw [this, pow_succ']
            rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
              Nat.add_mul_div_left _ _ hq_pos, Nat.div_eq_of_lt htr.2, zero_add, Nat.mul_div_right _ hq_pos]
          rw [← hdig]; exact hall j hj
        · ext
          · dsimp only; rw [Nat.add_mul_div_left _ _ hq_pos, Nat.div_eq_of_lt htr.2, zero_add]
          · dsimp only; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt htr.2]
      · intro u _
        dsimp only
        have := Nat.div_add_mod u q
        rw [show u % q + q * (u / q) = u by omega]
    rw [hsum_G (fun u => (χ u : ℂ) * F u), hsum_G F, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [G_hi, Finset.mem_filter, Finset.mem_range] at ht
    have hnotall : ∃ j ∈ Finset.Ico 1 μ_q, digit q j (q * t) ≠ digit q j m := by
      by_contra hall; push_neg at hall; exact ht.2 hall
    have hF_const : ∀ r ∈ Finset.range q, F (r + q * t) = F (q * t) := by
      intro r hr
      have hrlt := Finset.mem_range.1 hr
      have hlt1 : r + q * t < N := by
        rw [hN_split]
        have h1 : q * (t + 1) ≤ q * qhi := Nat.mul_le_mul_left q (Nat.succ_le_of_lt ht.1)
        have h2 : q * (t + 1) = q * t + q := by ring
        omega
      have hlt2 : q * t < N := by omega
      have hdiv : (r + q * t) / q = (q * t) / q := by
        rw [Nat.add_mul_div_left _ _ hq_pos, Nat.div_eq_of_lt hrlt, zero_add, Nat.mul_div_right _ hq_pos]
      exact (hF_indep (q * t) (r + q * t) hlt2 hlt1 hdiv.symm hnotall).symm
    have hsum_F : ∑ r ∈ Finset.range q, F (r + q * t) = (q : ℂ) * F (q * t) := by
      rw [Finset.sum_congr rfl hF_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_χF : ∑ r ∈ Finset.range q, (χ (r + q * t) : ℂ) * F (r + q * t) =
        (∑ r ∈ Finset.range q, (χ r : ℂ)) * F (q * t) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [hF_const r hr]
      congr 1
      dsimp [χ]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.1 hr)]
    have hsum_χ : (∑ r ∈ Finset.range q, (χ r : ℂ)) = (varpiCount q m : ℂ) * (q : ℂ) := by
      have hχ_eq : (∑ r ∈ Finset.range q, (χ r : ℝ)) =
          (((Finset.range q).filter (fun u₀ => Nat.Coprime u₀ q ∧ Nat.Coprime (m + q - u₀) q)).card : ℝ) := by
        rw [Finset.card_filter]; push_cast
        refine Finset.sum_congr rfl fun r hr => ?_
        dsimp [χ]; rw [Nat.mod_eq_of_lt (Finset.mem_range.1 hr)]
      have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
      have hreal : (∑ r ∈ Finset.range q, χ r) = varpiCount q m * (q : ℝ) := by
        rw [hχ_eq, varpiCount, div_mul_cancel₀ _ hq_ne]
      exact_mod_cast hreal
    rw [hsum_χF, hsum_F, hsum_χ, mul_assoc]
  have hB_card : B.card ≤ q ^ (lam - μ_q + 1) := by
    have hinj : Set.InjOn (fun u => (u % q, u / q ^ μ_q)) (B : Set ℕ) := by
      intro u₁ hu₁ u₂ hu₂ heq
      simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_range] at hu₁ hu₂
      have h0 : u₁ % q = u₂ % q := congrArg Prod.fst heq
      have hhi : u₁ / q ^ μ_q = u₂ / q ^ μ_q := congrArg Prod.snd heq
      have hlo : ∀ k ≤ μ_q, u₁ % q ^ k = u₂ % q ^ k := by
        intro k hk
        induction k with
        | zero => simp [Nat.mod_one]
        | succ k ih =>
          by_cases hk0 : k = 0
          · subst hk0; simpa using h0
          · have h1 : u₁ % q ^ (k + 1) = u₁ % q ^ k + q ^ k * digit q k u₁ := by
              have hdiv := Nat.div_add_mod (u₁ % q ^ (k + 1)) (q ^ k)
              have hdvd : q ^ k ∣ q ^ (k + 1) := Nat.pow_dvd_pow q (by omega)
              rw [Nat.mod_mod_of_dvd u₁ hdvd] at hdiv
              have hq_div : (u₁ % q ^ (k + 1)) / q ^ k = digit q k u₁ := by
                rw [pow_succ, Nat.mod_mul_right_div_self]; rfl
              rw [hq_div] at hdiv; omega
            have h2 : u₂ % q ^ (k + 1) = u₂ % q ^ k + q ^ k * digit q k u₂ := by
              have hdiv := Nat.div_add_mod (u₂ % q ^ (k + 1)) (q ^ k)
              have hdvd : q ^ k ∣ q ^ (k + 1) := Nat.pow_dvd_pow q (by omega)
              rw [Nat.mod_mod_of_dvd u₂ hdvd] at hdiv
              have hq_div : (u₂ % q ^ (k + 1)) / q ^ k = digit q k u₂ := by
                rw [pow_succ, Nat.mod_mul_right_div_self]; rfl
              rw [hq_div] at hdiv; omega
            have hdig_eq : digit q k u₁ = digit q k u₂ := by
              rw [hu₁.2 k (Finset.mem_Ico.2 ⟨by omega, hk⟩), hu₂.2 k (Finset.mem_Ico.2 ⟨by omega, hk⟩)]
            rw [h1, h2, ih (by omega), hdig_eq]
      have hd1 := Nat.div_add_mod u₁ (q ^ μ_q)
      have hd2 := Nat.div_add_mod u₂ (q ^ μ_q)
      rw [hlo μ_q (le_refl μ_q), hhi] at hd1; omega
    have hmaps : Set.MapsTo (fun u => (u % q, u / q ^ μ_q)) (B : Set ℕ)
        ↑(Finset.range q ×ˢ Finset.range (q ^ (lam - μ_q))) := by
      intro u hu
      simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_range] at hu
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      refine ⟨Nat.mod_lt u hq_pos, ?_⟩
      rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_add, Nat.add_sub_cancel' hμlam]
      exact hu.1
    have hle := Finset.card_le_card_of_injOn _ hmaps hinj
    rw [Finset.card_product, Finset.card_range, Finset.card_range, ← pow_succ'] at hle
    exact hle
  have hsplit : ∀ g : ℕ → ℂ, ∑ u ∈ Finset.range N, g u = (∑ u ∈ B, g u) + (∑ u ∈ G, g u) := by
    intro g
    convert (Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun u => ∀ j ∈ Finset.Ico 1 μ_q, digit q j u = digit q j m) g).symm
  have hdiff : ((∑ u ∈ Finset.range N, (χ u : ℂ) * F u) / (N : ℂ)) -
      (varpiCount q m : ℂ) * ((∑ u ∈ Finset.range N, F u) / (N : ℂ)) =
      ((∑ u ∈ B, ((χ u : ℂ) - (varpiCount q m : ℂ)) * F u) / (N : ℂ)) := by
    rw [hsplit (fun u => (χ u : ℂ) * F u), hsplit F, hG_eq]
    have hsum_sub : ∑ u ∈ B, ((χ u : ℂ) - (varpiCount q m : ℂ)) * F u =
        (∑ u ∈ B, (χ u : ℂ) * F u) - (varpiCount q m : ℂ) * (∑ u ∈ B, F u) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsum_sub]
    have hN_ne : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    field_simp
    ring
  rw [hdiff, norm_div, Complex.norm_natCast]
  have hvarpi_nn : 0 ≤ varpiCount q m := by unfold varpiCount; positivity
  have hvarpi_le1 : varpiCount q m ≤ 1 := by
    unfold varpiCount
    rw [div_le_one (by exact_mod_cast hq_pos)]
    exact_mod_cast (Finset.card_filter_le (Finset.range q) _).trans (by simp)
  have hF_norm : ∀ u, ‖F u‖ = 1 := by
    intro u; dsimp [F, eC]
    have : 2 * Real.pi * Complex.I * ((β * ((middleSum q μ_q lam u : ℝ) - (middleSum q μ_q lam (subMod q lam m u) : ℝ)) : ℝ) : ℂ) =
        ((2 * Real.pi * (β * ((middleSum q μ_q lam u : ℝ) - (middleSum q μ_q lam (subMod q lam m u) : ℝ))) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hterm_le : ∀ u ∈ B, ‖((χ u : ℂ) - (varpiCount q m : ℂ)) * F u‖ ≤ 2 := by
    intro u _
    rw [norm_mul, hF_norm, mul_one]
    have hχ_le1 : |χ u| ≤ 1 := by dsimp [χ]; split_ifs <;> norm_num
    have hreal : ‖((χ u : ℂ) - (varpiCount q m : ℂ))‖ = |χ u - varpiCount q m| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hreal]
    have := abs_sub (χ u) (varpiCount q m)
    have h2 : |varpiCount q m| ≤ 1 := by rw [abs_of_nonneg hvarpi_nn]; exact hvarpi_le1
    linarith
  have hsum_le : ‖∑ u ∈ B, ((χ u : ℂ) - (varpiCount q m : ℂ)) * F u‖ ≤ 2 * (B.card : ℝ) := by
    calc ‖∑ u ∈ B, ((χ u : ℂ) - (varpiCount q m : ℂ)) * F u‖
        ≤ ∑ u ∈ B, ‖((χ u : ℂ) - (varpiCount q m : ℂ)) * F u‖ := norm_sum_le _ _
      _ ≤ ∑ _u ∈ B, (2 : ℝ) := Finset.sum_le_sum hterm_le
      _ = (B.card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 2 * (B.card : ℝ) := by ring
  calc ‖∑ u ∈ B, ((χ u : ℂ) - (varpiCount q m : ℂ)) * F u‖ / (N : ℝ)
      ≤ (2 * (B.card : ℝ)) / (N : ℝ) := div_le_div_of_nonneg_right hsum_le hN_real.le
    _ ≤ (2 * ((q ^ (lam - μ_q + 1) : ℕ) : ℝ)) / (N : ℝ) := by
        gcongr
    _ = 2 * (q : ℝ) ^ (1 - (μ_q : ℤ)) := by
        dsimp [N]
        have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
        push_cast
        rw [mul_div_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hq_ne]
        have hexp : ((lam - μ_q + 1 : ℕ) : ℤ) - (lam : ℤ) = 1 - (μ_q : ℤ) := by omega
        rw [hexp]

/-! ## 3. Lemma `lem:mv-prog` (§7.6): Fundamental-discriminant conductor bound -/

/-- **Paper D4 §7.6 Lemma `lem:mv-prog` / Theorem `thm:baseg-L2-subexp` conductor bound**:
If `q̃ ≥ 1` has `v_2(q̃) ≤ 3` and every odd prime dividing `q̃` divides it to the first power
(as holds for the conductor of every primitive real Dirichlet character), and
`d̃ = ∏_{p ∈ q̃.primeFactors, ¬(p ∣ 210 * W)} p`, then:
1. `q̃ ∣ 840 * W * d̃` (and hence `q̃ ≤ 840 * W * d̃` for `W ≥ 1`);
2. If `q̃ > 840 * W`, then `d̃ > 1`;
3. Every prime factor of `d̃` is at least `11`. -/
theorem lem_mv_prog_conductor_bound {q_tilde W : ℕ} (hq : 1 ≤ q_tilde) (hW : 1 ≤ W)
    (h2 : q_tilde.factorization 2 ≤ 3)
    (hodd : ∀ p : ℕ, p.Prime → p ≠ 2 → q_tilde.factorization p ≤ 1) :
    let d_tilde := ∏ p ∈ q_tilde.primeFactors.filter (fun p => ¬ p ∣ 210 * W), p
    (q_tilde ∣ 840 * W * d_tilde) ∧
    (840 * W < q_tilde → 1 < d_tilde) ∧
    (∀ p : ℕ, p.Prime → p ∣ d_tilde → 11 ≤ p) := by
  intro d_tilde
  have hd_pos : 0 < d_tilde := by
    refine Finset.prod_pos fun p hp => (Nat.mem_primeFactors.1 (Finset.mem_filter.1 hp).1).1.pos
  have hdvd : q_tilde ∣ 840 * W * d_tilde := by
    rw [← Nat.factorization_le_iff_dvd (by omega) (by positivity)]
    intro p
    by_cases hp : p ∈ q_tilde.primeFactors
    · have hp_prime : p.Prime := (Nat.mem_primeFactors.1 hp).1
      rw [Nat.factorization_mul (by positivity) hd_pos.ne',
        Nat.factorization_mul (by norm_num) (by omega), Finsupp.coe_add, Finsupp.coe_add,
        Pi.add_apply, Pi.add_apply]
      by_cases hp2 : p = 2
      · subst hp2
        have h840 : (840 : ℕ).factorization 2 = 3 := by
          have : (840 : ℕ) = 2 ^ 3 * 105 := by norm_num
          rw [this, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.coe_add, Pi.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
          have h105 : (105 : ℕ).factorization 2 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (by norm_num)
          omega
        omega
      · have hq1 : q_tilde.factorization p ≤ 1 := hodd p hp_prime hp2
        by_cases hd210 : p ∣ 210 * W
        · have h840W : p ∣ 840 * W := dvd_trans hd210 ⟨4, by ring⟩
          have hpos : 1 ≤ (840 * W).factorization p :=
            Nat.Prime.factorization_pos_of_dvd hp_prime (by positivity) h840W
          rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.coe_add, Pi.add_apply] at hpos
          omega
        · have hp_mem : p ∈ q_tilde.primeFactors.filter (fun p => ¬ p ∣ 210 * W) :=
            Finset.mem_filter.2 ⟨hp, hd210⟩
          have hp_dvd_d : p ∣ d_tilde := Finset.dvd_prod_of_mem _ hp_mem
          have hpos : 1 ≤ d_tilde.factorization p :=
            Nat.Prime.factorization_pos_of_dvd hp_prime hd_pos.ne' hp_dvd_d
          omega
    · have h0 : q_tilde.factorization p = 0 :=
        Finsupp.notMem_support_iff.1 (by rwa [← Nat.support_factorization] at hp)
      omega
  refine ⟨hdvd, ?_, ?_⟩
  · intro hgt
    have hle : q_tilde ≤ 840 * W * d_tilde := Nat.le_of_dvd (by positivity) hdvd
    by_contra hle1
    have hd1 : d_tilde = 1 := by omega
    rw [hd1, mul_one] at hle; omega
  · intro p hp hpd
    have hdvd_prod : ∀ s : Finset ℕ, p ∣ ∏ r ∈ s, r → ∃ r ∈ s, p ∣ r := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro h; exfalso; exact hp.not_dvd_one h
      | insert a s ha ih =>
        intro h
        rw [Finset.prod_insert ha] at h
        rcases hp.dvd_mul.1 h with hpa | hps
        · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
        · obtain ⟨r, hr, hpr⟩ := ih hps
          exact ⟨r, Finset.mem_insert_of_mem hr, hpr⟩
    obtain ⟨r, hr_mem, hpr⟩ := hdvd_prod _ hpd
    have hr_prime : r.Prime := (Nat.mem_primeFactors.1 (Finset.mem_filter.1 hr_mem).1).1
    have hnot : ¬ r ∣ 210 * W := (Finset.mem_filter.1 hr_mem).2
    have hreq : p = r := (Nat.prime_dvd_prime_iff_eq hp hr_prime).1 hpr
    subst hreq
    by_contra hlt
    have hp_le10 : p ≤ 10 := by omega
    have h210 : p ∣ 210 := by
      have hp2 := hp.two_le
      interval_cases p
      · norm_num
      · norm_num
      · exact absurd hp (by decide)
      · norm_num
      · exact absurd hp (by decide)
      · norm_num
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
      · exact absurd hp (by decide)
    exact hnot (dvd_mul_of_dvd_left h210 W)

/-! ## 4. Corollary `cor:baseg-L2-mod-power` (i): Modular orthogonality & frequency gap -/

/-- **Paper D4 §7.6 Corollary `cor:baseg-L2-mod-power` (i) elementary core**:
1. For `q ≥ 2`, `h ≥ 2` with `gcd(h, q - 1) = 1`, and any `1 ≤ j < h`, the number
   `(q - 1) * j / h` is at distance at least `1 / h` from every integer `k : ℤ`.
2. Exact discrete Fourier orthogonality: for any `h ≥ 1` and `d, a₀ : ℤ`,
   `(1 / h) * ∑_{j=0}^{h-1} e((j / h) * (d - a₀)) = if (h : ℤ) ∣ (d - a₀) then 1 else 0`. -/
theorem cor_baseg_L2_mod_power_orthog :
    (∀ q h j : ℕ, 2 ≤ q → 2 ≤ h → Nat.Coprime h (q - 1) → 1 ≤ j → j < h →
      ∀ k : ℤ, (1 / (h : ℝ)) ≤ |(((q - 1 : ℕ) : ℝ) * (j : ℝ) / (h : ℝ)) - (k : ℝ)|) ∧
    (∀ (h : ℕ) (hh : 1 ≤ h) (d a₀ : ℤ),
      (1 / (h : ℂ)) * ∑ j ∈ Finset.range h, eC (((j : ℝ) / (h : ℝ)) * ((d - a₀ : ℤ) : ℝ)) =
        if (h : ℤ) ∣ (d - a₀) then 1 else 0) := by
  refine ⟨?_, ?_⟩
  · intro q h j hq hh hcop hj1 hjh k
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hnotdvd : ¬ (h ∣ (q - 1) * j) := by
      intro hdvd
      have hdvd_j : h ∣ j := hcop.dvd_of_dvd_mul_left hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd_j
      omega
    have hne : (((q - 1) * j : ℕ) : ℤ) ≠ (h : ℤ) * k := by
      intro heq
      have hdvd_z : (h : ℤ) ∣ (((q - 1) * j : ℕ) : ℤ) := ⟨k, heq⟩
      exact hnotdvd (Int.ofNat_dvd.1 hdvd_z)
    have habs_int : (1 : ℤ) ≤ |(((q - 1) * j : ℕ) : ℤ) - (h : ℤ) * k| :=
      Int.one_le_abs (sub_ne_zero.2 hne)
    have habs_real : (1 : ℝ) ≤ |((((q - 1 : ℕ) : ℝ) * (j : ℝ)) - (h : ℝ) * (k : ℝ))| := by
      have : (1 : ℝ) ≤ ((|(((q - 1) * j : ℕ) : ℤ) - (h : ℤ) * k| : ℤ) : ℝ) := by exact_mod_cast habs_int
      push_cast at this
      simpa using this
    rw [show (((q - 1 : ℕ) : ℝ) * (j : ℝ) / (h : ℝ)) - (k : ℝ) =
        ((((q - 1 : ℕ) : ℝ) * (j : ℝ)) - (h : ℝ) * (k : ℝ)) / (h : ℝ) by field_simp]
    rw [abs_div, abs_of_pos hh_pos]
    exact div_le_div_of_nonneg_right habs_real hh_pos.le
  · intro h hh d a₀
    set ζ : ℂ := eC (((d - a₀ : ℤ) : ℝ) / (h : ℝ))
    have hpow : ∀ j : ℕ, eC (((j : ℝ) / (h : ℝ)) * ((d - a₀ : ℤ) : ℝ)) = ζ ^ j := by
      intro j
      unfold ζ eC
      rw [← Complex.exp_natCast_mul]
      congr 1; push_cast; ring
    simp_rw [hpow]
    have hh_ne : (h : ℂ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    split_ifs with hdvd
    · obtain ⟨k, hk⟩ := hdvd
      have hζ1 : ζ = 1 := by
        unfold ζ eC
        rw [hk]; push_cast
        rw [mul_div_cancel_left₀ _ hh_ne]
        have : 2 * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      rw [hζ1]
      simp [hh_ne]
    · have hζ_ne1 : ζ ≠ 1 := by
        intro h1
        unfold ζ eC at h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          have : Real.pi ≠ 0 := Real.pi_ne_zero
          simp [this, Complex.I_ne_zero]
        have hk_eq : ((((d - a₀ : ℤ) : ℝ) / (h : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
          apply mul_left_cancel₀ hpi
          linear_combination hk
        have hk_real : ((d - a₀ : ℤ) : ℝ) / (h : ℝ) = (k : ℝ) := by exact_mod_cast hk_eq
        have hk_int_real : ((d - a₀ : ℤ) : ℝ) = (((h : ℤ) * k : ℤ) : ℝ) := by
          rw [Int.cast_mul, Int.cast_natCast]
          have hhr : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
          exact ((div_eq_iff hhr).1 hk_real).trans (mul_comm _ _)
        have hk_int : d - a₀ = (h : ℤ) * k := by exact_mod_cast hk_int_real
        exact hdvd ⟨k, hk_int⟩
      have hζh : ζ ^ h = 1 := by
        unfold ζ eC
        rw [← Complex.exp_natCast_mul]
        have : (h : ℂ) * (2 * Real.pi * Complex.I * ((((d - a₀ : ℤ) : ℝ) / (h : ℝ) : ℝ) : ℂ)) =
            ((d - a₀ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      rw [geom_sum_eq hζ_ne1, hζh, sub_self, zero_div, mul_zero]

end DigitSums.D4GoldQ

#print axioms DigitSums.D4GoldQ.lem_goldq_l2_local_a_euler
#print axioms DigitSums.D4GoldQ.lem_goldq_l2_local_a_crt
#print axioms DigitSums.D4GoldQ.lem_goldq_l2_local_b
#print axioms DigitSums.D4GoldQ.lem_mv_prog_conductor_bound
#print axioms DigitSums.D4GoldQ.cor_baseg_L2_mod_power_orthog
