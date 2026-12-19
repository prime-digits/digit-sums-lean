import Mathlib
import DigitSums.H1A.Mass
import DigitSums.H1A.Restriction
/-!
# `lem:restriction` with the explicit constant of Paper 1 v4.3

Paper 1 v4.3 (`lem:restriction`) states, for `p ≤ 1`,
`log(1/c) ≤ j log(4e/p + 2e) + log(10 (j+1) b / p)`.
The earlier Lean constant `restrK = 2 b 3^{2j(mp+1)}` is valid but exponential in `j/p`.
Here the same proof runs with `K` bounded by binomial counting instead of `3^k`:
`K = ∑_{i ≤ j} C(k,i) 2^i ≤ (j+1) ⌊(2k)^j / j!⌋ =: KE`, `k = 2j/p`, and
`(4j/p)^j / j! ≤ (4e/p)^j`. The constant is `c = 1/(2 b KE + 1)`.

Main results:
* `lem_restriction_at_restrKE` : `lem_restriction_at restrKE` (from `lem_mass`).
* `restrKE_log_bound` : the v4.3 explicit bound on `log(1/c)`.
* `lem_restriction_explicit` : both together, with `restrKE` computable, unconditionally.
-/

namespace D40dRestriction

open Finset DigitSums.H1A.Spec DigitSums.H1A.InternalSpecs
open scoped BigOperators Classical Nat

noncomputable section

/-- `KE j mp = (j+1) ⌊(4 j (mp+1))^j / j!⌋`, an upper bound for the Möbius count `K`. -/
def KE (j mp : ℕ) : ℕ := (j + 1) * ((2 * (2 * j * (mp + 1))) ^ j / j !)

/-- Computable restriction constant: `c = 1 / (restrKE + 1)`. -/
def restrKE (x : ℕ) : ℕ :=
  2 * x.unpair.2.unpair.1 * KE x.unpair.1 x.unpair.2.unpair.2

lemma primrec_factorial : Primrec Nat.factorial := by
  have hg : Primrec₂ (fun n acc : ℕ => (n + 1) * acc) :=
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂
  refine (Primrec.nat_rec₁ 1 hg).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.factorial_succ] at *; rw [← ih]

lemma computable_restrKE : Computable restrKE := by
  have h1 : Primrec (fun x : ℕ => x.unpair.1) := Primrec.fst.comp Primrec.unpair
  have h2 : Primrec (fun x : ℕ => x.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have h3 : Primrec (fun x : ℕ => x.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hbase : Primrec (fun x : ℕ => 2 * (2 * x.unpair.1 * (x.unpair.2.unpair.2 + 1))) :=
    Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) h1)
        (Primrec.succ.comp h3))
  have hpow : Primrec (fun x : ℕ =>
      (2 * (2 * x.unpair.1 * (x.unpair.2.unpair.2 + 1))) ^ x.unpair.1) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp hbase h1
  have hfac : Primrec (fun x : ℕ => x.unpair.1 !) := primrec_factorial.comp h1
  have hdiv := Primrec.nat_div.comp hpow hfac
  have hKE : Primrec (fun x : ℕ => KE x.unpair.1 x.unpair.2.unpair.2) :=
    (Primrec.nat_mul.comp (Primrec.succ.comp h1) hdiv).of_eq fun x => by simp [KE]
  exact (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) h2) hKE).to_comp

/-- `(2k)^i j! ≤ (2k)^j i!` for `i ≤ j ≤ 2k`. -/
lemma pow_fact_mono (K i j : ℕ) (hij : i ≤ j) (hjK : j ≤ K) :
    K ^ i * j ! ≤ K ^ j * i ! := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ m him ih =>
    have ih' := ih (by omega)
    calc K ^ i * (m + 1) ! = (m + 1) * (K ^ i * m !) := by rw [Nat.factorial_succ]; ring
      _ ≤ (m + 1) * (K ^ m * i !) := Nat.mul_le_mul_left _ ih'
      _ ≤ K * (K ^ m * i !) := Nat.mul_le_mul_right _ (by omega)
      _ = K ^ (m + 1) * i ! := by ring

lemma choose_term_le (k i j : ℕ) (hij : i ≤ j) (hjk : j ≤ 2 * k) :
    k.choose i * 2 ^ i ≤ (2 * k) ^ j / j ! := by
  rw [Nat.le_div_iff_mul_le (Nat.factorial_pos j)]
  have h1 : i ! * k.choose i ≤ k ^ i := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow k i
  have A : k.choose i * 2 ^ i * i ! ≤ (2 * k) ^ i := by
    calc k.choose i * 2 ^ i * i ! = 2 ^ i * (i ! * k.choose i) := by ring
      _ ≤ 2 ^ i * k ^ i := Nat.mul_le_mul_left _ h1
      _ = (2 * k) ^ i := by rw [mul_pow]
  have B := pow_fact_mono (2 * k) i j hij hjk
  have C : k.choose i * 2 ^ i * j ! * i ! ≤ (2 * k) ^ j * i ! :=
    calc k.choose i * 2 ^ i * j ! * i ! = (k.choose i * 2 ^ i * i !) * j ! := by ring
      _ ≤ (2 * k) ^ i * j ! := Nat.mul_le_mul_right _ A
      _ ≤ _ := B
  exact Nat.le_of_mul_le_mul_right C (Nat.factorial_pos i)

lemma Kset_le_KE (j mp : ℕ) (hj : 1 ≤ j) :
    (∑ V ∈ (Finset.univ : Finset (Finset (Fin (2 * j * (mp + 1))))).filter
        (fun V => V.card ≤ j), 2 ^ V.card) ≤ KE j mp := by
  set k := 2 * j * (mp + 1) with hk
  have hjk : j ≤ 2 * k := by
    have : 1 ≤ mp + 1 := Nat.succ_pos mp
    have : j ≤ j * (mp + 1) := Nat.le_mul_of_pos_right j (by omega)
    rw [hk]; nlinarith
  set s := (Finset.univ : Finset (Finset (Fin k))).filter (fun V => V.card ≤ j)
  have hmaps : ∀ V ∈ s, V.card ∈ Finset.range (j + 1) := by
    intro V hV
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hV
    simp only [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ i ∈ Finset.range (j + 1), ∑ V ∈ s with V.card = i, 2 ^ V.card
      ≤ ∑ _i ∈ Finset.range (j + 1), (2 * k) ^ j / j ! := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ j := by simp only [Finset.mem_range] at hi; omega
        have hset : (s.filter fun V => V.card = i) = Finset.powersetCard i Finset.univ := by
          ext V
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_powersetCard, Finset.subset_univ]
          constructor
          · rintro ⟨_, h⟩; exact h
          · intro h; exact ⟨by omega, h⟩
        rw [hset, Finset.sum_congr rfl (fun V hV => by rw [(Finset.mem_powersetCard.1 hV).2]),
          Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
        exact choose_term_le k i j hi' hjk
    _ = KE j mp := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; rfl

theorem lem_restriction_at_restrKE (hmass : DigitSums.H1A.InternalSpecs.lem_mass) :
    DigitSums.H1A.InternalSpecs.lem_restriction_at restrKE := by
  intro j b mp hj hb
  set p : ℝ := 1 / ((mp : ℝ) + 1)
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ (mp : ℝ) := Nat.cast_nonneg mp
    linarith
  let B : ℝ := (b : ℝ) * Real.log 2
  have hB_pos : 0 < B := mul_pos (by exact_mod_cast hb) (Real.log_pos (by norm_num))
  let α : ℝ := min 1 (1 / (2 * B))
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le1 : α ≤ 1 := min_le_left _ _
  have hαB : α * B ≤ 1 / 2 := by
    have h1 : α ≤ 1 / (2 * B) := min_le_right _ _
    calc α * B ≤ (1 / (2 * B)) * B := mul_le_mul_of_nonneg_right h1 (le_of_lt hB_pos)
      _ = 1 / 2 := by field_simp [ne_of_gt hB_pos]
  let k : ℕ := 2 * j * (mp + 1)
  have hk_ge1 : 1 ≤ k := by
    have : 1 ≤ mp + 1 := Nat.succ_pos mp
    have : 2 ≤ 2 * j := by omega
    exact Nat.mul_pos (by omega) (by omega)
  have hjk_le : (j : ℝ) / (k : ℝ) ≤ p / 2 := by
    dsimp only [k, p]
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hmp_pos : (0 : ℝ) < (mp : ℝ) + 1 := by positivity
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hEq : (j : ℝ) * 2 = 1 / ((mp : ℝ) + 1) * (2 * (j : ℝ) * ((mp : ℝ) + 1)) := by
      field_simp [ne_of_gt hmp_pos]
    linarith
  let K : ℕ := ∑ V ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun V => V.card ≤ j), 2 ^ V.card
  have hK_pos : 1 ≤ K := by
    have h0_mem : (∅ : Finset (Fin k)) ∈
        (Finset.univ : Finset (Finset (Fin k))).filter (fun V => V.card ≤ j) := by simp
    calc 1 = 2 ^ (∅ : Finset (Fin k)).card := by simp
      _ ≤ K := Finset.single_le_sum (f := fun V : Finset (Fin k) => 2 ^ V.card)
          (fun _ _ => Nat.zero_le _) h0_mem
  have hK_le : K ≤ 3 ^ k := by
    calc K ≤ ∑ V : Finset (Fin k), 2 ^ V.card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ∑ V : Finset (Fin k), 2 ^ V.card * 1 ^ (k - V.card) := by
          refine Finset.sum_congr rfl fun V _ => by simp
      _ = (2 + 1) ^ k := by
          simpa [Fintype.card_fin] using (Finset.sum_pow_mul_eq_add_pow (2 : ℕ) 1 (Finset.univ : Finset (Fin k)))
      _ = 3 ^ k := by norm_num
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hB_le : B ≤ (b : ℝ) := by
    dsimp only [B]
    calc (b : ℝ) * Real.log 2 ≤ (b : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_le1 (Nat.cast_nonneg b)
      _ = (b : ℝ) := mul_one _
  have hα_ge : 1 / (2 * (b : ℝ)) ≤ α := by
    apply le_min
    · rw [div_le_one (by exact_mod_cast (show 0 < 2 * b by omega))]
      have : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      linarith
    · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hc_le : 1 / ((restrKE (Nat.pair j (Nat.pair b mp)) : ℝ) + 1) ≤ α / (K : ℝ) := by
    have hrestr : restrKE (Nat.pair j (Nat.pair b mp)) = 2 * b * KE j mp := by
      simp [restrKE, Nat.unpair_pair]
    rw [hrestr]
    have hK_pos' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have hKKE : K ≤ KE j mp := Kset_le_KE j mp (by omega)
    have hden_ge : 2 * (b : ℝ) * (K : ℝ) ≤ ((2 * b * KE j mp : ℕ) : ℝ) + 1 := by
      have h1 : (K : ℝ) ≤ (KE j mp : ℝ) := by exact_mod_cast hKKE
      push_cast
      nlinarith [show (0 : ℝ) ≤ 2 * (b : ℝ) by positivity]
    have h2b_pos : (0 : ℝ) < 2 * (b : ℝ) * (K : ℝ) := by
      have : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
      positivity
    calc 1 / (((2 * b * KE j mp : ℕ) : ℝ) + 1)
        ≤ 1 / (2 * (b : ℝ) * (K : ℝ)) := one_div_le_one_div_of_le h2b_pos hden_ge
      _ = (1 / (2 * (b : ℝ))) / (K : ℝ) := by ring
      _ ≤ α / (K : ℝ) := div_le_div_of_nonneg_right hα_ge (le_of_lt hK_pos')
  dsimp only
  intro n r unitOf q hunit hq P hP
  -- Step 1: Thin `q` down to constant `p` (applied to `-exp(-Lcost j (P_R))`, which is monotone in `R`!)
  have hthin : ∑ R : Finset (Fin r), prodProb r q R * Real.exp (-Lcost j (restrictUnits unitOf R P)) ≤
      ∑ R : Finset (Fin r), prodProb r (fun _ => p) R * Real.exp (-Lcost j (restrictUnits unitOf R P)) := by
    have hneg := prodProb_mono (fun _ => p) q
      (fun _ => le_of_lt hp0) (fun u => (hq u).1) (fun u => (hq u).2)
      (fun R => -Real.exp (-Lcost j (restrictUnits unitOf R P)))
      (fun R u => by
        rw [neg_le_neg_iff]
        apply Real.exp_le_exp.mpr
        rw [neg_le_neg_iff]
        exact Lcost_restrictUnits_mono hj hmass unitOf (Finset.subset_insert u R) hP)
    simp only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] at hneg
    exact hneg
  -- Step 2: Replace `-Lcost` by `-α * Lcost` since `α ≤ 1` and `Lcost ≥ 0`
  have halpha : ∑ R : Finset (Fin r), prodProb r (fun _ => p) R * Real.exp (-Lcost j (restrictUnits unitOf R P)) ≤
      ∑ R : Finset (Fin r), prodProb r (fun _ => p) R * Real.exp (-α * Lcost j (restrictUnits unitOf R P)) := by
    refine Finset.sum_le_sum fun R _ => ?_
    have hprod_nn : 0 ≤ prodProb r (fun _ => p) R :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => le_of_lt hp0)
        (Finset.prod_nonneg fun _ _ => by linarith)
    apply mul_le_mul_of_nonneg_left _ hprod_nn
    apply Real.exp_le_exp.mpr
    have hnn := Lcost_nonneg hj hmass (degreeLE_restrictUnits unitOf R hP)
    nlinarith
  -- Step 3: Tensorized exponential-moment bound
  have htens := tensorized_exp_bound (le_of_lt hp0) hp1 (le_of_lt hα_pos) hαB
    (fun R => Lcost j (restrictUnits unitOf R P))
    (fun R u => Lcost_restrictUnits_mono hj hmass unitOf (Finset.subset_insert u R) hP)
    (fun R u => Lcost_restrictUnits_insert_le hj hmass unitOf hunit R u hP)
  -- Step 4: Coloring + Möbius lower bound on `E_{p/2}[Lcost j (P_R)]`
  have hcol := Lcost_le_coloring_expectation hj hk_ge1 hmass unitOf hjk_le (by linarith) hP
  have hexp_final :
      Real.exp (-α * ∑ R : Finset (Fin r), prodProb r (fun _ => p / 2) R *
        Lcost j (restrictUnits unitOf R P)) ≤
      Real.exp (-(α / (K : ℝ)) * Lcost j P) := by
    apply Real.exp_le_exp.mpr
    have hK_pos' : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    have hdiv : Lcost j P / (K : ℝ) ≤
        ∑ R : Finset (Fin r), prodProb r (fun _ => p / 2) R * Lcost j (restrictUnits unitOf R P) :=
      (div_le_iff₀ hK_pos').mpr (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt hα_pos)
    have : α * (Lcost j P / (K : ℝ)) = (α / (K : ℝ)) * Lcost j P := by ring
    linarith
  calc ∑ R : Finset (Fin r), prodProb r q R * Real.exp (-Lcost j (restrictUnits unitOf R P))
      ≤ ∑ R : Finset (Fin r), prodProb r (fun _ => p) R * Real.exp (-Lcost j (restrictUnits unitOf R P)) := hthin
    _ ≤ ∑ R : Finset (Fin r), prodProb r (fun _ => p) R * Real.exp (-α * Lcost j (restrictUnits unitOf R P)) := halpha
    _ ≤ Real.exp (-α * ∑ R : Finset (Fin r), prodProb r (fun _ => p / 2) R *
          Lcost j (restrictUnits unitOf R P)) := htens
    _ ≤ Real.exp (-(α / (K : ℝ)) * Lcost j P) := hexp_final
    _ ≤ Real.exp (-(1 / ((restrKE (Nat.pair j (Nat.pair b mp)) : ℝ) + 1)) * Lcost j P) := by
        apply Real.exp_le_exp.mpr
        have hLnn := Lcost_nonneg hj hmass hP
        nlinarith
    _ ≤ 2 * Real.exp (-(1 / ((restrKE (Nat.pair j (Nat.pair b mp)) : ℝ) + 1)) * Lcost j P) := by
        linarith [Real.exp_pos (-(1 / ((restrKE (Nat.pair j (Nat.pair b mp)) : ℝ) + 1)) * Lcost j P)]


/-- The v4.3 explicit form: `log(1/c) ≤ j log(4e/p+2e) + log(10(j+1)b/p)`, `c = 1/(restrKE+1)`. -/
theorem restrKE_log_bound (j b mp : ℕ) (hj : 2 ≤ j) (hb : 1 ≤ b) :
    let p : ℝ := 1 / ((mp : ℝ) + 1)
    Real.log ((restrKE (Nat.pair j (Nat.pair b mp)) : ℝ) + 1) ≤
      (j : ℝ) * Real.log (4 * Real.exp 1 / p + 2 * Real.exp 1) +
        Real.log (10 * ((j : ℝ) + 1) * (b : ℝ) / p) := by
  intro p
  set M : ℝ := (mp : ℝ) + 1 with hM
  have hM1 : 1 ≤ M := by have : (0 : ℝ) ≤ (mp : ℝ) := Nat.cast_nonneg mp; linarith
  have hMpos : 0 < M := by linarith
  have hinvp : 1 / p = M := by simp only [p]; rw [one_div_one_div]
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have he1 : 1 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hjR : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hrestr : restrKE (Nat.pair j (Nat.pair b mp)) = 2 * b * KE j mp := by
    simp [restrKE, Nat.unpair_pair]
  rw [hrestr]
  -- real bound on KE
  have hfac : (0 : ℝ) < (j ! : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hKE : (KE j mp : ℝ) ≤ ((j : ℝ) + 1) * (4 * Real.exp 1 * M) ^ j := by
    have hfl : (((2 * (2 * j * (mp + 1))) ^ j / j ! : ℕ) : ℝ) ≤
        (((2 * (2 * j * (mp + 1))) ^ j : ℕ) : ℝ) / (j ! : ℝ) := Nat.cast_div_le
    have hcast : (((2 * (2 * j * (mp + 1))) ^ j : ℕ) : ℝ) = (4 * M) ^ j * (j : ℝ) ^ j := by
      push_cast; rw [hM, ← mul_pow]; ring
    have hexp : (j : ℝ) ^ j / (j ! : ℝ) ≤ Real.exp (j : ℝ) :=
      Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg j) j
    have hexpj : Real.exp (j : ℝ) = Real.exp 1 ^ j := by
      rw [← Real.exp_natCast_mul]; ring_nf
    have h4M : 0 ≤ (4 * M) ^ j := by positivity
    have hmain : (((2 * (2 * j * (mp + 1))) ^ j / j ! : ℕ) : ℝ) ≤ (4 * Real.exp 1 * M) ^ j := by
      calc _ ≤ (((2 * (2 * j * (mp + 1))) ^ j : ℕ) : ℝ) / (j ! : ℝ) := hfl
        _ = (4 * M) ^ j * ((j : ℝ) ^ j / (j ! : ℝ)) := by rw [hcast]; ring
        _ ≤ (4 * M) ^ j * Real.exp 1 ^ j := by
            rw [← hexpj]; exact mul_le_mul_of_nonneg_left hexp h4M
        _ = (4 * Real.exp 1 * M) ^ j := by rw [← mul_pow]; ring
    have hj1 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    have hKEc : (KE j mp : ℝ) = ((j : ℝ) + 1) * (((2 * (2 * j * (mp + 1))) ^ j / j ! : ℕ) : ℝ) := by
      simp only [KE, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [hKEc]
    exact mul_le_mul_of_nonneg_left hmain hj1
  set X : ℝ := ((j : ℝ) + 1) * (4 * Real.exp 1 * M) ^ j with hX
  have hbase1 : 1 ≤ 4 * Real.exp 1 * M := by nlinarith
  have hX1 : 1 ≤ X := by
    have : 1 ≤ (4 * Real.exp 1 * M) ^ j := one_le_pow₀ hbase1
    have : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith
    nlinarith
  have hstep1 : ((2 * b * KE j mp : ℕ) : ℝ) + 1 ≤ 3 * (b : ℝ) * X := by
    push_cast; nlinarith
  have hpow_le : (4 * Real.exp 1 * M) ^ j ≤ (4 * Real.exp 1 * M + 2 * Real.exp 1) ^ j :=
    pow_le_pow_left₀ (by positivity) (by linarith) j
  have hstep2 : 3 * (b : ℝ) * X ≤
      (10 * ((j : ℝ) + 1) * (b : ℝ) * M) * (4 * Real.exp 1 * M + 2 * Real.exp 1) ^ j := by
    simp only [hX]
    have hj1 : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := by positivity
    have hp0 : (0 : ℝ) ≤ (4 * Real.exp 1 * M) ^ j := by positivity
    have h3 : (3 : ℝ) ≤ 10 * M := by linarith
    calc 3 * (b : ℝ) * (((j : ℝ) + 1) * (4 * Real.exp 1 * M) ^ j)
        = (3 * ((j : ℝ) + 1) * (b : ℝ)) * (4 * Real.exp 1 * M) ^ j := by ring
      _ ≤ (10 * M * ((j : ℝ) + 1) * (b : ℝ)) * (4 * Real.exp 1 * M) ^ j := by
          apply mul_le_mul_of_nonneg_right _ hp0
          have := mul_le_mul_of_nonneg_right h3 (mul_nonneg hj1 hb0)
          nlinarith
      _ ≤ (10 * M * ((j : ℝ) + 1) * (b : ℝ)) * (4 * Real.exp 1 * M + 2 * Real.exp 1) ^ j :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = _ := by ring
  have hpos : 0 < ((2 * b * KE j mp : ℕ) : ℝ) + 1 := by positivity
  have hA : 0 < 10 * ((j : ℝ) + 1) * (b : ℝ) * M := by positivity
  have hB : 0 < (4 * Real.exp 1 * M + 2 * Real.exp 1) ^ j := by positivity
  have h4 : 4 * Real.exp 1 / p = 4 * Real.exp 1 * M := by
    rw [div_eq_mul_one_div, hinvp]
  have h10 : 10 * ((j : ℝ) + 1) * (b : ℝ) / p = 10 * ((j : ℝ) + 1) * (b : ℝ) * M := by
    rw [div_eq_mul_one_div, hinvp]
  rw [h4, h10]
  calc Real.log (((2 * b * KE j mp : ℕ) : ℝ) + 1)
      ≤ Real.log ((10 * ((j : ℝ) + 1) * (b : ℝ) * M) *
          (4 * Real.exp 1 * M + 2 * Real.exp 1) ^ j) :=
        Real.log_le_log hpos (hstep1.trans hstep2)
    _ = (j : ℝ) * Real.log (4 * Real.exp 1 * M + 2 * Real.exp 1) +
          Real.log (10 * ((j : ℝ) + 1) * (b : ℝ) * M) := by
        rw [Real.log_mul hA.ne' hB.ne', Real.log_pow]; ring

/-- Paper 1 v4.3 `lem:restriction` in full: a computable constant meeting the stated
explicit bound, proved unconditionally (from `D40cMass.lem_mass_proved`). -/
theorem lem_restriction_explicit :
    ∃ k : ℕ → ℕ, Computable k ∧ DigitSums.H1A.InternalSpecs.lem_restriction_at k ∧
      ∀ (j b mp : ℕ), 2 ≤ j → 1 ≤ b →
        let p : ℝ := 1 / ((mp : ℝ) + 1)
        Real.log ((k (Nat.pair j (Nat.pair b mp)) : ℝ) + 1) ≤
          (j : ℝ) * Real.log (4 * Real.exp 1 / p + 2 * Real.exp 1) +
            Real.log (10 * ((j : ℝ) + 1) * (b : ℝ) / p) :=
  ⟨restrKE, computable_restrKE, lem_restriction_at_restrKE D40cMass.lem_mass_proved,
    fun j b mp hj hb => restrKE_log_bound j b mp hj hb⟩

end

end D40dRestriction
