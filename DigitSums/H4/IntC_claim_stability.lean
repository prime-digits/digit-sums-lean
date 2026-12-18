import Mathlib
import DigitSums.H4.IntSkeleton
import DigitSums.H4.TentLipschitz
import DigitSums.H4.DigitSumset

open Finset Polynomial
open scoped Classical

namespace H4.Int

noncomputable section

/-! ## dist1 toolkit -/

lemma claim_stability_dist1_add_int (t : ℝ) (n : ℤ) : dist1 (t + n) = dist1 t := by
  unfold dist1; rw [round_add_intCast]; push_cast; ring_nf

lemma claim_stability_dist1_sub_int (t : ℝ) (n : ℤ) : dist1 (t - n) = dist1 t := by
  have := claim_stability_dist1_add_int t (-n); push_cast at this; rwa [← sub_eq_add_neg] at this

lemma claim_stability_dist1_int (n : ℤ) : dist1 (n : ℝ) = 0 := by
  unfold dist1; rw [round_intCast]; simp

lemma claim_stability_dist1_le_abs (t : ℝ) : dist1 t ≤ |t| := by
  unfold dist1; have := round_le t 0; simpa using this

lemma claim_stability_dist1_add (s t : ℝ) : dist1 (s + t) ≤ dist1 s + dist1 t := by
  unfold dist1
  have h := round_le (s + t) (round s + round t)
  refine h.trans ?_
  push_cast
  have : s + t - ((round s : ℝ) + round t) = (s - round s) + (t - round t) := by ring
  rw [this]; exact abs_add_le _ _

lemma claim_stability_dist1_zmul (n : ℤ) (t : ℝ) : dist1 (n * t) ≤ |(n : ℝ)| * dist1 t := by
  unfold dist1
  have h := round_le ((n : ℝ) * t) (n * round t)
  refine h.trans (le_of_eq ?_)
  push_cast
  rw [← abs_mul]; ring_nf

lemma claim_stability_dist1_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    dist1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, dist1 (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (claim_stability_dist1_int 0).le
  | insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    exact (claim_stability_dist1_add _ _).trans (by linarith)

lemma claim_stability_dist1_zero : dist1 0 = 0 := by simpa using claim_stability_dist1_int 0

lemma claim_stability_ptent_pos (σ t : ℝ) (hσ : 0 < σ) (h : ptent σ t ≠ 0) : dist1 t ≤ σ := by
  by_contra hc; push_neg at hc
  apply h; unfold ptent
  have : max 0 (1 - dist1 t / σ) = 0 := by
    apply max_eq_left
    have : 1 ≤ dist1 t / σ := by rw [le_div_iff₀ hσ]; linarith
    linarith
  rw [this, mul_zero]

lemma claim_stability_ptent_eq (σ t : ℝ) : ptent σ t = ktent σ t := rfl

lemma claim_stability_ptent_nonneg (σ t : ℝ) (hσ : 0 < σ) : 0 ≤ ptent σ t := ktent_nonneg σ t hσ

/-! ## polynomial toolkit -/

lemma claim_stability_eval_bound (Q : ℤ[X]) (z : ℤ) (R : ℝ) (hR : 1 ≤ R) (hz : |(z : ℝ)| ≤ R) :
    |((Q.eval z : ℤ) : ℝ)| ≤ (∑ i ∈ range (Q.natDegree + 1), |(Q.coeff i : ℝ)|) * R ^ Q.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  push_cast
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hi' : i ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc |(z : ℝ)| ^ i ≤ R ^ i := pow_le_pow_left₀ (abs_nonneg _) hz i
    _ ≤ R ^ Q.natDegree := pow_le_pow_right₀ hR hi'

lemma claim_stability_taylor (P : ℤ[X]) (n : ℕ) (x s : ℤ) :
    (hasseDeriv n P).eval (x + s) = ∑ i ∈ range (P.natDegree + 1),
      ((n + i).choose i : ℤ) * (hasseDeriv (n + i) P).eval x * s ^ i := by
  have hdeg : (taylor x (hasseDeriv n P)).natDegree < P.natDegree + 1 := by
    rw [natDegree_taylor]
    have := natDegree_hasseDeriv_le P n
    omega
  rw [add_comm x s, ← taylor_eval, eval_eq_sum_range' hdeg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [taylor_coeff]
  have h := congrArg (fun f => f P) (hasseDeriv_comp (R := ℤ) i n)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [h, eval_smul, nsmul_eq_mul, add_comm i n]

/-! ## slots -/

lemma claim_stability_mem_slots (ct : Ctx) (τ : ℕ × ℕ × ℤ) :
    τ ∈ ct.slots ↔ 2 ≤ τ.1 ∧ τ.1 + τ.2.1 ≤ ct.d ∧ ∃ h < ct.H, ∃ F : ℕ → ℕ,
      (∀ k < τ.1 - 2, F k < ct.H) ∧
      τ.2.2 = (ct.bd.p h : ℤ) - 2 * (ct.bd.a h : ℤ) - ∑ k ∈ range (τ.1 - 2), (ct.bd.a (F k) : ℤ)
        - (τ.2.1 : ℤ) * ct.A := by
  constructor
  · intro hτ
    unfold Ctx.slots at hτ
    obtain ⟨rj, hrj, hτ⟩ := Finset.mem_biUnion.mp hτ
    split_ifs at hτ with hc
    · obtain ⟨h, hh, hτ⟩ := Finset.mem_biUnion.mp hτ
      obtain ⟨is, his, rfl⟩ := Finset.mem_image.mp hτ
      refine ⟨hc.1, hc.2, h, Finset.mem_range.mp hh,
        fun k => if hk : k < rj.1 - 2 then is ⟨k, hk⟩ else 0, ?_, ?_⟩
      · intro k hk
        dsimp only
        rw [dif_pos hk]
        exact Finset.mem_range.mp (Fintype.mem_piFinset.mp his _)
      · simp only
        congr 2
        rw [← Fin.sum_univ_eq_sum_range (fun k => (ct.bd.a (if hk : k < rj.1 - 2 then is ⟨k, hk⟩ else 0) : ℤ))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [dif_pos i.2]
    · simp at hτ
  · rintro ⟨h2, hd, h, hh, F, hF, hD⟩
    unfold Ctx.slots
    refine Finset.mem_biUnion.mpr ⟨(τ.1, τ.2.1), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]; omega
    · rw [if_pos ⟨h2, hd⟩]
      refine Finset.mem_biUnion.mpr ⟨h, Finset.mem_range.mpr hh, ?_⟩
      refine Finset.mem_image.mpr ⟨fun i => F i, ?_, ?_⟩
      · exact Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (hF _ i.2)
      · rw [Fin.sum_univ_eq_sum_range (fun k => (ct.bd.a (F k) : ℤ)), ← hD]

lemma claim_stability_desc_band (ct : Ctx) (τ : ℕ × ℕ × ℤ) (hτ : τ ∈ ct.slots) (g : ℕ)
    (hg : g < ct.H) (i : ℕ) (hd : τ.1 + i + τ.2.1 ≤ ct.d) :
    (τ.1 + i, τ.2.1, τ.2.2 - (i : ℤ) * ct.bd.a g) ∈ ct.slots := by
  obtain ⟨h2, _, h, hh, F, hF, hD⟩ := (claim_stability_mem_slots ct τ).mp hτ
  refine (claim_stability_mem_slots ct _).mpr ⟨by simp only; omega, by simp only; omega, h, hh,
    fun k => if k < τ.1 - 2 then F k else g, ?_, ?_⟩
  · intro k _
    dsimp only
    by_cases hk : k < τ.1 - 2
    · rw [if_pos hk]; exact hF k hk
    · rw [if_neg hk]; exact hg
  · simp only
    have e : τ.1 + i - 2 = (τ.1 - 2) + i := by omega
    rw [e, Finset.sum_range_add, hD]
    have h1 : ∑ k ∈ range (τ.1 - 2), (ct.bd.a (if k < τ.1 - 2 then F k else g) : ℤ)
        = ∑ k ∈ range (τ.1 - 2), (ct.bd.a (F k) : ℤ) :=
      Finset.sum_congr rfl fun k hk => by rw [if_pos (Finset.mem_range.mp hk)]
    have h2' : ∑ k ∈ range i, (ct.bd.a (if τ.1 - 2 + k < τ.1 - 2 then F (τ.1 - 2 + k) else g) : ℤ)
        = (i : ℤ) * ct.bd.a g := by
      rw [Finset.sum_congr rfl fun k _ => by rw [if_neg (by omega)]]
      simp
    rw [h1, h2']; ring

lemma claim_stability_desc_Q (ct : Ctx) (τ : ℕ × ℕ × ℤ) (hτ : τ ∈ ct.slots)
    (i : ℕ) (hd : τ.1 + (τ.2.1 + i) ≤ ct.d) :
    (τ.1, τ.2.1 + i, τ.2.2 - (i : ℤ) * ct.A) ∈ ct.slots := by
  obtain ⟨h2, _, h, hh, F, hF, hD⟩ := (claim_stability_mem_slots ct τ).mp hτ
  refine (claim_stability_mem_slots ct _).mpr ⟨h2, hd, h, hh, F, hF, ?_⟩
  simp only; rw [hD]; push_cast; ring

/-! ## digit sets -/

lemma claim_stability_range_lt (m : ℕ) : ∀ k (C : ℕ → ℕ), (∀ i < k, C i < m) →
    ∑ i ∈ range k, C i * m ^ i < m ^ k := by
  intro k
  induction k with
  | zero => intro C _; simp
  | succ k ih =>
    intro C hC
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih C (fun j hj => hC j (by omega))
    have h2 := hC k (by omega)
    have h3 : (C k + 1) * m ^ k ≤ m * m ^ k := Nat.mul_le_mul_right _ h2
    nlinarith

lemma claim_stability_digit_lt (m : ℕ) (E : Finset ℕ) (hE : ∀ x ∈ E, x < m) (k : ℕ) :
    ∀ e ∈ digitSet m E k, e < m ^ k := by
  intro e he
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
  have hc' : ∀ i, c i < m := fun i => hE _ (Fintype.mem_piFinset.mp hc i)
  set C : ℕ → ℕ := fun i => if hi : i < k then c ⟨i, hi⟩ else 0
  have hsum : ∑ i : Fin k, c i * m ^ (i : ℕ) = ∑ i ∈ range k, C i * m ^ i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => C i * m ^ i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [C, i.2]
  rw [hsum]
  exact claim_stability_range_lt m k C (fun i hi => by simp [C, hi, hc'])

lemma claim_stability_zero_mem_nfold (E : Finset ℕ) (h0 : 0 ∈ E) (r : ℕ) : 0 ∈ nfold E r := by
  induction r with
  | zero => simp [nfold]
  | succ r ih => rw [nfold_succ_eq]; exact Finset.mem_add.2 ⟨0, ih, 0, h0, by simp⟩

lemma claim_stability_nfold_sum (S : Finset ℕ) (f : ℕ → ℕ) :
    ∀ n, (∀ k < n, f k ∈ S) → ∑ k ∈ range n, f k ∈ nfold S n := by
  intro n
  induction n with
  | zero => intro _; simp [nfold]
  | succ n ih =>
    intro hf
    rw [Finset.sum_range_succ, nfold_succ_eq]
    exact Finset.mem_add.2 ⟨_, ih (fun k hk => hf k (by omega)), f n, hf n (by omega), rfl⟩

/-! ## band facts -/

lemma claim_stability_lam_pos (d : ℕ) (hd : 1 ≤ d) : 0 < lam d := by
  unfold lam; have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  positivity

lemma claim_stability_Dl_pos (d : ℕ) (hd : 1 ≤ d) (pr : Prm) (hm : 1 ≤ pr.m) : 0 < Dl d pr := by
  unfold Dl
  have := claim_stability_lam_pos d hd
  have : (0 : ℝ) < (pr.m : ℝ) ^ pr.k := pow_pos (by exact_mod_cast hm) _
  positivity

lemma claim_stability_H_bound (P : ℤ[X]) (pr : Prm) (ν : ℕ) (bd : Bands) (hB : BandsOK P pr ν bd) :
    (bd.H : ℝ) * (Dl P.natDegree pr * ν / 4) ≤ P.natDegree * ν + pr.CP := by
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
  push_cast at this
  have : (0 : ℝ) ≤ 2 * (Aex ν : ℝ) := by positivity
  linarith

lemma claim_stability_p_pos (P : ℤ[X]) (pr : Prm) (ν : ℕ) (bd : Bands) (hB : BandsOK P pr ν bd)
    (hΔ : 0 < Dl P.natDegree pr) (hν : 1 ≤ ν) (g : ℕ) (hg : g < bd.H) : 0 < bd.p g := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := (hB.2.2.2.2 g hg)
  have : (0 : ℝ) < Dl P.natDegree pr * ν / 4 := by
    have : (1 : ℝ) ≤ ν := by exact_mod_cast hν
    positivity
  have : (bd.bot g : ℝ) < bd.top g := by linarith
  have : bd.bot g < bd.top g := by exact_mod_cast this
  omega

lemma claim_stability_a_le (P : ℤ[X]) (pr : Prm) (ν : ℕ) (bd : Bands) (hB : BandsOK P pr ν bd)
    (hm : ∀ x ∈ pr.E, x < pr.m) (hm1 : 1 ≤ pr.m) (ha0 : 0 ≤ pr.a0)
    (ha2 : pr.a0 ≤ 2 * lam P.natDegree) (hl : 0 ≤ lam P.natDegree) (g : ℕ) (hg : g < bd.H) :
    (bd.a g : ℝ) ≤ 3 * lam P.natDegree * ν := by
  obtain ⟨_, _, _, _, l, _, _, e, he, e', _, _, hag⟩ := (hB.2.2.2.2 g hg)
  rw [hag]
  have hmk : (0 : ℝ) < (pr.m : ℝ) ^ pr.k := pow_pos (by exact_mod_cast hm1) _
  have helt : (e : ℝ) < (pr.m : ℝ) ^ pr.k := by
    exact_mod_cast claim_stability_digit_lt pr.m pr.E hm pr.k e he
  have h1 : (e : ℝ) / (pr.m : ℝ) ^ pr.k ≤ 1 := by rw [div_le_one hmk]; exact helt.le
  have h0 : 0 ≤ (e : ℝ) / (pr.m : ℝ) ^ pr.k := by positivity
  have hw : 0 ≤ (pr.a0 + lam P.natDegree * e / (pr.m : ℝ) ^ pr.k) * ν := by
    have : 0 ≤ lam P.natDegree * e / (pr.m : ℝ) ^ pr.k := by positivity
    positivity
  refine (Nat.floor_le hw).trans ?_
  have : lam P.natDegree * e / (pr.m : ℝ) ^ pr.k ≤ lam P.natDegree := by
    rw [mul_div_assoc]; nlinarith
  have hν : (0 : ℝ) ≤ ν := by positivity
  nlinarith

/-- separation: an inactive slot above the boundary is at distance `c0 ν` above it. -/
lemma claim_stability_sep (ct : Ctx) (hd : 3 ≤ ct.d) (hB : BandsOK ct.P ct.pr ct.ν ct.bd)
    (c0 : ℝ) (l' : ℕ) (hS : SepOK ct.d ct.pr.m ct.pr.E ct.pr.a0 c0 l') (hk : l' ≤ ct.pr.k)
    (ha1 : lam ct.d ≤ ct.pr.a0) (hm1 : 1 ≤ ct.pr.m) (hν1 : 1 ≤ ct.ν)
    (hνc : ((ct.d : ℝ) + 1) < c0 * ct.ν) :
    ∀ τ ∈ ct.slots, ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d) * ct.ν ≤ τ.2.2 →
      ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d + c0) * ct.ν ≤ τ.2.2 := by
  intro τ hτ hge
  obtain ⟨r, j, D⟩ := τ
  simp only at hge ⊢
  obtain ⟨h2, hrj, h, hh, F, hF, hD⟩ := (claim_stability_mem_slots ct _).mp hτ
  simp only at h2 hrj hF hD
  simp only [Ctx.d] at *
  have hΔ : 0 < Dl ct.P.natDegree ct.pr := claim_stability_Dl_pos _ (by omega) _ hm1
  have hlam : 0 < lam ct.P.natDegree := claim_stability_lam_pos _ (by omega)
  set m := ct.pr.m
  set k := ct.pr.k
  set ν := ct.ν
  set a0 := ct.pr.a0
  set lm := lam ct.P.natDegree
  have hmk : (0 : ℝ) < (m : ℝ) ^ k := pow_pos (by exact_mod_cast hm1) _
  have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
  -- data for every band
  have hdata : ∀ g, ∃ e : ℕ, g < ct.H → e ∈ digitSet m ct.pr.E k ∧
      (ct.bd.a g : ℝ) ≤ (a0 + lm * e / (m : ℝ) ^ k) * ν ∧
      (a0 + lm * e / (m : ℝ) ^ k) * ν - 1 < ct.bd.a g := by
    intro g
    by_cases hg : g < ct.H
    · obtain ⟨_, _, _, _, l, _, _, e, he, e', _, _, hag⟩ := (hB.2.2.2.2 g hg)
      refine ⟨e, fun _ => ⟨he, ?_, ?_⟩⟩
      · rw [hag]; apply Nat.floor_le
        exact mul_nonneg (by have : 0 ≤ lm * e / (m:ℝ)^k :=
                               div_nonneg (mul_nonneg hlam.le (Nat.cast_nonneg _)) hmk.le
                             linarith) (by positivity)
      · rw [hag]; have := Nat.lt_floor_add_one ((a0 + lm * e / (m : ℝ) ^ k) * ν); linarith
    · exact ⟨0, fun h' => absurd h' hg⟩
  choose Ee hEe using hdata
  obtain ⟨_, _, _, _, l, hl0, hl1, e, he, e', he', hph, hah⟩ := (hB.2.2.2.2 h hh)
  -- rounding of p_h
  set v := 2 * lm * (l + ((e : ℝ) - e') / (m : ℝ) ^ k) * ν with hv
  have hp0 := claim_stability_p_pos ct.P ct.pr ct.ν ct.bd hB hΔ hν1 h hh
  have hv0 : 0 ≤ v := by
    by_contra hc; push_neg at hc
    have : ct.bd.p h = 0 := by rw [hph]; exact Nat.ceil_eq_zero.mpr hc.le
    omega
  have hp1 : v ≤ ct.bd.p h := by rw [hph]; exact Nat.le_ceil _
  have hp2 : (ct.bd.p h : ℝ) < v + 1 := by rw [hph]; exact Nat.ceil_lt_add_one hv0
  -- a_h
  set w := (a0 + lm * e / (m : ℝ) ^ k) * ν with hw
  have hw0 : 0 ≤ w := by
    have : 0 ≤ lm * e / (m : ℝ) ^ k := div_nonneg (mul_nonneg hlam.le (Nat.cast_nonneg _)) hmk.le
    exact mul_nonneg (by linarith) (by positivity)
  have ha1' : (ct.bd.a h : ℝ) ≤ w := by rw [hah]; exact Nat.floor_le hw0
  have ha2' : w - 1 < (ct.bd.a h : ℝ) := by
    rw [hah]; have := Nat.lt_floor_add_one w; linarith
  -- A
  have hA0 : (0 : ℝ) ≤ 0.9 * ν := by positivity
  have hA1 : (ct.A : ℝ) ≤ 0.9 * ν := Nat.floor_le hA0
  have hA2 : 0.9 * ν - 1 < (ct.A : ℝ) := by
    have := Nat.lt_floor_add_one ((0.9 : ℝ) * ν); unfold Ctx.A Aex; linarith
  -- the sum over the other bands
  set wF : ℕ → ℝ := fun q => (a0 + lm * (Ee (F q) : ℝ) / (m : ℝ) ^ k) * ν
  have hsum1 : ∑ q ∈ range (r - 2), (ct.bd.a (F q) : ℝ) ≤ ∑ q ∈ range (r - 2), wF q :=
    Finset.sum_le_sum fun q hq => (hEe (F q) (hF q (Finset.mem_range.mp hq))).2.1
  have hsum2 : ∑ q ∈ range (r - 2), wF q - (r - 2 : ℕ) ≤ ∑ q ∈ range (r - 2), (ct.bd.a (F q) : ℝ) := by
    have : ∑ q ∈ range (r - 2), (wF q - 1) ≤ ∑ q ∈ range (r - 2), (ct.bd.a (F q) : ℝ) :=
      Finset.sum_le_sum fun q hq => (hEe (F q) (hF q (Finset.mem_range.mp hq))).2.2.le
    rw [Finset.sum_sub_distrib] at this; simpa using this
  -- σ
  set σ : ℕ := e' + e' + ∑ q ∈ range (r - 2), Ee (F q) with hσ
  have hσmem : σ ∈ nfold (digitSet m ct.pr.E k) r := by
    obtain ⟨r0, rfl⟩ : ∃ r0, r = r0 + 2 := ⟨r - 2, by omega⟩
    have h0 := claim_stability_nfold_sum (digitSet m ct.pr.E k) (fun q => Ee (F q)) r0
      (fun q hq => (hEe (F q) (hF q (by omega))).1)
    simp only [Nat.add_sub_cancel] at hσ ⊢
    rw [hσ, show r0 + 2 = r0 + 1 + 1 by ring, nfold_succ_eq, nfold_succ_eq]
    refine Finset.mem_add.2 ⟨e' + ∑ q ∈ range r0, Ee (F q), ?_, e', he', by ring⟩
    exact Finset.mem_add.2 ⟨∑ q ∈ range r0, Ee (F q), h0, e', he', by ring⟩
  have hsep := (hS k hk r j h2 hrj l hl0 hl1 σ hσmem).2
  -- value
  set V := 2 * lm * l - r * a0 - 0.9 * j - lm * (σ : ℝ) / (m : ℝ) ^ k with hV
  have hDr : (D : ℝ) = (ct.bd.p h : ℝ) - 2 * (ct.bd.a h : ℝ) - ∑ q ∈ range (r - 2), (ct.bd.a (F q) : ℝ)
      - j * ct.A := by rw [hD]; push_cast; ring
  have hsumw : ∑ q ∈ range (r - 2), wF q = ((r - 2 : ℕ) : ℝ) * a0 * ν
      + lm * ((∑ q ∈ range (r - 2), Ee (F q) : ℕ) : ℝ) / (m : ℝ) ^ k * ν := by
    simp only [wF]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_div, ← Finset.mul_sum]
    push_cast; ring
  have hr2 : ((r - 2 : ℕ) : ℝ) = r - 2 := by rw [Nat.cast_sub h2]; norm_num
  have hVν : V * ν = v - 2 * w - ∑ q ∈ range (r - 2), wF q - 0.9 * ν * j := by
    rw [hsumw, hr2, hV, hσ, hv, hw]; push_cast
    field_simp
    ring
  have hlow : V * ν ≤ D := by
    rw [hVν, hDr]
    have : (j : ℝ) * ct.A ≤ 0.9 * ν * j := by
      have : (0 : ℝ) ≤ j := by positivity
      nlinarith
    linarith
  have hup : (D : ℝ) < V * ν + (ct.P.natDegree + 1) := by
    rw [hVν, hDr]
    have hjA : 0.9 * ν * j - j ≤ (j : ℝ) * ct.A := by
      have : (0 : ℝ) ≤ j := by positivity
      nlinarith
    have hrjr : (r : ℝ) + j ≤ ct.P.natDegree := by exact_mod_cast hrj
    have : ((r - 2 : ℕ) : ℝ) + 2 + j ≤ ct.P.natDegree := by rw [hr2]; linarith
    linarith
  -- conclude
  have hνpos : (0 : ℝ) < ν := by linarith
  rcases le_abs'.mp hsep with h' | h'
  · exfalso
    have : V * ν ≤ ((ct.P.natDegree : ℝ) - r - j + r * mu ct.P.natDegree - c0) * ν :=
      mul_le_mul_of_nonneg_right (by linarith) hνpos.le
    have h3 : ((ct.P.natDegree : ℝ) - r - j + r * mu ct.P.natDegree - c0) * ν
        = ((ct.P.natDegree : ℝ) - r - j + r * mu ct.P.natDegree) * ν - c0 * ν := by ring
    linarith
  · have : ((ct.P.natDegree : ℝ) - r - j + r * mu ct.P.natDegree + c0) * ν ≤ V * ν :=
      mul_le_mul_of_nonneg_right (by linarith only [h']) hνpos.le
    linarith only [this, hlow]

/-! ## the term estimate -/

lemma claim_stability_Xr_ge (ct : Ctx) (hb : 2 ≤ ct.b) : 1 ≤ ct.Xr := by
  unfold Ctx.Xr; exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ ct.b))

lemma claim_stability_bpow (ct : Ctx) (hb : 2 ≤ ct.b) (E : ℝ) (D : ℤ) (h : E * ct.ν ≤ D) :
    ct.Xr ^ E ≤ (ct.b : ℝ) ^ D := by
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  unfold Ctx.Xr
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_intCast]
  exact Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)

lemma claim_stability_phi_int (ct : Ctx) (hb : 2 ≤ ct.b) (τ : ℕ × ℕ × ℤ) (x : ℤ) (M : ℕ)
    (hD : τ.2.2 ≤ 0) : ∃ z : ℤ, ct.phi τ x M = z := by
  unfold Ctx.phi
  have hbne : (ct.b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨t, ht⟩ : ∃ t : ℕ, τ.2.2 = -(t : ℤ) := ⟨(-τ.2.2).toNat, by omega⟩
  refine ⟨(M : ℤ) ^ τ.1 * (hasseDeriv (τ.1 + τ.2.1) ct.P).eval x * (ct.b : ℤ) ^ t, ?_⟩
  rw [ht, zpow_neg, zpow_natCast]
  push_cast
  field_simp

/-- one Taylor term `N φ_{τ'}`: integral, negligible, or controlled by the active slot `τ'`. -/
lemma claim_stability_term (ct : Ctx) (hb : 2 ≤ ct.b) (hd : 3 ≤ ct.d) (c0 : ℝ) (hΔ : 0 < ct.Δ)
    (hΔc : 20 * ct.d * ct.Δ ≤ c0)
    (hsep : ∀ τ ∈ ct.slots, ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d) * ct.ν ≤ τ.2.2 →
      ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d + c0) * ct.ν ≤ τ.2.2)
    (K : ℝ) (hK0 : 0 ≤ K) (x : ℤ)
    (hK : ∀ n ≤ ct.d, |(((hasseDeriv n ct.P).eval x : ℤ) : ℝ)| ≤ K * ct.Xr ^ ((ct.d : ℝ) - n))
    (M : ℕ) (hM : ∀ r ≤ ct.d, (M : ℝ) ^ r ≤ 2 ^ ct.d * ct.Xr ^ (mu ct.d * r))
    (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 2)
    (hgood : ∀ τ ∈ ct.active, dist1 (ct.phi τ x M) ≤ κ * ct.sig τ)
    (n i : ℕ) (hi : 1 ≤ i) (hn : n ≤ ct.d) (N : ℤ)
    (hN : |(N : ℝ)| ≤ 2 ^ (2 * ct.d) * ct.Xr ^ (i * ct.Δ / 10))
    (τ' : ℕ × ℕ × ℤ) (hn' : τ'.1 + τ'.2.1 = n + i)
    (hslot : τ'.1 + τ'.2.1 ≤ ct.d → 0 < τ'.2.2 → τ' ∈ ct.slots) :
    dist1 (N * ct.phi τ' x M) ≤ 2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K) * ct.Xr ^ (-(9 * ct.Δ))
      * ct.Xr ^ (-(10 * (n : ℝ) * ct.Δ)) := by
  set X := ct.Xr with hXdef
  have hX1 : 1 ≤ X := claim_stability_Xr_ge ct hb
  have hX0 : 0 < X := by linarith
  have hRHS : 0 ≤ 2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K) * X ^ (-(9 * ct.Δ)) * X ^ (-(10 * (n : ℝ) * ct.Δ)) := by
    positivity
  have hN0 : 0 ≤ |(N : ℝ)| := abs_nonneg _
  obtain ⟨r', j', D'⟩ := τ'
  simp only at hn' hslot ⊢
  -- case 1: beyond the degree
  by_cases hdeg : ct.d < n + i
  · have : hasseDeriv (r' + j') ct.P = 0 := hasseDeriv_eq_zero_of_lt_natDegree _ _ (by
      rw [hn']; exact hdeg)
    have hphi : ct.phi (r', j', D') x M = 0 := by unfold Ctx.phi; simp [this]
    rw [hphi, mul_zero, claim_stability_dist1_zero]; exact hRHS
  push_neg at hdeg
  -- case 2: integral
  by_cases hD : D' ≤ 0
  · obtain ⟨z, hz⟩ := claim_stability_phi_int ct hb (r', j', D') x M hD
    rw [hz, ← Int.cast_mul, claim_stability_dist1_int]; exact hRHS
  push_neg at hD
  have hτs := hslot (by omega) hD
  have hrd : r' ≤ ct.d := by omega
  -- common bound on |N|
  have hXi : X ^ (i * ct.Δ / 10) ≤ X ^ (ct.d * ct.Δ / 10) := by
    apply Real.rpow_le_rpow_of_exponent_le hX1
    have : (i : ℝ) ≤ ct.d := by exact_mod_cast (by omega : i ≤ ct.d)
    nlinarith
  by_cases hact : (D' : ℝ) < ((ct.d : ℝ) - r' - j' + r' * mu ct.d) * ct.ν
  · -- active descendant
    have hmem : (r', j', D') ∈ ct.active := by
      unfold Ctx.active; exact Finset.mem_filter.mpr ⟨hτs, hD, hact⟩
    have h1 := hgood _ hmem
    have hsig : ct.sig (r', j', D') = X ^ (-(10 * ((n : ℝ) + i) * ct.Δ)) := by
      unfold Ctx.sig; simp only
      have : (r' : ℝ) + j' = n + i := by exact_mod_cast hn'
      rw [this]
    rw [hsig] at h1
    calc dist1 (N * ct.phi (r', j', D') x M) ≤ |(N : ℝ)| * dist1 (ct.phi (r', j', D') x M) :=
          claim_stability_dist1_zmul _ _
      _ ≤ (2 ^ (2 * ct.d) * X ^ (i * ct.Δ / 10)) * (2 * X ^ (-(10 * ((n : ℝ) + i) * ct.Δ))) := by
          apply mul_le_mul hN (h1.trans _) (dist1_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right hκ (by positivity)
      _ = 2 ^ (2 * ct.d) * 2 * X ^ (i * ct.Δ / 10 + -(10 * ((n : ℝ) + i) * ct.Δ)) := by
          rw [Real.rpow_add hX0]; ring
      _ ≤ 2 ^ (2 * ct.d) * 2 * X ^ (-(9 * ct.Δ) + -(10 * (n : ℝ) * ct.Δ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.rpow_le_rpow_of_exponent_le hX1
          have : (1 : ℝ) ≤ i := by exact_mod_cast hi
          nlinarith
      _ ≤ 2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K) * X ^ (-(9 * ct.Δ)) * X ^ (-(10 * (n : ℝ) * ct.Δ)) := by
          rw [Real.rpow_add hX0, ← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : 0 ≤ (2 : ℝ) ^ ct.d * K := by positivity
          linarith
  · -- inactive: negligible by separation
    push_neg at hact
    have hbig := hsep _ hτs hact
    simp only at hbig
    have hbD := claim_stability_bpow ct hb _ _ hbig
    rw [← hXdef] at hbD
    have hEpos : 0 < X ^ ((ct.d : ℝ) - r' - j' + r' * mu ct.d + c0) := Real.rpow_pos_of_pos hX0 _
    have hphi : |ct.phi (r', j', D') x M| ≤ 2 ^ ct.d * K * X ^ (-c0) := by
      unfold Ctx.phi; simp only
      rw [abs_div, abs_mul, abs_pow, Nat.abs_cast]
      have hbpos : (0 : ℝ) < (ct.b : ℝ) ^ D' := lt_of_lt_of_le hEpos hbD
      rw [abs_of_pos hbpos, div_le_iff₀ hbpos]
      have hP := hK (r' + j') (by omega)
      have hMr := hM r' hrd
      calc (M : ℝ) ^ r' * |(((hasseDeriv (r' + j') ct.P).eval x : ℤ) : ℝ)|
          ≤ (2 ^ ct.d * X ^ (mu ct.d * r')) * (K * X ^ ((ct.d : ℝ) - ↑(r' + j'))) :=
            mul_le_mul hMr hP (abs_nonneg _) (by positivity)
        _ = 2 ^ ct.d * K * X ^ (-c0) * X ^ ((ct.d : ℝ) - r' - j' + r' * mu ct.d + c0) := by
            rw [mul_assoc (2 ^ ct.d * K), ← Real.rpow_add hX0]
            have : mu ct.d * r' + ((ct.d : ℝ) - ↑(r' + j')) = -c0 + ((ct.d : ℝ) - r' - j' + r' * mu ct.d + c0) := by
              push_cast; ring
            rw [← this, Real.rpow_add hX0]; ring
        _ ≤ 2 ^ ct.d * K * X ^ (-c0) * (ct.b : ℝ) ^ D' :=
            mul_le_mul_of_nonneg_left hbD (by positivity)
    have hc0 : X ^ (ct.d * ct.Δ / 10) * X ^ (-c0) ≤ X ^ (-(9 * ct.Δ)) * X ^ (-(10 * (n : ℝ) * ct.Δ)) := by
      rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]
      apply Real.rpow_le_rpow_of_exponent_le hX1
      have : (n : ℝ) ≤ ct.d := by exact_mod_cast hn
      have : (3 : ℝ) ≤ ct.d := by exact_mod_cast hd
      nlinarith
    calc dist1 (N * ct.phi (r', j', D') x M) ≤ |(N : ℝ) * ct.phi (r', j', D') x M| :=
          claim_stability_dist1_le_abs _
      _ = |(N : ℝ)| * |ct.phi (r', j', D') x M| := abs_mul _ _
      _ ≤ (2 ^ (2 * ct.d) * X ^ (ct.d * ct.Δ / 10)) * (2 ^ ct.d * K * X ^ (-c0)) :=
          mul_le_mul (hN.trans (mul_le_mul_of_nonneg_left hXi (by positivity))) hphi (abs_nonneg _)
            (by positivity)
      _ = 2 ^ (2 * ct.d) * (2 ^ ct.d * K) * (X ^ (ct.d * ct.Δ / 10) * X ^ (-c0)) := by ring
      _ ≤ 2 ^ (2 * ct.d) * (2 ^ ct.d * K) * (X ^ (-(9 * ct.Δ)) * X ^ (-(10 * (n : ℝ) * ct.Δ))) :=
          mul_le_mul_of_nonneg_left hc0 (by positivity)
      _ ≤ 2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K) * X ^ (-(9 * ct.Δ)) * X ^ (-(10 * (n : ℝ) * ct.Δ)) := by
          rw [mul_assoc (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K))]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith

lemma claim_stability_alg (M B P C v : ℝ) (hB : B ≠ 0) (r ρ e a : ℕ) (D : ℤ) :
    M ^ r * (C * P * (B ^ a * M ^ ρ * v) ^ e) / B ^ D
      = (C * v ^ e) * (M ^ (r + ρ * e) * P / B ^ (D - (e : ℤ) * a)) := by
  rw [zpow_sub₀ hB]
  have : B ^ ((e : ℤ) * a) = B ^ (a * e) := by
    rw [← zpow_natCast]; push_cast; ring_nf
  rw [this, mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]
  have hBD : B ^ D ≠ 0 := zpow_ne_zero _ hB
  have hBae : B ^ (a * e) ≠ 0 := pow_ne_zero _ hB
  field_simp

lemma claim_stability_choose_le (n i d : ℕ) (hn : n ≤ d) (hi : i ≤ d) :
    (((n + i).choose i : ℕ) : ℝ) ≤ 2 ^ (2 * d) := by
  have h1 : (n + i).choose i ≤ 2 ^ (n + i) := Nat.choose_le_two_pow _ _
  have h2 : 2 ^ (n + i) ≤ 2 ^ (2 * d) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast h1.trans h2

/-- one elementary shift `s = b^{a_g} M v` or `s = Q v` moves each active `φ` by `O(X^{-9Δ}) σ`
modulo one, starting from a point where all active `φ` are within `κσ` of integers. -/
lemma claim_stability_step (ct : Ctx) (hb : 2 ≤ ct.b) (hd : 3 ≤ ct.d) (c0 : ℝ) (hΔ : 0 < ct.Δ)
    (hΔc : 20 * ct.d * ct.Δ ≤ c0)
    (hsep : ∀ τ ∈ ct.slots, ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d) * ct.ν ≤ τ.2.2 →
      ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d + c0) * ct.ν ≤ τ.2.2)
    (K : ℝ) (hK0 : 0 ≤ K) (x : ℤ)
    (hK : ∀ n ≤ ct.d, |(((hasseDeriv n ct.P).eval x : ℤ) : ℝ)| ≤ K * ct.Xr ^ ((ct.d : ℝ) - n))
    (M : ℕ) (hM : ∀ r ≤ ct.d, (M : ℝ) ^ r ≤ 2 ^ ct.d * ct.Xr ^ (mu ct.d * r))
    (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 2)
    (hgood : ∀ τ ∈ ct.active, dist1 (ct.phi τ x M) ≤ κ * ct.sig τ)
    (v : ℤ) (hv : |(v : ℝ)| ≤ ct.Xr ^ (ct.Δ / 10)) (s : ℤ)
    (hs : (∃ g < ct.H, s = (ct.b : ℤ) ^ (ct.bd.a g) * M * v) ∨ s = (ct.Q : ℤ) * v) :
    ∀ τ ∈ ct.active, dist1 (ct.phi τ (x + s) M - ct.phi τ x M)
      ≤ ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ)) * ct.sig τ := by
  intro τ hτ
  set X := ct.Xr with hXdef
  have hX1 : 1 ≤ X := claim_stability_Xr_ge ct hb
  have hX0 : 0 < X := by linarith
  have hbne : (ct.b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨r, j, D⟩ := τ
  have hτs : (r, j, D) ∈ ct.slots := (Finset.mem_filter.mp hτ).1
  obtain ⟨_, hrjd, _⟩ := (claim_stability_mem_slots ct _).mp hτs
  simp only at hrjd
  have hdd : ct.d = ct.P.natDegree := rfl
  set Cst := 2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K) with hCst
  -- the Taylor expansion of the difference
  have hdiff : ct.phi (r, j, D) (x + s) M - ct.phi (r, j, D) x M
      = ∑ i ∈ range ct.P.natDegree, (M : ℝ) ^ r * ((((r + j + (i + 1)).choose (i + 1) : ℕ) : ℝ)
          * (((hasseDeriv (r + j + (i + 1)) ct.P).eval x : ℤ) : ℝ) * (s : ℝ) ^ (i + 1)) / (ct.b : ℝ) ^ D := by
    unfold Ctx.phi; simp only
    rw [claim_stability_taylor]
    push_cast
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, add_zero, pow_zero, mul_one, Nat.cast_one, one_mul]
    rw [← Finset.sum_div, ← Finset.mul_sum]
    ring
  rw [hdiff]
  refine (claim_stability_dist1_sum _ _).trans ?_
  have hsig : ct.sig (r, j, D) = X ^ (-(10 * (((r + j : ℕ)) : ℝ) * ct.Δ)) := by
    unfold Ctx.sig; push_cast; rfl
  rw [hsig]
  have hcard : (ct.d : ℝ) * Cst * X ^ (-(9 * ct.Δ)) * X ^ (-(10 * (((r + j : ℕ)) : ℝ) * ct.Δ))
      = ∑ i ∈ range ct.P.natDegree, Cst * X ^ (-(9 * ct.Δ)) * X ^ (-(10 * (((r + j : ℕ)) : ℝ) * ct.Δ)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hdd]; ring
  rw [hcard]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i + 1 ≤ ct.d := by rw [hdd]; exact Finset.mem_range.mp hi
  have hvpow : |(v : ℝ)| ^ (i + 1) ≤ X ^ (((i + 1 : ℕ) : ℝ) * ct.Δ / 10) := by
    calc |(v : ℝ)| ^ (i + 1) ≤ (X ^ (ct.Δ / 10)) ^ (i + 1) := pow_le_pow_left₀ (abs_nonneg _) hv _
      _ = X ^ (((i + 1 : ℕ) : ℝ) * ct.Δ / 10) := by
        rw [← Real.rpow_mul_natCast hX0.le]; ring_nf
  have hN : |(((((r + j + (i + 1)).choose (i + 1) : ℕ) : ℤ) * v ^ (i + 1) : ℤ) : ℝ)|
      ≤ 2 ^ (2 * ct.d) * X ^ (((i + 1 : ℕ) : ℝ) * ct.Δ / 10) := by
    have hc := claim_stability_choose_le (r + j) (i + 1) ct.d hrjd hi'
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, abs_mul, abs_pow, Nat.abs_cast]
    have h0 : (0 : ℝ) ≤ |(v : ℝ)| ^ (i + 1) := by positivity
    have h2 : (0 : ℝ) ≤ 2 ^ (2 * ct.d) := by positivity
    exact mul_le_mul hc hvpow h0 h2
  rcases hs with ⟨g, hg, rfl⟩ | rfl
  · -- band shift
    have halg := claim_stability_alg (M : ℝ) (ct.b : ℝ)
      ((((hasseDeriv (r + j + (i + 1)) ct.P).eval x : ℤ) : ℝ))
      ((((r + j + (i + 1)).choose (i + 1) : ℕ) : ℝ)) (v : ℝ) hbne r 1 (i + 1) (ct.bd.a g) D
    have hcast : (((ct.b : ℤ) ^ (ct.bd.a g) * (M : ℤ) * v : ℤ) : ℝ) = (ct.b : ℝ) ^ (ct.bd.a g) * (M : ℝ) ^ 1 * v := by
      push_cast; ring
    rw [hcast, halg]
    have hphi : (M : ℝ) ^ (r + 1 * (i + 1)) * ((((hasseDeriv (r + j + (i + 1)) ct.P).eval x : ℤ) : ℝ))
        / (ct.b : ℝ) ^ (D - ((i + 1 : ℕ) : ℤ) * (ct.bd.a g))
        = ct.phi (r + (i + 1), j, D - ((i + 1 : ℕ) : ℤ) * (ct.bd.a g)) x M := by
      unfold Ctx.phi; simp only
      rw [show r + (i + 1) + j = r + j + (i + 1) by ring, show r + 1 * (i + 1) = r + (i + 1) by ring]
    rw [hphi]
    have := claim_stability_term ct hb hd c0 hΔ hΔc hsep K hK0 x hK M hM κ hκ0 hκ hgood (r + j) (i + 1)
      (by omega) hrjd _ hN (r + (i + 1), j, D - ((i + 1 : ℕ) : ℤ) * (ct.bd.a g)) (by simp only; ring)
      (fun h1 _ => claim_stability_desc_band ct _ hτs g hg (i + 1) (by simp only at h1 ⊢; omega))
    push_cast at this ⊢
    exact this
  · -- Q shift
    have halg := claim_stability_alg (M : ℝ) (ct.b : ℝ)
      ((((hasseDeriv (r + j + (i + 1)) ct.P).eval x : ℤ) : ℝ))
      ((((r + j + (i + 1)).choose (i + 1) : ℕ) : ℝ)) (v : ℝ) hbne r 0 (i + 1) ct.A D
    have hcast : (((ct.Q : ℤ) * v : ℤ) : ℝ) = (ct.b : ℝ) ^ ct.A * (M : ℝ) ^ 0 * v := by
      unfold Ctx.Q; push_cast; ring
    rw [hcast, halg]
    have hphi : (M : ℝ) ^ (r + 0 * (i + 1)) * ((((hasseDeriv (r + j + (i + 1)) ct.P).eval x : ℤ) : ℝ))
        / (ct.b : ℝ) ^ (D - ((i + 1 : ℕ) : ℤ) * ct.A)
        = ct.phi (r, j + (i + 1), D - ((i + 1 : ℕ) : ℤ) * ct.A) x M := by
      unfold Ctx.phi; simp only
      rw [show r + (j + (i + 1)) = r + j + (i + 1) by ring, show r + 0 * (i + 1) = r by ring]
    rw [hphi]
    have := claim_stability_term ct hb hd c0 hΔ hΔc hsep K hK0 x hK M hM κ hκ0 hκ hgood (r + j) (i + 1)
      (by omega) hrjd _ hN (r, j + (i + 1), D - ((i + 1 : ℕ) : ℤ) * ct.A) (by simp only; ring)
      (fun h1 _ => claim_stability_desc_Q ct _ hτs (i + 1) (by simp only at h1 ⊢; omega))
    push_cast at this ⊢
    exact this

/-- an elementary shift at fixed `M`. -/
def claim_stability_Shift (ct : Ctx) (M : ℕ) (s : ℤ) : Prop :=
  ∃ v : ℤ, |(v : ℝ)| ≤ ct.Xr ^ (ct.Δ / 10) ∧
    ((∃ g < ct.H, s = (ct.b : ℤ) ^ (ct.bd.a g) * M * v) ∨ s = (ct.Q : ℤ) * v)

lemma claim_stability_Shift_neg (ct : Ctx) (M : ℕ) (s : ℤ) (h : claim_stability_Shift ct M s) :
    claim_stability_Shift ct M (-s) := by
  obtain ⟨v, hv, hs⟩ := h
  refine ⟨-v, by push_cast; rwa [abs_neg], ?_⟩
  rcases hs with ⟨g, hg, rfl⟩ | rfl
  · exact Or.inl ⟨g, hg, by ring⟩
  · exact Or.inr (by ring)

/-- iterating elementary shifts. -/
lemma claim_stability_chain (ct : Ctx) (hb : 2 ≤ ct.b) (hd : 3 ≤ ct.d) (c0 : ℝ) (hΔ : 0 < ct.Δ)
    (hΔc : 20 * ct.d * ct.Δ ≤ c0)
    (hsep : ∀ τ ∈ ct.slots, ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d) * ct.ν ≤ τ.2.2 →
      ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d + c0) * ct.ν ≤ τ.2.2)
    (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ z : ℤ, |(z : ℝ)| ≤ 5 * ct.Xr → ∀ n ≤ ct.d,
      |(((hasseDeriv n ct.P).eval z : ℤ) : ℝ)| ≤ K * ct.Xr ^ ((ct.d : ℝ) - n))
    (M : ℕ) (hM : ∀ r ≤ ct.d, (M : ℝ) ^ r ≤ 2 ^ ct.d * ct.Xr ^ (mu ct.d * r)) :
    ∀ L : List ℤ, (∀ s ∈ L, claim_stability_Shift ct M s) → ∀ (x : ℤ) (κ : ℝ), 0 ≤ κ →
      |(x : ℝ)| + (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ 5 * ct.Xr →
      (∀ τ ∈ ct.active, dist1 (ct.phi τ x M) ≤ κ * ct.sig τ) →
      κ + L.length * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ))) ≤ 2 →
      ∀ τ ∈ ct.active, dist1 (ct.phi τ (x + L.sum) M - ct.phi τ x M)
        ≤ L.length * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ))) * ct.sig τ := by
  set e := ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ)) with he
  have he0 : 0 ≤ e := by
    have := claim_stability_Xr_ge ct hb
    rw [he]; positivity
  intro L
  induction L with
  | nil =>
    intro _ x κ _ _ _ _ τ _
    simp [claim_stability_dist1_zero]
  | cons s L ih =>
    intro hL x κ hκ0 hx hgood hκ τ hτ
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hx hκ ⊢
    have hLsum : 0 ≤ (L.map (fun s : ℤ => |(s : ℝ)|)).sum :=
      List.sum_nonneg (fun a ha => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; exact abs_nonneg _)
    have hx0 : |(x : ℝ)| ≤ 5 * ct.Xr := by have := abs_nonneg (s : ℝ); linarith
    obtain ⟨v, hv, hs⟩ := hL s (List.mem_cons_self)
    have hLen : (0 : ℝ) ≤ L.length := by positivity
    have hstep := claim_stability_step ct hb hd c0 hΔ hΔc hsep K hK0 x (hK x hx0) M hM κ hκ0
      (by push_cast at hκ; nlinarith) hgood v hv s hs
    have hgood' : ∀ τ ∈ ct.active, dist1 (ct.phi τ (x + s) M) ≤ (κ + e) * ct.sig τ := by
      intro τ hτ
      have h1 := claim_stability_dist1_add (ct.phi τ x M) (ct.phi τ (x + s) M - ct.phi τ x M)
      rw [add_sub_cancel] at h1
      have := hstep τ hτ
      have := hgood τ hτ
      rw [← he] at *
      linarith
    have hx' : |((x + s : ℤ) : ℝ)| + (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ 5 * ct.Xr := by
      push_cast
      have := abs_add_le (x : ℝ) (s : ℝ)
      linarith
    have hih := ih (fun s' hs' => hL s' (List.mem_cons_of_mem _ hs')) (x + s) (κ + e) (by linarith) hx'
      hgood' (by push_cast at hκ; linarith) τ hτ
    have h2 := claim_stability_dist1_add (ct.phi τ (x + s + L.sum) M - ct.phi τ (x + s) M)
      (ct.phi τ (x + s) M - ct.phi τ x M)
    rw [sub_add_sub_cancel, ← add_assoc] at *
    have := hstep τ hτ
    rw [← he] at *
    push_cast
    nlinarith

lemma claim_stability_sig_pos (ct : Ctx) (hb : 2 ≤ ct.b) (τ : ℕ × ℕ × ℤ) : 0 < ct.sig τ := by
  unfold Ctx.sig; exact Real.rpow_pos_of_pos (by linarith [claim_stability_Xr_ge ct hb]) _

lemma claim_stability_W_nonneg (ct : Ctx) (hb : 2 ≤ ct.b) (w : ℝ) (hw : 0 < w) (x : ℤ) (M : ℕ) :
    0 ≤ ct.W w x M := by
  unfold Ctx.W
  exact Finset.prod_nonneg fun τ _ =>
    claim_stability_ptent_nonneg _ _ (mul_pos hw (claim_stability_sig_pos ct hb τ))

set_option maxHeartbeats 1000000 in
/-- one-sided comparison of `W` along a chain of shifts, from a point of the support. -/
lemma claim_stability_W_one (ct : Ctx) (hb : 2 ≤ ct.b) (hd : 3 ≤ ct.d) (c0 : ℝ) (hΔ : 0 < ct.Δ)
    (hΔc : 20 * ct.d * ct.Δ ≤ c0)
    (hsep : ∀ τ ∈ ct.slots, ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d) * ct.ν ≤ τ.2.2 →
      ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d + c0) * ct.ν ≤ τ.2.2)
    (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ z : ℤ, |(z : ℝ)| ≤ 5 * ct.Xr → ∀ n ≤ ct.d,
      |(((hasseDeriv n ct.P).eval z : ℤ) : ℝ)| ≤ K * ct.Xr ^ ((ct.d : ℝ) - n))
    (M : ℕ) (hM : ∀ r ≤ ct.d, (M : ℝ) ^ r ≤ 2 ^ ct.d * ct.Xr ^ (mu ct.d * r))
    (L : List ℤ) (hL : ∀ s ∈ L, claim_stability_Shift ct M s) (x : ℤ)
    (hx : |(x : ℝ)| + (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ 5 * ct.Xr)
    (hsmall : L.length * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ))) ≤ 1)
    (hW : ct.W 1 x M ≠ 0) :
    |ct.W 1 (x + L.sum) M - ct.W 1 x M| ≤ 8 ^ ct.active.card * (ct.active.card *
      (L.length * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ))))) * ct.W 4 x M := by
  set ε := L.length * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ))) with hε
  have hε0 : 0 ≤ ε := by have := claim_stability_Xr_ge ct hb; rw [hε]; positivity
  have hgood : ∀ τ ∈ ct.active, dist1 (ct.phi τ x M) ≤ 1 * ct.sig τ := by
    intro τ hτ
    unfold Ctx.W at hW
    have := (Finset.prod_ne_zero_iff.mp hW) τ hτ
    exact claim_stability_ptent_pos _ _ (by rw [one_mul]; exact claim_stability_sig_pos ct hb τ) this
  have hch := claim_stability_chain ct hb hd c0 hΔ hΔc hsep K hK0 hK M hM L hL x 1 zero_le_one hx hgood
    (by rw [← hε]; linarith)
  rw [← hε] at hch
  set δ : (ℕ × ℕ × ℤ) → ℝ := fun τ => (ct.phi τ (x + L.sum) M - ct.phi τ x M)
    - round (ct.phi τ (x + L.sum) M - ct.phi τ x M)
  have hδ : ∀ τ ∈ ct.active, |δ τ| ≤ ε * ct.sig τ := fun τ hτ => hch τ hτ
  have hA : ∀ τ, ktent (ct.sig τ) (ct.phi τ (x + L.sum) M) = ktent (ct.sig τ) (ct.phi τ x M + δ τ) := by
    intro τ
    unfold ktent
    congr 3
    have : ct.phi τ x M + δ τ = ct.phi τ (x + L.sum) M - (round (ct.phi τ (x + L.sum) M - ct.phi τ x M) : ℤ) := by
      simp only [δ]; ring
    rw [this, claim_stability_dist1_sub_int]
  unfold Ctx.W
  rw [← Finset.prod_coe_sort, ← Finset.prod_coe_sort ct.active (fun τ => ptent (1 * ct.sig τ) (ct.phi τ x M)),
    ← Finset.prod_coe_sort ct.active (fun τ => ptent (4 * ct.sig τ) (ct.phi τ x M))]
  simp only [one_mul, claim_stability_ptent_eq]
  simp only [hA]
  have hσ : ∀ τ : ct.active, 0 < ct.sig τ := fun τ => claim_stability_sig_pos ct hb τ
  have key := prod_diff_aux (Finset.univ : Finset ct.active)
    (fun τ => ktent (ct.sig τ) (ct.phi τ x M + δ τ)) (fun τ => ktent (ct.sig τ) (ct.phi τ x M))
    (fun τ => ktent (4 * ct.sig τ) (ct.phi τ x M)) (fun _ => ε)
    (fun τ => ktent_nonneg _ _ (hσ τ)) (fun τ => ktent_nonneg _ _ (hσ τ))
    (fun τ => ktent_nonneg _ _ (by linarith [hσ τ])) (fun _ => hε0)
    (fun τ => ktent_le_wide _ _ _ (hσ τ) (by
      have := hδ τ τ.2; have := hσ τ; nlinarith))
    (fun τ => by
      have := ktent_le_wide (ct.sig τ) (ct.phi τ x M) 0 (hσ τ) (by simp [(hσ τ).le])
      simpa using this)
    (fun τ => ktent_shift _ _ _ _ (hσ τ) hε0 (by linarith) (hδ τ τ.2))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at key
  exact key

set_option maxHeartbeats 1000000 in
/-- two-sided comparison (also in reverse, from the translated support). -/
lemma claim_stability_W_two (ct : Ctx) (hb : 2 ≤ ct.b) (hd : 3 ≤ ct.d) (c0 : ℝ) (hΔ : 0 < ct.Δ)
    (hΔc : 20 * ct.d * ct.Δ ≤ c0)
    (hsep : ∀ τ ∈ ct.slots, ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d) * ct.ν ≤ τ.2.2 →
      ((ct.d : ℝ) - τ.1 - τ.2.1 + τ.1 * mu ct.d + c0) * ct.ν ≤ τ.2.2)
    (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ z : ℤ, |(z : ℝ)| ≤ 5 * ct.Xr → ∀ n ≤ ct.d,
      |(((hasseDeriv n ct.P).eval z : ℤ) : ℝ)| ≤ K * ct.Xr ^ ((ct.d : ℝ) - n))
    (M : ℕ) (hM : ∀ r ≤ ct.d, (M : ℝ) ^ r ≤ 2 ^ ct.d * ct.Xr ^ (mu ct.d * r))
    (L : List ℤ) (hL : ∀ s ∈ L, claim_stability_Shift ct M s) (x : ℤ)
    (hx : |(x : ℝ)| + (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ 5 * ct.Xr)
    (hx' : |((x + L.sum : ℤ) : ℝ)| + (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ 5 * ct.Xr)
    (hsmall : L.length * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ))) ≤ 1) :
    |ct.W 1 (x + L.sum) M - ct.W 1 x M| ≤ 8 ^ ct.active.card * (ct.active.card *
      (L.length * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ)))))
        * (ct.W 4 x M + ct.W 4 (x + L.sum) M) := by
  set ε := L.length * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * ct.Xr ^ (-(9 * ct.Δ))) with hε
  have hε0 : 0 ≤ ε := by have := claim_stability_Xr_ge ct hb; rw [hε]; positivity
  have hK0' : 0 ≤ 8 ^ ct.active.card * (ct.active.card * ε) := by positivity
  have h4x := claim_stability_W_nonneg ct hb 4 (by norm_num) x M
  have h4y := claim_stability_W_nonneg ct hb 4 (by norm_num) (x + L.sum) M
  by_cases hW : ct.W 1 x M ≠ 0
  · have := claim_stability_W_one ct hb hd c0 hΔ hΔc hsep K hK0 hK M hM L hL x hx hsmall hW
    rw [← hε] at this
    calc _ ≤ _ := this
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hK0'
  push_neg at hW
  by_cases hW' : ct.W 1 (x + L.sum) M ≠ 0
  · set L' := L.map (fun s => -s) with hL'
    have hL'S : ∀ s ∈ L', claim_stability_Shift ct M s := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      exact claim_stability_Shift_neg ct M t (hL t ht)
    have hneg : ∀ L0 : List ℤ, (L0.map (fun s => -s)).sum = -L0.sum := by
      intro L0; induction L0 with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have hsum : L'.sum = -L.sum := by rw [hL']; exact hneg L
    have habs : (L'.map (fun s : ℤ => |(s : ℝ)|)).sum = (L.map (fun s : ℤ => |(s : ℝ)|)).sum := by
      rw [hL', List.map_map]; congr 1; apply List.map_congr_left; intro a _; simp
    have hlen : L'.length = L.length := by rw [hL', List.length_map]
    have := claim_stability_W_one ct hb hd c0 hΔ hΔc hsep K hK0 hK M hM L' hL'S (x + L.sum)
      (by rw [habs]; exact hx') (by rw [hlen]; exact hsmall) hW'
    rw [hsum, hlen, ← hε, add_neg_cancel_right] at this
    rw [abs_sub_comm]
    calc _ ≤ _ := this
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hK0'
  push_neg at hW'
  rw [hW, hW', sub_self, abs_zero]
  positivity

/-- summing a nonnegative function supported on `[0, N)` over a translate. -/
lemma claim_stability_sum_shift (f : ℤ → ℝ) (hf0 : ∀ z, 0 ≤ f z) (N : ℕ)
    (hf : ∀ z, ¬ (0 ≤ z ∧ z < (N : ℤ)) → f z = 0) (I : Finset ℤ) (S : ℤ) :
    ∑ x ∈ I, f (x + S) ≤ ∑ z ∈ Finset.Ico (0 : ℤ) N, f z := by
  calc ∑ x ∈ I, f (x + S) = ∑ x ∈ I.filter (fun x => 0 ≤ x + S ∧ x + S < (N : ℤ)), f (x + S) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs with h
        · rfl
        · exact hf _ h
    _ = ∑ z ∈ (I.filter (fun x => 0 ≤ x + S ∧ x + S < (N : ℤ))).image (· + S), f z := by
        rw [Finset.sum_image]; intro a _ b _ h; simpa using h
    _ ≤ ∑ z ∈ Finset.Ico (0 : ℤ) N, f z := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro z hz
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
          have := (Finset.mem_filter.mp hx).2
          exact Finset.mem_Ico.mpr this
        · intro z _ _; exact hf0 z

lemma claim_stability_Ico_range (g : ℤ → ℝ) (N : ℕ) :
    ∑ z ∈ Finset.Ico (0 : ℤ) N, g z = ∑ n ∈ Finset.range N, g n := by
  have : Finset.Ico (0 : ℤ) N = (Finset.range N).map ⟨(Nat.cast : ℕ → ℤ), Nat.cast_injective⟩ := by
    ext z
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro h; exact ⟨z.toNat, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega
  rw [this, Finset.sum_map]
  rfl

/-- at fixed `M`: interior comparison plus the two endpoint strips. -/
lemma claim_stability_perM (ct : Ctx) (hb : 2 ≤ ct.b) (M : ℕ) (S : ℤ) (Smax Kε : ℝ) (hKε : 0 ≤ Kε)
    (hS : |(S : ℝ)| ≤ Smax)
    (hint : ∀ x : ℤ, 0 ≤ x → x < 4 * (ct.Xn : ℤ) → 0 ≤ x + S → x + S < 4 * (ct.Xn : ℤ) →
      |ct.W 1 (x + S) M - ct.W 1 x M| ≤ Kε * (ct.W 4 x M + ct.W 4 (x + S) M)) :
    ∑ x ∈ Finset.Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), |ct.Wext 1 (x + S) M - ct.Wext 1 x M|
      ≤ 2 * ∑ z ∈ Finset.Ico (0 : ℤ) (4 * ct.Xn : ℕ), (Kε * ct.W 4 z M +
          (if (z : ℝ) < Smax ∨ 4 * (ct.Xn : ℝ) - Smax ≤ z then ct.W 1 z M else 0)) := by
  set N : ℕ := 4 * ct.Xn
  have hN : (N : ℤ) = 4 * (ct.Xn : ℤ) := by simp [N]
  have hNr : ((N : ℤ) : ℝ) = 4 * (ct.Xn : ℝ) := by simp [N]
  set st : ℤ → ℝ := fun z => if (z : ℝ) < Smax ∨ 4 * (ct.Xn : ℝ) - Smax ≤ z then ct.W 1 z M else 0
  have hst0 : ∀ z, 0 ≤ st z := fun z => by
    simp only [st]; split_ifs
    · exact claim_stability_W_nonneg ct hb 1 one_pos z M
    · exact le_refl _
  set f : ℤ → ℝ := fun z => if 0 ≤ z ∧ z < (N : ℤ) then Kε * ct.W 4 z M + st z else 0
  have hf0 : ∀ z, 0 ≤ f z := fun z => by
    simp only [f]; split_ifs
    · have := claim_stability_W_nonneg ct hb 4 (by norm_num) z M
      have := hst0 z
      positivity
    · exact le_refl _
  have hfz : ∀ z, ¬ (0 ≤ z ∧ z < (N : ℤ)) → f z = 0 := fun z h => by simp only [f]; rw [if_neg h]
  have hSabs := abs_le.mp hS
  have hpt : ∀ x : ℤ, |ct.Wext 1 (x + S) M - ct.Wext 1 x M| ≤ f x + f (x + S) := by
    intro x
    have hW1x := claim_stability_W_nonneg ct hb 1 one_pos x M
    have hW1y := claim_stability_W_nonneg ct hb 1 one_pos (x + S) M
    have hW4x := claim_stability_W_nonneg ct hb 4 (by norm_num) x M
    have hW4y := claim_stability_W_nonneg ct hb 4 (by norm_num) (x + S) M
    have hfx := hf0 x
    have hfy := hf0 (x + S)
    unfold Ctx.Wext
    by_cases h1 : 0 ≤ x ∧ x < 4 * (ct.Xn : ℤ) <;> by_cases h2 : 0 ≤ x + S ∧ x + S < 4 * (ct.Xn : ℤ)
    · rw [if_pos h1, if_pos h2]
      have e1 : f x = Kε * ct.W 4 x M + st x := by simp only [f]; rw [if_pos (by rw [hN]; exact h1)]
      have e2 : f (x + S) = Kε * ct.W 4 (x + S) M + st (x + S) := by
        simp only [f]; rw [if_pos (by rw [hN]; exact h2)]
      have := hint x h1.1 h1.2 h2.1 h2.2
      have := hst0 x; have := hst0 (x + S)
      rw [e1, e2]; nlinarith
    · rw [if_pos h1, if_neg h2, zero_sub, abs_neg, abs_of_nonneg hW1x]
      have e1 : f x = Kε * ct.W 4 x M + st x := by simp only [f]; rw [if_pos (by rw [hN]; exact h1)]
      have hs : st x = ct.W 1 x M := by
        simp only [st]; rw [if_pos]
        have hx0 : (0 : ℝ) ≤ x := by exact_mod_cast h1.1
        rcases not_and_or.mp h2 with h | h
        · left; push_neg at h
          have : ((x + S : ℤ) : ℝ) < 0 := by exact_mod_cast h
          push_cast at this; linarith
        · right; push_neg at h
          have : (4 * (ct.Xn : ℤ) : ℝ) ≤ ((x + S : ℤ) : ℝ) := by exact_mod_cast h
          push_cast at this; linarith
      rw [e1, hs]
      have : 0 ≤ Kε * ct.W 4 x M := by positivity
      linarith
    · rw [if_neg h1, if_pos h2, sub_zero, abs_of_nonneg hW1y]
      have e2 : f (x + S) = Kε * ct.W 4 (x + S) M + st (x + S) := by
        simp only [f]; rw [if_pos (by rw [hN]; exact h2)]
      have hs : st (x + S) = ct.W 1 (x + S) M := by
        simp only [st]; rw [if_pos]
        push_cast
        rcases not_and_or.mp h1 with h | h
        · left; push_neg at h
          have : (x : ℝ) < 0 := by exact_mod_cast h
          linarith
        · right; push_neg at h
          have : (4 * (ct.Xn : ℤ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
          push_cast at this; linarith
      rw [e2, hs]
      have : 0 ≤ Kε * ct.W 4 (x + S) M := by positivity
      linarith
    · rw [if_neg h1, if_neg h2, sub_zero, abs_zero]; linarith
  calc ∑ x ∈ Finset.Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), |ct.Wext 1 (x + S) M - ct.Wext 1 x M|
      ≤ ∑ x ∈ Finset.Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), (f (x + 0) + f (x + S)) :=
        Finset.sum_le_sum fun x _ => by rw [add_zero]; exact hpt x
    _ = ∑ x ∈ Finset.Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), f (x + 0)
          + ∑ x ∈ Finset.Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), f (x + S) := Finset.sum_add_distrib
    _ ≤ ∑ z ∈ Finset.Ico (0 : ℤ) N, f z + ∑ z ∈ Finset.Ico (0 : ℤ) N, f z :=
        add_le_add (claim_stability_sum_shift f hf0 N hfz _ 0) (claim_stability_sum_shift f hf0 N hfz _ S)
    _ = 2 * ∑ z ∈ Finset.Ico (0 : ℤ) N, (Kε * ct.W 4 z M + st z) := by
        rw [← two_mul]; congr 1
        refine Finset.sum_congr rfl fun z hz => ?_
        simp only [f]; rw [if_pos (Finset.mem_Ico.mp hz)]

/-! ## averaging lemmas -/

lemma claim_stability_partA (N : ℕ) (f : ℕ → ℝ) (Z4 Z : ℝ) (hZ : 1 ≤ Z) (hZ4 : Z4 ≤ Z) (B : ℝ)
    (h : ((N : ℝ))⁻¹ * ∑ x ∈ range N, (f x - Z4) ^ 2 ≤ B) :
    Z⁻¹ * (((N : ℝ))⁻¹ * ∑ x ∈ range N, f x) ≤ 1 + Real.sqrt B := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp; positivity
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set g : ℕ → ℝ := fun x => f x - Z4
  have hCS := sq_sum_le_card_mul_sum_sq (s := Finset.range N) (f := g)
  simp only [Finset.card_range] at hCS
  have hm : (((N : ℝ))⁻¹ * ∑ x ∈ range N, g x) ^ 2 ≤ B := by
    refine le_trans ?_ h
    rw [mul_pow]
    calc ((N : ℝ))⁻¹ ^ 2 * (∑ x ∈ range N, g x) ^ 2
        ≤ ((N : ℝ))⁻¹ ^ 2 * ((N : ℝ) * ∑ x ∈ range N, g x ^ 2) :=
          mul_le_mul_of_nonneg_left hCS (by positivity)
      _ = ((N : ℝ))⁻¹ * ∑ x ∈ range N, (f x - Z4) ^ 2 := by simp only [g]; field_simp
  have hs := Real.abs_le_sqrt hm
  have hmean : ((N : ℝ))⁻¹ * ∑ x ∈ range N, f x = Z4 + ((N : ℝ))⁻¹ * ∑ x ∈ range N, g x := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    ring
  rw [hmean]
  have h1 : Z4 + ((N : ℝ))⁻¹ * ∑ x ∈ range N, g x ≤ Z + Real.sqrt B := by
    have := (abs_le.mp hs).2; linarith
  have hZpos : 0 < Z := by linarith
  have hsq := Real.sqrt_nonneg B
  calc Z⁻¹ * (Z4 + ((N : ℝ))⁻¹ * ∑ x ∈ range N, g x) ≤ Z⁻¹ * (Z + Real.sqrt B) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 + Z⁻¹ * Real.sqrt B := by field_simp
    _ ≤ 1 + Real.sqrt B := by
        have : Z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZ
        nlinarith

lemma claim_stability_strip_card (N : ℕ) (Smax : ℝ) (h0 : 0 ≤ Smax) :
    (((range N).filter (fun z : ℕ => (z : ℝ) < Smax ∨ (N : ℝ) - Smax ≤ z)).card : ℝ) ≤ 2 * Smax + 2 := by
  set c := ⌈Smax⌉₊
  have hsub : (range N).filter (fun z : ℕ => (z : ℝ) < Smax ∨ (N : ℝ) - Smax ≤ z)
      ⊆ range c ∪ Finset.Ico (N - c) N := by
    intro z hz
    obtain ⟨hzN, hz⟩ := Finset.mem_filter.mp hz
    have hzN := Finset.mem_range.mp hzN
    rcases hz with h | h
    · apply Finset.mem_union_left
      have : (z : ℝ) < c := lt_of_lt_of_le h (Nat.le_ceil _)
      exact Finset.mem_range.mpr (by exact_mod_cast this)
    · apply Finset.mem_union_right
      have : (N : ℝ) ≤ z + c := by have := Nat.le_ceil Smax; linarith
      have : N ≤ z + c := by exact_mod_cast this
      exact Finset.mem_Ico.mpr ⟨by omega, hzN⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (range c) (Finset.Ico (N - c) N)
  have h3 : (Finset.Ico (N - c) N).card ≤ c := by rw [Nat.card_Ico]; omega
  have h4 : ((range c ∪ Finset.Ico (N - c) N).card : ℝ) ≤ 2 * c := by
    have : (range c ∪ Finset.Ico (N - c) N).card ≤ 2 * c := by
      rw [Finset.card_range] at h2; omega
    exact_mod_cast this
  have h5 : (c : ℝ) < Smax + 1 := Nat.ceil_lt_add_one h0
  have h6 : ((((range N).filter (fun z : ℕ => (z : ℝ) < Smax ∨ (N : ℝ) - Smax ≤ z)).card : ℕ) : ℝ)
      ≤ ((range c ∪ Finset.Ico (N - c) N).card : ℝ) := by exact_mod_cast h1
  linarith

lemma claim_stability_slots_card (ct : Ctx) (Hn : ℕ) (hH : ct.H ≤ Hn) :
    ct.active.card ≤ (ct.d + 1) ^ 2 * (Hn + 1) ^ ct.d := by
  refine (Finset.card_filter_le _ _).trans ?_
  unfold Ctx.slots
  refine (Finset.card_biUnion_le).trans ?_
  have : ∀ rj ∈ (range (ct.d + 1)) ×ˢ (range (ct.d + 1)),
      (if 2 ≤ rj.1 ∧ rj.1 + rj.2 ≤ ct.d then
        (Finset.range ct.H).biUnion fun h =>
          (Fintype.piFinset fun _ : Fin (rj.1 - 2) => Finset.range ct.H).image fun is =>
            (rj.1, rj.2, (ct.bd.p h : ℤ) - 2 * (ct.bd.a h : ℤ) - ∑ i, (ct.bd.a (is i) : ℤ)
              - (rj.2 : ℤ) * ct.A)
      else ∅).card ≤ (Hn + 1) ^ ct.d := by
    intro rj _
    split_ifs with hc
    · refine (Finset.card_biUnion_le).trans ?_
      have : ∀ h ∈ range ct.H, ((Fintype.piFinset fun _ : Fin (rj.1 - 2) => Finset.range ct.H).image
          fun is => (rj.1, rj.2, (ct.bd.p h : ℤ) - 2 * (ct.bd.a h : ℤ) - ∑ i, (ct.bd.a (is i) : ℤ)
              - (rj.2 : ℤ) * ct.A)).card ≤ (Hn + 1) ^ (rj.1 - 2) := by
        intro h _
        refine Finset.card_image_le.trans ?_
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ, Fintype.card_fin]
        exact Nat.pow_le_pow_left (by omega) _
      refine (Finset.sum_le_sum this).trans ?_
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      calc ct.H * (Hn + 1) ^ (rj.1 - 2) ≤ (Hn + 1) * (Hn + 1) ^ (rj.1 - 2) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (Hn + 1) ^ (rj.1 - 2 + 1) := by ring
        _ ≤ (Hn + 1) ^ ct.d := Nat.pow_le_pow_right (by omega) (by omega)
    · simp
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, Finset.card_product, Finset.card_range, smul_eq_mul]
  ring_nf; exact le_refl _

lemma claim_stability_eval_bound' (Q : ℤ[X]) (D : ℕ) (hQ : Q.natDegree ≤ D) (z : ℤ) (R : ℝ) (hR : 1 ≤ R)
    (hz : |(z : ℝ)| ≤ R) :
    |((Q.eval z : ℤ) : ℝ)| ≤ (∑ i ∈ range (D + 1), |(Q.coeff i : ℝ)|) * R ^ D := by
  rw [Polynomial.eval_eq_sum_range' (by omega : Q.natDegree < D + 1)]
  push_cast
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_pow]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hi' : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc |(z : ℝ)| ^ i ≤ R ^ i := pow_le_pow_left₀ (abs_nonneg _) hz i
    _ ≤ R ^ D := pow_le_pow_right₀ hR hi'

/-- the constant bounding `|P_n|` on `|z| ≤ 5X`. -/
def claim_stability_Kc (P : ℤ[X]) : ℝ :=
  5 ^ P.natDegree * ∑ n ∈ range (P.natDegree + 1), ∑ i ∈ range (P.natDegree + 1),
    |((hasseDeriv n P).coeff i : ℝ)|

lemma claim_stability_Kc_nonneg (P : ℤ[X]) : 0 ≤ claim_stability_Kc P := by
  unfold claim_stability_Kc; positivity

lemma claim_stability_hK (ct : Ctx) (hb : 2 ≤ ct.b) :
    ∀ z : ℤ, |(z : ℝ)| ≤ 5 * ct.Xr → ∀ n ≤ ct.d,
      |(((hasseDeriv n ct.P).eval z : ℤ) : ℝ)| ≤ claim_stability_Kc ct.P * ct.Xr ^ ((ct.d : ℝ) - n) := by
  intro z hz n hn
  have hX1 := claim_stability_Xr_ge ct hb
  have hdd : ct.d = ct.P.natDegree := rfl
  have hdeg : (hasseDeriv n ct.P).natDegree ≤ ct.d - n := by
    have := natDegree_hasseDeriv_le ct.P n; rw [hdd]; exact this
  have h1 := claim_stability_eval_bound' (hasseDeriv n ct.P) (ct.d - n) hdeg z (5 * ct.Xr) (by linarith) hz
  refine h1.trans ?_
  have hc0 : 0 ≤ ∑ i ∈ range (ct.d - n + 1), |((hasseDeriv n ct.P).coeff i : ℝ)| := by positivity
  have hc1 : ∑ i ∈ range (ct.d - n + 1), |((hasseDeriv n ct.P).coeff i : ℝ)|
      ≤ ∑ m ∈ range (ct.P.natDegree + 1), ∑ i ∈ range (ct.P.natDegree + 1),
          |((hasseDeriv m ct.P).coeff i : ℝ)| := by
    calc ∑ i ∈ range (ct.d - n + 1), |((hasseDeriv n ct.P).coeff i : ℝ)|
        ≤ ∑ i ∈ range (ct.P.natDegree + 1), |((hasseDeriv n ct.P).coeff i : ℝ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ (le_trans (Nat.sub_le _ _) (le_of_eq hdd))))
            (fun _ _ _ => abs_nonneg _)
      _ ≤ _ := Finset.single_le_sum (f := fun m => ∑ i ∈ range (ct.P.natDegree + 1),
            |((hasseDeriv m ct.P).coeff i : ℝ)|) (fun _ _ => by positivity)
            (Finset.mem_range.mpr (by rw [← hdd]; omega))
  have hp : (5 * ct.Xr) ^ (ct.d - n) ≤ 5 ^ ct.P.natDegree * ct.Xr ^ ((ct.d : ℝ) - n) := by
    rw [mul_pow, ← Real.rpow_natCast ct.Xr, Nat.cast_sub hn]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by rw [← hdd]; omega)
  unfold claim_stability_Kc
  calc (∑ i ∈ range (ct.d - n + 1), |((hasseDeriv n ct.P).coeff i : ℝ)|) * (5 * ct.Xr) ^ (ct.d - n)
      ≤ (∑ m ∈ range (ct.P.natDegree + 1), ∑ i ∈ range (ct.P.natDegree + 1),
          |((hasseDeriv m ct.P).coeff i : ℝ)|) * (5 ^ ct.P.natDegree * ct.Xr ^ ((ct.d : ℝ) - n)) :=
        mul_le_mul hc1 hp (by positivity) (by positivity)
    _ = _ := by ring

lemma claim_stability_hM (ct : Ctx) (hb : 2 ≤ ct.b) (M : ℕ) (hM : M ∈ ct.Mset) :
    ∀ r ≤ ct.d, (M : ℝ) ^ r ≤ 2 ^ ct.d * ct.Xr ^ (mu ct.d * r) := by
  intro r hr
  have hX1 := claim_stability_Xr_ge ct hb
  have hM2 : (M : ℝ) ≤ 2 * ct.Xr ^ mu ct.d := by
    have := (Finset.mem_Icc.mp hM).2
    have h0 : 0 ≤ 2 * ct.Xr ^ mu ct.d := by positivity
    exact (Nat.le_floor_iff h0).mp this
  calc (M : ℝ) ^ r ≤ (2 * ct.Xr ^ mu ct.d) ^ r := pow_le_pow_left₀ (by positivity) hM2 r
    _ = 2 ^ r * ct.Xr ^ (mu ct.d * r) := by rw [mul_pow, Real.rpow_mul_natCast (by linarith)]
    _ ≤ 2 ^ ct.d * ct.Xr ^ (mu ct.d * r) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) (by positivity)

/-! ## the shift list -/

lemma claim_stability_bpow_le (ct : Ctx) (hb : 2 ≤ ct.b) (t : ℕ) (α : ℝ) (h : (t : ℝ) ≤ α * ct.ν) :
    (ct.b : ℝ) ^ t ≤ ct.Xr ^ α := by
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  unfold Ctx.Xr
  rw [← Real.rpow_natCast (ct.b : ℝ) t, ← Real.rpow_natCast (ct.b : ℝ) ct.ν, ← Real.rpow_mul (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)

lemma claim_stability_lam_le (d : ℕ) (hd : 3 ≤ d) : lam d ≤ 1 / 3000 := by
  unfold lam
  have : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

lemma claim_stability_mu_le (d : ℕ) (hd : 3 ≤ d) : mu d ≤ 0.05 := by
  unfold mu; split_ifs
  · norm_num
  · have := claim_stability_lam_le d hd; linarith

lemma claim_stability_list (ct : Ctx) (hb : 2 ≤ ct.b) (hd : 3 ≤ ct.d)
    (hB : BandsOK ct.P ct.pr ct.ν ct.bd) (hEm : ∀ x ∈ ct.pr.E, x < ct.pr.m) (hm1 : 1 ≤ ct.pr.m)
    (ha1 : lam ct.d ≤ ct.pr.a0) (ha2 : ct.pr.a0 ≤ 2 * lam ct.d) (hΔle : ct.Δ ≤ 2 * lam ct.d)
    (hΔ0 : 0 ≤ ct.Δ)
    (M : ℕ) (hM : M ∈ ct.Mset) (u : Fin ct.H → ℕ → ℤ) (y : ℕ → ℤ)
    (hu : ∀ h M, (|u h M| : ℝ) ≤ ct.Xr ^ (ct.Δ / 10)) (hy : ∀ M, (|y M| : ℝ) ≤ ct.Xr ^ (ct.Δ / 10)) :
    ∃ L : List ℤ, (∀ s ∈ L, claim_stability_Shift ct M s) ∧
      L.sum = ∑ h : Fin ct.H, ct.q h M * u h M + (ct.Q : ℤ) * y M ∧ L.length = ct.H + 1 ∧
      (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ 2 * ((ct.H : ℝ) + 1) * ct.Xr ^ (0.95 : ℝ) := by
  have hX1 := claim_stability_Xr_ge ct hb
  have hX0 : 0 < ct.Xr := by linarith
  have hlam0 : 0 < lam ct.d := claim_stability_lam_pos _ (by omega)
  have hlam1 := claim_stability_lam_le ct.d hd
  have hmu := claim_stability_mu_le ct.d hd
  have hMb : (M : ℝ) ≤ 2 * ct.Xr ^ mu ct.d := by
    have := (Finset.mem_Icc.mp hM).2
    have h0 : 0 ≤ 2 * ct.Xr ^ mu ct.d := by positivity
    exact (Nat.le_floor_iff h0).mp this
  refine ⟨List.ofFn (fun h : Fin ct.H => ct.q h M * u h M) ++ [(ct.Q : ℤ) * y M], ?_, ?_, ?_, ?_⟩
  · intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨h, rfl⟩ := List.mem_ofFn.mp hs
      exact ⟨u h M, hu h M, Or.inl ⟨h, h.2, by unfold Ctx.q; push_cast; ring⟩⟩
    · rw [List.mem_singleton] at hs
      exact ⟨y M, hy M, Or.inr hs⟩
  · rw [List.sum_append, List.sum_ofFn, List.sum_singleton]
  · simp
  · rw [List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hband : ∀ h : Fin ct.H, |((ct.q h M * u h M : ℤ) : ℝ)| ≤ 2 * ct.Xr ^ (0.95 : ℝ) := by
      intro h
      have ha := claim_stability_a_le ct.P ct.pr ct.ν ct.bd hB hEm hm1 (by linarith) ha2 hlam0.le h h.2
      have hbp := claim_stability_bpow_le ct hb (ct.bd.a h) (3 * lam ct.d) (by
        have := ha; unfold Ctx.d; linarith)
      unfold Ctx.q
      push_cast
      rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
      calc (ct.b : ℝ) ^ (ct.bd.a h) * (M : ℝ) * |(u h M : ℝ)|
          ≤ ct.Xr ^ (3 * lam ct.d) * (2 * ct.Xr ^ mu ct.d) * ct.Xr ^ (ct.Δ / 10) :=
            mul_le_mul (mul_le_mul hbp hMb (by positivity) (by positivity)) (hu h M) (abs_nonneg _)
              (by positivity)
        _ = 2 * ct.Xr ^ (3 * lam ct.d + mu ct.d + ct.Δ / 10) := by
            rw [Real.rpow_add hX0, Real.rpow_add hX0]; ring
        _ ≤ 2 * ct.Xr ^ (0.95 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply Real.rpow_le_rpow_of_exponent_le hX1
            linarith
    have hQ : |(((ct.Q : ℤ) * y M : ℤ) : ℝ)| ≤ 2 * ct.Xr ^ (0.95 : ℝ) := by
      have hA : (ct.A : ℝ) ≤ 0.9 * ct.ν := Nat.floor_le (by positivity)
      have hbp := claim_stability_bpow_le ct hb ct.A 0.9 hA
      unfold Ctx.Q
      push_cast
      rw [abs_mul, abs_pow, Nat.abs_cast]
      calc (ct.b : ℝ) ^ ct.A * |(y M : ℝ)| ≤ ct.Xr ^ (0.9 : ℝ) * ct.Xr ^ (ct.Δ / 10) :=
            mul_le_mul hbp (hy M) (abs_nonneg _) (by positivity)
        _ = ct.Xr ^ ((0.9 : ℝ) + ct.Δ / 10) := by rw [Real.rpow_add hX0]
        _ ≤ 1 * ct.Xr ^ (0.95 : ℝ) := by
            rw [one_mul]; apply Real.rpow_le_rpow_of_exponent_le hX1; linarith
        _ ≤ 2 * ct.Xr ^ (0.95 : ℝ) := by
            apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    calc ∑ h : Fin ct.H, |((ct.q h M * u h M : ℤ) : ℝ)| + |(((ct.Q : ℤ) * y M : ℤ) : ℝ)|
        ≤ ∑ h : Fin ct.H, 2 * ct.Xr ^ (0.95 : ℝ) + 2 * ct.Xr ^ (0.95 : ℝ) :=
          add_le_add (Finset.sum_le_sum fun h _ => hband h) hQ
      _ = 2 * ((ct.H : ℝ) + 1) * ct.Xr ^ (0.95 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ## one scale -/

set_option maxHeartbeats 2000000 in
lemma claim_stability_main (ct : Ctx) (hb : 2 ≤ ct.b) (hd : 3 ≤ ct.d)
    (hB : BandsOK ct.P ct.pr ct.ν ct.bd)
    (c0 : ℝ) (l' : ℕ) (hS : SepOK ct.d ct.pr.m ct.pr.E ct.pr.a0 c0 l') (hk : l' ≤ ct.pr.k)
    (ha1 : lam ct.d ≤ ct.pr.a0) (ha2 : ct.pr.a0 ≤ 2 * lam ct.d) (hEm : ∀ x ∈ ct.pr.E, x < ct.pr.m)
    (hm1 : 1 ≤ ct.pr.m) (hΔ : 0 < ct.Δ) (hΔle : ct.Δ ≤ 2 * lam ct.d) (hΔc : 20 * ct.d * ct.Δ ≤ c0)
    (Hn : ℕ) (hHn : ct.H ≤ Hn)
    (hν1 : 1 ≤ ct.ν) (hνc : ((ct.d : ℝ) + 1) < c0 * ct.ν)
    (hsmall : ((Hn : ℝ) + 1) * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * claim_stability_Kc ct.P))
      * ct.Xr ^ (-(9 * ct.Δ))) ≤ 1)
    (hSX : 2 * ((Hn : ℝ) + 1) * ct.Xr ^ (0.95 : ℝ) ≤ ct.Xr)
    (B : ℝ) (h4 : ((4 * ct.Xn : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (4 * ct.Xn),
          ((ct.Mset.card : ℝ)⁻¹ * ∑ M ∈ ct.Mset, ct.W 4 x M - ct.Z 4) ^ 2 ≤ B)
    (hZ4 : ct.Z 4 ≤ ct.Z 1) (hZ1 : 1 ≤ ct.Z 1)
    (Bm : ℝ) (hmass : ∑ x ∈ Finset.range (4 * ct.Xn),
        |∑ M ∈ ct.Mset, ct.jw x M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹| ≤ Bm)
    (u : Fin ct.H → ℕ → ℤ) (y : ℕ → ℤ)
    (hu : ∀ h M, (|u h M| : ℝ) ≤ ct.Xr ^ (ct.Δ / 10)) (hy : ∀ M, (|y M| : ℝ) ≤ ct.Xr ^ (ct.Δ / 10)) :
    ∑ x ∈ Finset.Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), ∑ M ∈ ct.Mset,
        |ct.Wext 1 (x + ∑ h : Fin ct.H, ct.q h M * u h M + (ct.Q : ℤ) * y M) M - ct.Wext 1 x M|
          / ct.Z 1 / (4 * (ct.Xn : ℝ) * ct.Mset.card)
      ≤ 2 * (8 ^ ((ct.d + 1) ^ 2 * (Hn + 1) ^ ct.d) * (((ct.d + 1) ^ 2 * (Hn + 1) ^ ct.d : ℕ) *
          (((Hn : ℝ) + 1) * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * claim_stability_Kc ct.P))
            * ct.Xr ^ (-(9 * ct.Δ)))))) * (1 + Real.sqrt B)
        + 2 * ((2 * (2 * ((Hn : ℝ) + 1) * ct.Xr ^ (0.95 : ℝ)) + 2) / (4 * ct.Xr) + Bm) := by
  set X := ct.Xr with hXdef
  have hX1 : 1 ≤ X := claim_stability_Xr_ge ct hb
  have hX0 : 0 < X := by linarith
  have hXn : (ct.Xn : ℝ) = X := by rw [hXdef]; unfold Ctx.Xn Ctx.Xr; push_cast; rfl
  set K := claim_stability_Kc ct.P
  have hK0 : 0 ≤ K := claim_stability_Kc_nonneg _
  set e := ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * K)) * X ^ (-(9 * ct.Δ)) with he
  have he0 : 0 ≤ e := by rw [he]; positivity
  set Nc : ℕ := (ct.d + 1) ^ 2 * (Hn + 1) ^ ct.d
  set Kε := 8 ^ Nc * ((Nc : ℝ) * (((Hn : ℝ) + 1) * e)) with hKε
  have hKε0 : 0 ≤ Kε := by positivity
  set Smax := 2 * ((Hn : ℝ) + 1) * X ^ (0.95 : ℝ) with hSmax
  have hSmax0 : 0 ≤ Smax := by positivity
  have hsep := claim_stability_sep ct hd hB c0 l' hS hk ha1 hm1 hν1 hνc
  have hKb := claim_stability_hK ct hb
  have hcard := claim_stability_slots_card ct Hn hHn
  set Z := ct.Z 1
  have hZ0 : 0 < Z := by linarith
  set N : ℕ := 4 * ct.Xn
  have hNr : (N : ℝ) = 4 * X := by simp only [N]; push_cast; rw [hXn]
  set c := (ct.Mset.card : ℝ)
  -- per M: the bound of the x-sum
  have hperM : ∀ M ∈ ct.Mset,
      ∑ x ∈ Finset.Ico (-(ct.Xn : ℤ)) (5 * ct.Xn),
        |ct.Wext 1 (x + ∑ h : Fin ct.H, ct.q h M * u h M + (ct.Q : ℤ) * y M) M - ct.Wext 1 x M|
      ≤ 2 * ∑ z ∈ Finset.Ico (0 : ℤ) (4 * ct.Xn : ℕ), (Kε * ct.W 4 z M +
          (if (z : ℝ) < Smax ∨ 4 * (ct.Xn : ℝ) - Smax ≤ z then ct.W 1 z M else 0)) := by
    intro M hM
    obtain ⟨L, hL, hLs, hLl, hLa⟩ := claim_stability_list ct hb hd hB hEm hm1 ha1 ha2 hΔle hΔ.le M hM u y hu hy
    have hHr : (ct.H : ℝ) ≤ Hn := by exact_mod_cast hHn
    have hLa' : (L.map (fun s : ℤ => |(s : ℝ)|)).sum ≤ Smax := by
      refine hLa.trans ?_
      rw [hSmax]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    have hSabs : |((L.sum : ℤ) : ℝ)| ≤ Smax := by
      refine le_trans ?_ hLa'
      have : ∀ L0 : List ℤ, |((L0.sum : ℤ) : ℝ)| ≤ (L0.map (fun s : ℤ => |(s : ℝ)|)).sum := by
        intro L0; induction L0 with
        | nil => simp
        | cons a t ih =>
          simp only [List.sum_cons, List.map_cons]; rw [Int.cast_add]
          exact (abs_add_le _ _).trans (by linarith)
      exact this L
    have eL : ∀ x : ℤ, x + ∑ h : Fin ct.H, ct.q h M * u h M + (ct.Q : ℤ) * y M = x + L.sum :=
      fun x => by rw [hLs, add_assoc]
    simp only [eL]
    refine claim_stability_perM ct hb M L.sum Smax Kε hKε0 hSabs ?_
    intro x hx0 hx4 hy0 hy4
    have hxr : |(x : ℝ)| ≤ 4 * X := by
      rw [abs_of_nonneg (by exact_mod_cast hx0)]
      have : (x : ℝ) < 4 * (ct.Xn : ℝ) := by exact_mod_cast hx4
      rw [hXn] at this; linarith
    have hyr : |((x + L.sum : ℤ) : ℝ)| ≤ 4 * X := by
      rw [abs_of_nonneg (by exact_mod_cast hy0)]
      have : ((x + L.sum : ℤ) : ℝ) < 4 * (ct.Xn : ℝ) := by exact_mod_cast hy4
      rw [hXn] at this; linarith
    have hsm : (L.length : ℝ) * e ≤ 1 := by
      rw [hLl]; push_cast
      have : ((ct.H : ℝ) + 1) * e ≤ ((Hn : ℝ) + 1) * e :=
        mul_le_mul_of_nonneg_right (by linarith) he0
      linarith
    have := claim_stability_W_two ct hb hd c0 hΔ hΔc hsep K hK0 hKb M (claim_stability_hM ct hb M hM)
      L hL x (by linarith) (by linarith) hsm
    rw [← he] at this
    refine this.trans ?_
    have h4x := claim_stability_W_nonneg ct hb 4 (by norm_num) x M
    have h4y := claim_stability_W_nonneg ct hb 4 (by norm_num) (x + L.sum) M
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [hKε]
    have hc1 : (ct.active.card : ℝ) ≤ Nc := by exact_mod_cast hcard
    have hc2 : (8 : ℝ) ^ ct.active.card ≤ 8 ^ Nc := pow_le_pow_right₀ (by norm_num) hcard
    have hc3 : (L.length : ℝ) * e ≤ ((Hn : ℝ) + 1) * e := by
      rw [hLl]; push_cast; exact mul_le_mul_of_nonneg_right (by linarith) he0
    exact mul_le_mul hc2 (mul_le_mul hc1 hc3 (by positivity) (by positivity)) (by positivity) (by positivity)
  -- assemble
  have hD0 : 0 ≤ 4 * (ct.Xn : ℝ) * c := by positivity
  set st : ℤ → ℕ → ℝ := fun z M =>
    if (z : ℝ) < Smax ∨ 4 * (ct.Xn : ℝ) - Smax ≤ z then ct.W 1 z M else 0 with hst
  set A := ∑ M ∈ ct.Mset, ∑ n ∈ Finset.range N, ct.W 4 (n : ℤ) M / Z / (4 * (ct.Xn : ℝ) * c)
  set Bst := ∑ M ∈ ct.Mset, ∑ n ∈ Finset.range N, st (n : ℤ) M / Z / (4 * (ct.Xn : ℝ) * c)
  have step1 : ∑ x ∈ Finset.Ico (-(ct.Xn : ℤ)) (5 * ct.Xn), ∑ M ∈ ct.Mset,
        |ct.Wext 1 (x + ∑ h : Fin ct.H, ct.q h M * u h M + (ct.Q : ℤ) * y M) M - ct.Wext 1 x M|
          / ct.Z 1 / (4 * (ct.Xn : ℝ) * ct.Mset.card) ≤ 2 * Kε * A + 2 * Bst := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ M ∈ ct.Mset, (2 * ∑ z ∈ Finset.Ico (0 : ℤ) (4 * ct.Xn : ℕ), (Kε * ct.W 4 z M + st z M))
            / Z / (4 * (ct.Xn : ℝ) * c) := by
          refine Finset.sum_le_sum fun M hM => ?_
          rw [← Finset.sum_div, ← Finset.sum_div]
          exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hperM M hM) hZ0.le) hD0
      _ = 2 * Kε * A + 2 * Bst := by
          simp only [A, Bst, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun M _ => ?_
          rw [claim_stability_Ico_range (fun z => 2 * (Kε * ct.W 4 z M + st z M)) (4 * ct.Xn),
            Finset.sum_div, Finset.sum_div]
          refine Finset.sum_congr rfl fun n _ => ?_
          ring
  -- the W⁺ mass
  have hA : A ≤ 1 + Real.sqrt B := by
    have e1 : A = Z⁻¹ * (((N : ℕ) : ℝ)⁻¹ * ∑ n ∈ Finset.range N, (c⁻¹ * ∑ M ∈ ct.Mset, ct.W 4 (n : ℤ) M)) := by
      simp only [A]
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => ?_
      have : ((N : ℕ) : ℝ) = 4 * (ct.Xn : ℝ) := by simp only [N]; push_cast; ring
      rw [this]; ring
    rw [e1]
    exact claim_stability_partA N (fun n => c⁻¹ * ∑ M ∈ ct.Mset, ct.W 4 (n : ℤ) M) (ct.Z 4) Z hZ1 hZ4 B h4
  -- the strips
  have hBst : Bst ≤ (2 * Smax + 2) / (4 * X) + Bm := by
    have e1 : ∀ n ∈ Finset.range N, ∑ M ∈ ct.Mset, st (n : ℤ) M / Z / (4 * (ct.Xn : ℝ) * c)
        ≤ (if (n : ℝ) < Smax ∨ (N : ℝ) - Smax ≤ n then ((N : ℕ) : ℝ)⁻¹ else 0)
          + |∑ M ∈ ct.Mset, ct.jw n M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹| := by
      intro n hn
      have hn' : (0 : ℤ) ≤ n ∧ (n : ℤ) < 4 * (ct.Xn : ℤ) := by
        have := Finset.mem_range.mp hn; constructor <;> omega
      have hjw : ∀ M, ct.jw n M = ct.W 1 (n : ℤ) M / Z / (4 * (ct.Xn : ℝ) * c) := by
        intro M; unfold Ctx.jw Ctx.Wext; rw [if_pos hn']
      have hNN : ((N : ℕ) : ℝ) = ((4 * ct.Xn : ℕ) : ℝ) := rfl
      have hNr' : (N : ℝ) = 4 * (ct.Xn : ℝ) := by simp only [N]; push_cast; ring
      by_cases hs : (n : ℝ) < Smax ∨ (N : ℝ) - Smax ≤ n
      · rw [if_pos hs]
        have hs' : ((n : ℤ) : ℝ) < Smax ∨ 4 * (ct.Xn : ℝ) - Smax ≤ ((n : ℤ) : ℝ) := by
          rw [Int.cast_natCast, ← hNr']; exact hs
        have : ∑ M ∈ ct.Mset, st (n : ℤ) M / Z / (4 * (ct.Xn : ℝ) * c) = ∑ M ∈ ct.Mset, ct.jw n M := by
          refine Finset.sum_congr rfl fun M _ => ?_
          rw [hjw M]; simp only [st]; rw [if_pos hs']
        rw [this, hNN]
        have := le_abs_self (∑ M ∈ ct.Mset, ct.jw n M - ((4 * ct.Xn : ℕ) : ℝ)⁻¹)
        linarith
      · rw [if_neg hs]
        have hs' : ¬ (((n : ℤ) : ℝ) < Smax ∨ 4 * (ct.Xn : ℝ) - Smax ≤ ((n : ℤ) : ℝ)) := by
          rw [Int.cast_natCast, ← hNr']; exact hs
        have : ∑ M ∈ ct.Mset, st (n : ℤ) M / Z / (4 * (ct.Xn : ℝ) * c) = 0 := by
          refine Finset.sum_eq_zero fun M _ => ?_
          simp only [st]; rw [if_neg hs']; simp
        rw [this]; simp
    have e2 : Bst = ∑ n ∈ Finset.range N, ∑ M ∈ ct.Mset, st (n : ℤ) M / Z / (4 * (ct.Xn : ℝ) * c) := by
      simp only [Bst]; rw [Finset.sum_comm]
    rw [e2]
    refine (Finset.sum_le_sum e1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc := claim_stability_strip_card N Smax hSmax0
    have hN0 : (0 : ℝ) < N := by rw [hNr]; linarith
    have : ((((range N).filter (fun z : ℕ => (z : ℝ) < Smax ∨ (N : ℝ) - Smax ≤ z)).card : ℝ))
        * ((N : ℕ) : ℝ)⁻¹ ≤ (2 * Smax + 2) / (4 * X) := by
      rw [← hNr, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hc hN0.le
    linarith
  calc _ ≤ 2 * Kε * A + 2 * Bst := step1
    _ ≤ 2 * Kε * (1 + Real.sqrt B) + 2 * ((2 * Smax + 2) / (4 * X) + Bm) := by
        have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 * Kε)
        linarith
    _ = _ := by rw [hKε, hSmax]

/-! ## the claim -/

lemma claim_stability_eventually (b : ℕ) (hb : 2 ≤ b) (a : ℝ) (ha : 0 < a) (T : ℝ) :
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → T ≤ ((b : ℝ) ^ ν) ^ a := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ a) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop ha).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  exact Filter.eventually_atTop.mp (ht.eventually_ge_atTop T)

lemma claim_stability_m_ge (d m : ℕ) (E : Finset ℕ) (hd : 1 ≤ d) (hE : HaightOK d m E) : 2 ≤ m := by
  obtain ⟨_, _, h0, _, hcard⟩ := hE
  have hmem : 0 ∈ (nfold E d).image (· % m) :=
    Finset.mem_image.mpr ⟨0, claim_stability_zero_mem_nfold E h0 d, by simp⟩
  have : 1 ≤ ((nfold E d).image (· % m)).card := Finset.card_pos.mpr ⟨0, hmem⟩
  have : 10 * d * 1 ≤ 10 * d * ((nfold E d).image (· % m)).card := Nat.mul_le_mul_left _ this
  omega

set_option maxHeartbeats 2000000 in
theorem claim_stability_proof (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ c2 : ℝ, 0 < c2 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → ∀ (u : Fin (cts ν).H → ℕ → ℤ) (y : ℕ → ℤ),
        (∀ h M, (|u h M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        (∀ M, (|y M| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        ∑ x ∈ Finset.Ico (-((cts ν).Xn : ℤ)) (5 * (cts ν).Xn), ∑ M ∈ (cts ν).Mset,
          |(cts ν).Wext 1 (x + ∑ h : Fin (cts ν).H, (cts ν).q h M * u h M + ((cts ν).Q : ℤ) * y M) M
            - (cts ν).Wext 1 x M| / (cts ν).Z 1 / (4 * ((cts ν).Xn : ℝ) * (cts ν).Mset.card)
          ≤ C * ((b : ℝ) ^ ν) ^ (-c2))) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨k1, hk1⟩ := claim_eq4 b hb P hd hlead m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  obtain ⟨k2, hk2⟩ := claim_mass b hb P hd hlead m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  refine ⟨max (max k1 k2) (⌈1 / c0⌉₊ + 1), fun k hk hl => ?_⟩
  obtain ⟨e1, he1, H1⟩ := hk1 k (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hk)) hl
  obtain ⟨e2, he2, H2⟩ := hk2 k (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hk)) hl
  refine ⟨min e1 e2, lt_min he1 he2, fun η1 hη hη' => ?_⟩
  obtain ⟨x1, hx1, G1⟩ := H1 η1 hη (lt_of_lt_of_le hη' (min_le_left _ _))
  obtain ⟨x2, hx2, G2⟩ := H2 η1 hη (lt_of_lt_of_le hη' (min_le_right _ _))
  refine ⟨min x1 x2, lt_min hx1 hx2, fun χ hχ hχ' => ?_⟩
  have F1 := G1 χ hχ (lt_of_lt_of_le hχ' (min_le_left _ _))
  have F2 := G2 χ hχ (lt_of_lt_of_le hχ' (min_le_right _ _))
  intro ν1 bands hbands
  obtain ⟨c1, hc1, C1, hC1, ν01, hE4⟩ := F1 ν1 bands hbands
  obtain ⟨cm, hcm, Cm, hCm, ν02, hMs⟩ := F2 ν1 bands hbands
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  set d := P.natDegree with hdd
  have hd1 : 1 ≤ d := by omega
  have hm2 : 2 ≤ m := claim_stability_m_ge d m E hd1 hE
  have hm1 : 1 ≤ m := by omega
  have hEm : ∀ x ∈ E, x < m := hE.2.1
  have hlam : 0 < lam d := claim_stability_lam_pos d hd1
  have hmk1 : (1 : ℝ) ≤ (m : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hm1)
  have hΔ : 0 < Dl d pr := claim_stability_Dl_pos d hd1 pr hm1
  have hΔle : Dl d pr ≤ 2 * lam d := by
    unfold Dl; exact div_le_self (by positivity) hmk1
  have hΔc : 20 * (d : ℝ) * Dl d pr ≤ c0 := by
    have hk' : ⌈1 / c0⌉₊ + 1 ≤ k := le_trans (le_max_right _ _) hk
    have hkc : 1 / c0 < k := by
      have h1 := Nat.le_ceil (1 / c0)
      have h2 : ((⌈1 / c0⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk'
      push_cast at h2; linarith
    have hmk : (k : ℝ) ≤ (m : ℝ) ^ k := by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      have : 2 ^ k ≤ m ^ k := Nat.pow_le_pow_left hm2 k
      exact_mod_cast (by omega : k ≤ m ^ k)
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    have e : 20 * (d : ℝ) * Dl d pr = 0.04 / (m : ℝ) ^ k := by
      unfold Dl lam; rw [show pr.m = m from rfl, show pr.k = k from rfl]; field_simp; ring
    rw [e, div_le_iff₀ (by linarith)]
    have : 1 < c0 * k := by rwa [div_lt_iff₀' hc0] at hkc
    nlinarith
  set Δ := Dl d pr with hΔdef
  set Hn : ℕ := ⌊4 * ((d : ℝ) + CP) / Δ⌋₊ with hHndef
  set K := claim_stability_Kc P
  have hK0 : 0 ≤ K := claim_stability_Kc_nonneg P
  set Cst : ℝ := 2 ^ (2 * d) * (2 + 2 ^ d * K) with hCst
  set Nc : ℕ := (d + 1) ^ 2 * (Hn + 1) ^ d
  set T1 : ℝ := 2 * (8 ^ Nc * ((Nc : ℝ) * (((Hn : ℝ) + 1) * (d * Cst)))) with hT1
  have hT10 : 0 ≤ T1 := by positivity
  obtain ⟨νa, hνa⟩ := claim_stability_eventually b hb (9 * Δ) (by positivity) (((Hn : ℝ) + 1) * (d * Cst))
  obtain ⟨νb, hνb⟩ := claim_stability_eventually b hb 0.05 (by norm_num) (2 * ((Hn : ℝ) + 1))
  obtain ⟨νc, hνcdef⟩ : ∃ n : ℕ, n = ⌈((d : ℝ) + 1) / c0⌉₊ + 1 := ⟨_, rfl⟩
  refine ⟨min (min (9 * Δ) 0.05) cm, lt_min (lt_min (by positivity) (by norm_num)) hcm,
    T1 * (1 + Real.sqrt C1) + 2 * ((Hn : ℝ) + 2) + Cm * 2, by positivity,
    max (max (max ν1 ν01) (max ν02 1)) (max (max νa νb) νc), fun ν hν u y hu hy => ?_⟩
  have hν1' : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hν)
  have hν01 : ν01 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) hν)
  have hν02 : ν02 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hν)
  have hνone : 1 ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hν)
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hν)
  have hνb' : νb ≤ ν := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hν)
  have hνc' : νc ≤ ν := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hν)
  set ct : Ctx := ⟨b, P, pr, ν, bands ν⟩ with hct
  have hB : BandsOK ct.P ct.pr ct.ν ct.bd := hbands ν hν1'
  set X := (b : ℝ) ^ ν with hX
  have hXr : ct.Xr = X := rfl
  have hX1 : 1 ≤ X := claim_stability_Xr_ge ct hb
  have hX0 : 0 < X := by linarith
  -- H ≤ Hn
  have hHn : ct.H ≤ Hn := by
    have h1 := claim_stability_H_bound ct.P ct.pr ct.ν ct.bd hB
    have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hνone
    apply Nat.le_floor
    rw [le_div_iff₀ hΔ]
    change ((bands ν).H : ℝ) * (Δ * ν / 4) ≤ d * ν + CP at h1
    have : ((bands ν).H : ℝ) * Δ / 4 * ν ≤ ((d : ℝ) + CP) * ν := by
      have hCP : (0 : ℝ) ≤ CP := by positivity
      nlinarith
    have := le_of_mul_le_mul_right this (by linarith)
    change ((bands ν).H : ℝ) * Δ ≤ 4 * ((d : ℝ) + CP)
    linarith
  have hνc0 : ((d : ℝ) + 1) < c0 * ν := by
    have h1 : ((d : ℝ) + 1) / c0 < ν := by
      have h1 := Nat.le_ceil (((d : ℝ) + 1) / c0)
      have h2 : ((⌈((d : ℝ) + 1) / c0⌉₊ + 1 : ℕ) : ℝ) ≤ ν := by rw [← hνcdef]; exact_mod_cast hνc'
      push_cast at h2; linarith
    rwa [div_lt_iff₀ hc0, mul_comm] at h1
  have hsmall : ((Hn : ℝ) + 1) * (ct.d * (2 ^ (2 * ct.d) * (2 + 2 ^ ct.d * claim_stability_Kc ct.P))
      * ct.Xr ^ (-(9 * ct.Δ))) ≤ 1 := by
    have h1 := hνa ν hνa'
    change ((Hn : ℝ) + 1) * (d * Cst * X ^ (-(9 * Δ))) ≤ 1
    rw [Real.rpow_neg hX0.le]
    have hpos : 0 < X ^ (9 * Δ) := Real.rpow_pos_of_pos hX0 _
    rw [← mul_assoc, ← mul_assoc, mul_inv_le_iff₀ hpos, one_mul]
    linarith
  have hSX : 2 * ((Hn : ℝ) + 1) * ct.Xr ^ (0.95 : ℝ) ≤ ct.Xr := by
    have h1 := hνb ν hνb'
    rw [hXr]
    calc 2 * ((Hn : ℝ) + 1) * X ^ (0.95 : ℝ) ≤ X ^ (0.05 : ℝ) * X ^ (0.95 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = X := by rw [← Real.rpow_add hX0, show (0.05 : ℝ) + 0.95 = 1 by norm_num, Real.rpow_one]
  obtain ⟨h4all, hZ4, hZ1⟩ := hE4 ν hν01
  have h4 := h4all 4 (by simp)
  have hmass := (hMs ν hν02).2
  have hmain := claim_stability_main ct hb hd hB c0 l' hs hl ha1 ha2 hEm hm1 hΔ hΔle hΔc Hn hHn hνone
    hνc0 hsmall hSX _ h4 hZ4 hZ1 _ hmass u y hu hy
  refine hmain.trans ?_
  -- final arithmetic
  rw [hXr]
  set c2 := min (min (9 * Δ) 0.05) cm
  have hc2a : c2 ≤ 9 * Δ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hc2b : c2 ≤ 0.05 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc2c : c2 ≤ cm := min_le_right _ _
  have hXa : X ^ (-(9 * Δ)) ≤ X ^ (-c2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXb : X ^ (-(0.05 : ℝ)) ≤ X ^ (-c2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXc : X ^ (-cm) ≤ X ^ (-c2) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hXc1 : X ^ (-c1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
  have hsq : Real.sqrt (C1 * X ^ (-c1)) ≤ Real.sqrt C1 := Real.sqrt_le_sqrt (by nlinarith [Real.rpow_nonneg hX0.le (-c1)])
  have hX95 : X ^ (0.95 : ℝ) = X ^ (-(0.05 : ℝ)) * X := by
    rw [← Real.rpow_add_one hX0.ne']; norm_num
  have hX95' : 1 ≤ X ^ (0.95 : ℝ) := Real.one_le_rpow hX1 (by norm_num)
  change 2 * (8 ^ Nc * ((Nc : ℝ) * (((Hn : ℝ) + 1) * (d * Cst * X ^ (-(9 * Δ)))))) *
      (1 + Real.sqrt (C1 * X ^ (-c1))) + 2 * ((2 * (2 * ((Hn : ℝ) + 1) * X ^ (0.95 : ℝ)) + 2) / (4 * X)
        + Cm * X ^ (-cm)) ≤ (T1 * (1 + Real.sqrt C1) + 2 * ((Hn : ℝ) + 2) + Cm * 2) * X ^ (-c2)
  have e1 : 2 * (8 ^ Nc * ((Nc : ℝ) * (((Hn : ℝ) + 1) * (d * Cst * X ^ (-(9 * Δ))))))
      = T1 * X ^ (-(9 * Δ)) := by rw [hT1]; ring
  rw [e1]
  have hsq0 := Real.sqrt_nonneg (C1 * X ^ (-c1))
  have hp1 : T1 * X ^ (-(9 * Δ)) * (1 + Real.sqrt (C1 * X ^ (-c1))) ≤ T1 * X ^ (-c2) * (1 + Real.sqrt C1) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hXa hT10) (by linarith) (by positivity) (by positivity)
  have hp2 : (2 * (2 * ((Hn : ℝ) + 1) * X ^ (0.95 : ℝ)) + 2) / (4 * X) ≤ ((Hn : ℝ) + 2) * X ^ (-c2) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : ((Hn : ℝ) + 2) * X ^ (-(0.05 : ℝ)) * (4 * X) = 4 * ((Hn : ℝ) + 2) * X ^ (0.95 : ℝ) := by
      rw [hX95]; ring
    have h2 : ((Hn : ℝ) + 2) * X ^ (-(0.05 : ℝ)) * (4 * X) ≤ ((Hn : ℝ) + 2) * X ^ (-c2) * (4 * X) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXb (by positivity)) (by positivity)
    nlinarith
  have hp3 : Cm * X ^ (-cm) ≤ Cm * X ^ (-c2) := mul_le_mul_of_nonneg_left hXc hCm
  nlinarith

end

example : type_of% @claim_stability_proof = type_of% @claim_stability := rfl


end H4.Int
