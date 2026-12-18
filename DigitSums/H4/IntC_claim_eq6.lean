import Mathlib
import DigitSums.H4.IntSkeleton
import DigitSums.H4.TaylorInt
import DigitSums.H4.DigitSumset

open Finset Polynomial
namespace H4.Int

def claim_eq6_t {H : ℕ} (b : ℤ) (A : ℕ) (a : Fin H → ℕ) (M : ℤ) (u : Fin H → ℤ) (y : ℤ) :
    Option (Fin H) → ℤ
  | none => b ^ A * y
  | some l => b ^ (a l) * M * u l

lemma claim_eq6_E (S w : ℤ) (m : ℕ) :
    (S + w) ^ (m + 2) - S ^ (m + 2) - w * (((m + 2 : ℕ) : ℤ) * S ^ (m + 1)) =
      w ^ 2 * ∑ k ∈ range (m + 1), ((k : ℤ) + 1) * ((S + w) ^ (m - k) * S ^ k) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [sum_range_succ]
    have h1 : ∑ k ∈ range (m + 1), ((k : ℤ) + 1) * ((S + w) ^ (m + 1 - k) * S ^ k)
        = (S + w) * ∑ k ∈ range (m + 1), ((k : ℤ) + 1) * ((S + w) ^ (m - k) * S ^ k) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hk' : k ≤ m := by simpa [Nat.lt_succ_iff] using hk
      rw [show m + 1 - k = (m - k) + 1 by omega]; ring
    rw [h1]
    simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at *
    linear_combination (S + w) * ih

lemma claim_eq6_expand {C : Type*} [DecidableEq C] [Fintype C] (V S' : Finset C) (f : C → ℤ)
    (p q : ℕ) :
    (∑ c ∈ V, f c) ^ p * (∑ c ∈ S', f c) ^ q =
      ∑ g ∈ Fintype.piFinset (fun i : Fin (p + q) => if i.val < p then V else S'),
        ∏ i, f (g i) := by
  rw [← Finset.prod_univ_sum (fun i : Fin (p + q) => if i.val < p then V else S')
    (fun _ c => f c)]
  rw [Fin.prod_univ_add]
  congr 1
  · simp [Finset.prod_const]
  · simp [Finset.prod_const]

lemma claim_eq6_prod {H : ℕ} (b : ℤ) (A : ℕ) (a : Fin H → ℕ) (M : ℤ) (u : Fin H → ℤ) (y : ℤ)
    (Ub : ℝ) (hU : 1 ≤ Ub) (hu : ∀ i, |(u i : ℝ)| ≤ Ub) (hy : |(y : ℝ)| ≤ Ub) :
    ∀ (N : ℕ) (g : Fin N → Option (Fin H)), ∃ (L : List (Fin H)) (j : ℕ) (c : ℤ),
      L.length + j = N ∧ |(c : ℝ)| ≤ Ub ^ N ∧
      ∏ i, claim_eq6_t b A a M u y (g i) = c * M ^ L.length * b ^ ((L.map a).sum + j * A) := by
  intro N
  induction N with
  | zero => intro g; exact ⟨[], 0, 1, by simp, by simp, by simp⟩
  | succ N ih =>
    intro g
    obtain ⟨L, j, c, hlen, hc, hp⟩ := ih (fun i => g i.succ)
    rw [Fin.prod_univ_succ, hp]
    cases h0 : g 0 with
    | none =>
      refine ⟨L, j + 1, c * y, by omega, ?_, ?_⟩
      · push_cast; rw [abs_mul, pow_succ]
        exact mul_le_mul hc hy (abs_nonneg _) (by positivity)
      · simp only [claim_eq6_t]; ring
    | some l =>
      refine ⟨l :: L, j, c * u l, (by simp; omega), ?_, ?_⟩
      · push_cast; rw [abs_mul, pow_succ]
        exact mul_le_mul hc (hu l) (abs_nonneg _) (by positivity)
      · simp only [claim_eq6_t, List.map_cons, List.sum_cons, List.length_cons]; ring


lemma claim_eq6_decomp (P : ℤ[X]) (e : ℕ) (hd : P.natDegree = e + 2) (x S w : ℤ) :
    P.eval (x + S + w) - P.eval (x + S) - w * (derivative P).eval (x + S) =
      ∑ m ∈ range (e + 1), (hasseDeriv (m + 2) P).eval x *
        (w ^ 2 * ∑ k ∈ range (m + 1), ((k : ℤ) + 1) * ((S + w) ^ (m - k) * S ^ k)) := by
  have hdeg : (taylor x P).natDegree = e + 2 := by rw [natDegree_taylor, hd]
  have h1 : ∀ s : ℤ, P.eval (x + s) = ∑ n ∈ range (e + 3), (hasseDeriv n P).eval x * s ^ n := by
    intro s
    rw [add_comm x s, ← taylor_eval, eval_eq_sum_range, hdeg]
    refine sum_congr rfl fun n _ => ?_
    rw [taylor_coeff]
  have h2 : ∀ s : ℤ, (derivative P).eval (x + s) =
      ∑ n ∈ range (e + 3), (hasseDeriv n P).eval x * (n : ℤ) * s ^ (n - 1) := by
    intro s
    rw [add_comm x s, ← taylor_eval, taylor_derivative, derivative_eval,
      Polynomial.sum_over_range' _ (fun n => by simp) (e + 3) (by rw [hdeg]; omega)]
    refine sum_congr rfl fun n _ => ?_
    rw [taylor_coeff]
  have h3 : ∀ n : ℕ, n ∈ range (e + 3) → n < 2 → (hasseDeriv n P).eval x *
      ((S + w) ^ n - S ^ n - w * ((n : ℤ) * S ^ (n - 1))) = 0 := by
    intro n _ hn
    interval_cases n <;> simp
  rw [show x + S + w = x + (S + w) by ring, h1, h1, h2, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  have h4 : ∀ n ∈ range (e + 3), (hasseDeriv n P).eval x * (S + w) ^ n -
      (hasseDeriv n P).eval x * S ^ n - w * ((hasseDeriv n P).eval x * (n : ℤ) * S ^ (n - 1)) =
      (hasseDeriv n P).eval x * ((S + w) ^ n - S ^ n - w * ((n : ℤ) * S ^ (n - 1))) := by
    intro n _; ring
  rw [sum_congr rfl h4, sum_range_succ', sum_range_succ']
  simp only [hasseDeriv_zero, hasseDeriv_one, LinearMap.id_apply]
  have h0 : ((S + w) ^ 0 - S ^ 0 - w * (((0 : ℕ) : ℤ) * S ^ (0 - 1))) = 0 := by simp
  have h1' : ((S + w) ^ (0 + 1) - S ^ (0 + 1) - w * (((0 + 1 : ℕ) : ℤ) * S ^ (0 + 1 - 1))) = 0 := by
    simp
  rw [h0, h1']
  simp only [mul_zero, add_zero]
  refine sum_congr rfl fun m _ => ?_
  have := claim_eq6_E S w m
  rw [show m + 1 + 1 = m + 2 by ring, show m + 1 + 1 - 1 = m + 1 by omega, this]


/-! ### real helpers -/

lemma claim_eq6_dist1_le_abs (x : ℝ) (z : ℤ) : H4.dist1 x ≤ |x - z| := round_le x z

lemma claim_eq6_dist1_add_le (x y : ℝ) : H4.dist1 (x + y) ≤ H4.dist1 x + H4.dist1 y := by
  calc H4.dist1 (x + y) ≤ |x + y - ((round x + round y : ℤ) : ℝ)| := claim_eq6_dist1_le_abs _ _
    _ = |(x - round x) + (y - round y)| := by push_cast; congr 1; ring
    _ ≤ |x - round x| + |y - round y| := abs_add_le _ _

lemma claim_eq6_dist1_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    H4.dist1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, H4.dist1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [H4.dist1]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (claim_eq6_dist1_add_le _ _).trans (by linarith)

lemma claim_eq6_dist1_intmul (n : ℤ) (y : ℝ) :
    H4.dist1 ((n : ℝ) * y) ≤ |(n : ℝ)| * H4.dist1 y := by
  calc H4.dist1 ((n : ℝ) * y) ≤ |(n : ℝ) * y - ((n * round y : ℤ) : ℝ)| :=
        claim_eq6_dist1_le_abs _ _
    _ = |(n : ℝ)| * H4.dist1 y := by
        unfold H4.dist1; rw [← abs_mul]; congr 1; push_cast; ring

lemma claim_eq6_dist1_int (z : ℤ) : H4.dist1 (z : ℝ) = 0 := by
  unfold H4.dist1; rw [round_intCast]; simp

lemma claim_eq6_dist1_nonneg (x : ℝ) : 0 ≤ H4.dist1 x := abs_nonneg _

lemma claim_eq6_dist1_le_abs' (x : ℝ) : H4.dist1 x ≤ |x| := by
  simpa using claim_eq6_dist1_le_abs x 0

/-- bound for the Taylor coefficients -/
def claim_eq6_KP (P : ℤ[X]) : ℝ :=
  (2 : ℝ) ^ P.natDegree * 4 ^ P.natDegree * ∑ i ∈ range (P.natDegree + 1), |(P.coeff i : ℝ)|

lemma claim_eq6_hasse_bound (P : ℤ[X]) (n : ℕ) (hn : n ≤ P.natDegree) (x : ℤ) (X : ℝ)
    (hX : 1 ≤ X) (hx0 : 0 ≤ x) (hx : (x : ℝ) ≤ 4 * X) :
    |(((hasseDeriv n P).eval x : ℤ) : ℝ)| ≤ claim_eq6_KP P * X ^ (P.natDegree - n) := by
  set d := P.natDegree with hd
  have hdeg : (hasseDeriv n P).natDegree = d - n := natDegree_hasseDeriv _ _
  rw [eval_eq_sum_range, hdeg]
  push_cast
  have hX0 : 0 ≤ X := by linarith
  have hxr : (0 : ℝ) ≤ x := by exact_mod_cast hx0
  have h1 : ∀ i ∈ range (d - n + 1), |((hasseDeriv n P).coeff i : ℝ) * (x : ℝ) ^ i| ≤
      (2 : ℝ) ^ d * 4 ^ d * X ^ (d - n) * |(P.coeff (i + n) : ℝ)| := by
    intro i hi
    have hi' : i ≤ d - n := by simpa [Nat.lt_succ_iff] using hi
    rw [hasseDeriv_coeff, abs_mul, abs_pow, abs_of_nonneg hxr]
    push_cast
    have hc : (((i + n).choose n : ℕ) : ℝ) ≤ 2 ^ d := by
      have : (i + n).choose n ≤ 2 ^ (i + n) := Nat.choose_le_two_pow _ _
      have h2 : (2 : ℕ) ^ (i + n) ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this.trans h2
    have hxi : (x : ℝ) ^ i ≤ 4 ^ d * X ^ (d - n) := by
      calc (x : ℝ) ^ i ≤ (4 * X) ^ i := pow_le_pow_left₀ hxr hx i
        _ = 4 ^ i * X ^ i := mul_pow _ _ _
        _ ≤ 4 ^ d * X ^ (d - n) :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
            (pow_le_pow_right₀ hX hi') (by positivity) (by positivity)
    have hca : |(((i + n).choose n : ℕ) : ℝ)| = (((i + n).choose n : ℕ) : ℝ) :=
      abs_of_nonneg (by positivity)
    rw [abs_mul, hca]
    calc (((i + n).choose n : ℕ) : ℝ) * |(P.coeff (i + n) : ℝ)| * (x : ℝ) ^ i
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


lemma claim_eq6_small (b : ℕ) (hb : 2 ≤ b) (ν r s : ℕ) (μ c0 KP : ℝ) (hμ : 0 ≤ μ)
    (hKP : 0 ≤ KP) (M a : ℝ) (hM0 : 0 ≤ M) (hM : M ≤ 2 * ((b : ℝ) ^ ν) ^ μ)
    (ha : |a| ≤ KP * ((b : ℝ) ^ ν) ^ s) (D : ℤ)
    (hD : ((s : ℝ) + r * μ + c0) * ν ≤ D) :
    |M ^ r * a / (b : ℝ) ^ D| ≤ 2 ^ r * KP * ((b : ℝ) ^ ν) ^ (-c0) := by
  set X : ℝ := (b : ℝ) ^ ν with hXdef
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : (0 : ℝ) < b := by linarith
  have hX1 : 1 ≤ X := one_le_pow₀ hb1
  have hX0 : 0 < X := by linarith
  have hXe : ∀ e : ℝ, X ^ e = (b : ℝ) ^ ((ν : ℝ) * e) := by
    intro e
    rw [hXdef, ← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
  have hbD : X ^ ((s : ℝ) + r * μ + c0) ≤ (b : ℝ) ^ D := by
    rw [hXe, ← Real.rpow_intCast]
    apply Real.rpow_le_rpow_of_exponent_le hb1
    linarith
  have hbDpos : 0 < (b : ℝ) ^ D := zpow_pos hb0 _
  have hXs : X ^ s = X ^ (s : ℝ) := (Real.rpow_natCast _ _).symm
  have hM2 : M ^ r ≤ 2 ^ r * X ^ ((r : ℝ) * μ) := by
    calc M ^ r ≤ (2 * X ^ μ) ^ r := pow_le_pow_left₀ hM0 hM r
      _ = 2 ^ r * X ^ ((r : ℝ) * μ) := by
          rw [mul_pow, ← Real.rpow_natCast (X ^ μ) r, ← Real.rpow_mul hX0.le, mul_comm μ]
  rw [abs_div, abs_mul, abs_of_pos hbDpos, abs_of_nonneg (pow_nonneg hM0 r), div_le_iff₀ hbDpos]
  have h1 : M ^ r * |a| ≤ 2 ^ r * X ^ ((r : ℝ) * μ) * (KP * X ^ (s : ℝ)) := by
    rw [← hXs]
    exact mul_le_mul hM2 ha (abs_nonneg _) (by positivity)
  have h2 : 2 ^ r * KP * X ^ (-c0) * X ^ ((s : ℝ) + r * μ + c0) =
      2 ^ r * X ^ ((r : ℝ) * μ) * (KP * X ^ (s : ℝ)) := by
    have : X ^ (-c0) * X ^ ((s : ℝ) + r * μ + c0) = X ^ ((r : ℝ) * μ) * X ^ (s : ℝ) := by
      rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; congr 1; ring
    calc 2 ^ r * KP * X ^ (-c0) * X ^ ((s : ℝ) + r * μ + c0)
        = 2 ^ r * KP * (X ^ (-c0) * X ^ ((s : ℝ) + r * μ + c0)) := by ring
      _ = _ := by rw [this]; ring
  calc M ^ r * |a| ≤ 2 ^ r * X ^ ((r : ℝ) * μ) * (KP * X ^ (s : ℝ)) := h1
    _ = 2 ^ r * KP * X ^ (-c0) * X ^ ((s : ℝ) + r * μ + c0) := h2.symm
    _ ≤ 2 ^ r * KP * X ^ (-c0) * (b : ℝ) ^ D :=
        mul_le_mul_of_nonneg_left hbD (by positivity)

lemma claim_eq6_nfold_list {H : ℕ} (S : Finset ℕ) (f : Fin H → ℕ) (hf : ∀ i, f i ∈ S)
    (L : List (Fin H)) : (L.map f).sum ∈ nfold S L.length := by
  induction L with
  | nil => simp [nfold]
  | cons l L ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, nfold_succ_eq]
    exact Finset.mem_add.2 ⟨_, ih, f l, hf l, add_comm _ _⟩

lemma claim_eq6_nfold_two {H : ℕ} (S : Finset ℕ) (f : Fin H → ℕ) (hf : ∀ i, f i ∈ S)
    (L : List (Fin H)) (e : ℕ) (he : e ∈ S) :
    (L.map f).sum + e + e ∈ nfold S (L.length + 2) := by
  have h1 := claim_eq6_nfold_list S f hf L
  have h2 : (L.map f).sum + e ∈ nfold S (L.length + 1) := by
    rw [nfold_succ_eq]; exact Finset.mem_add.2 ⟨_, h1, e, he, rfl⟩
  rw [nfold_succ_eq]; exact Finset.mem_add.2 ⟨_, h2, e, he, rfl⟩

lemma claim_eq6_list_approx {H : ℕ} (a ee : Fin H → ℕ) (a0 lk ν : ℝ)
    (hlo : ∀ i, (a i : ℝ) ≤ (a0 + lk * ee i) * ν)
    (hhi : ∀ i, (a0 + lk * ee i) * ν < a i + 1) (L : List (Fin H)) :
    ((L.map a).sum : ℝ) ≤ L.length * (a0 * ν) + lk * ν * ((L.map ee).sum : ℕ) ∧
    L.length * (a0 * ν) + lk * ν * ((L.map ee).sum : ℕ) ≤ ((L.map a).sum : ℝ) + L.length := by
  induction L with
  | nil => simp
  | cons l L ih =>
    obtain ⟨h1, h2⟩ := ih
    have := hlo l
    have := hhi l
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    constructor <;> nlinarith

lemma claim_eq6_sum_get {α : Type*} (L : List α) (f : α → ℕ) :
    ∑ i : Fin L.length, f (L.get i) = (L.map f).sum := by
  rw [← List.ofFn_getElem_eq_map L f, List.sum_ofFn]
  rfl

lemma claim_eq6_slot (ct : Ctx) (h : Fin ct.H) (L : List (Fin ct.H)) (j : ℕ)
    (hn : L.length + 2 + j ≤ ct.d) :
    (L.length + 2, j, (ct.bd.p h : ℤ) - 2 * (ct.bd.a h : ℤ)
      - (((L.map (fun l : Fin ct.H => ct.bd.a l)).sum : ℕ) : ℤ) - (j : ℤ) * ct.A) ∈ ct.slots := by
  unfold Ctx.slots
  rw [Finset.mem_biUnion]
  refine ⟨(L.length + 2, j), ?_, ?_⟩
  · simp only [mem_product, mem_range]; omega
  · simp only
    rw [if_pos (show 2 ≤ L.length + 2 ∧ L.length + 2 + j ≤ ct.d from ⟨by omega, hn⟩), Finset.mem_biUnion]
    refine ⟨(h : ℕ), mem_range.2 h.2, ?_⟩
    rw [Finset.mem_image]
    have hlen : L.length + 2 - 2 = L.length := by omega
    refine ⟨fun i => (L.get (Fin.cast hlen i) : ℕ), ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      exact mem_range.2 (L.get _).2
    · have := Fin.sum_congr' (fun i' : Fin L.length => ((ct.bd.a (L.get i') : ℕ) : ℤ)) hlen
      have h2 := claim_eq6_sum_get L (fun l : Fin ct.H => ct.bd.a l)
      have h3 : ∑ i' : Fin L.length, ((ct.bd.a (L.get i') : ℕ) : ℤ) =
          (((L.map (fun l : Fin ct.H => ct.bd.a l)).sum : ℕ) : ℤ) := by
        rw [← h2]; push_cast; rfl
      rw [this, h3]


set_option maxHeartbeats 2000000 in
lemma claim_eq6_term (ct : Ctx) (hd3 : 3 ≤ ct.d) (hb : 2 ≤ ct.b) (hν : 1 ≤ ct.ν)
    (c0 : ℝ) (hc0 : 0 < c0) (l' : ℕ)
    (hSep : SepOK ct.d ct.pr.m ct.pr.E ct.pr.a0 c0 l') (hk : l' ≤ ct.pr.k)
    (ha1 : lam ct.d ≤ ct.pr.a0) (hνc : ((ct.d : ℝ) + 1) < c0 * ct.ν)
    (hΔ : 0 < ct.Δ) (hm : 1 ≤ ct.pr.m)
    (ll : Fin ct.H → ℤ) (ee ee' : Fin ct.H → ℕ)
    (hll : ∀ i, 0 ≤ ll i ∧ ll i ≤ lmax ct.d)
    (hee : ∀ i, ee i ∈ digitSet ct.pr.m ct.pr.E ct.pr.k)
    (hee' : ∀ i, ee' i ∈ digitSet ct.pr.m ct.pr.E ct.pr.k)
    (hp : ∀ i : Fin ct.H, ct.bd.p i = ⌈2 * lam ct.d * ((ll i : ℝ) +
      ((ee i : ℝ) - ee' i) / (ct.pr.m : ℝ) ^ ct.pr.k) * ct.ν⌉₊)
    (ha : ∀ i : Fin ct.H, ct.bd.a i =
      ⌊(ct.pr.a0 + lam ct.d * ee i / (ct.pr.m : ℝ) ^ ct.pr.k) * ct.ν⌋₊)
    (hppos : ∀ i : Fin ct.H, 0 < ct.bd.p i)
    (x : ℤ) (hx0 : 0 ≤ x) (hx4 : x < 4 * (ct.Xn : ℤ)) (M : ℕ) (hM : M ∈ ct.Mset)
    (hW : ∀ τ ∈ ct.active, H4.dist1 (ct.phi τ x M) < ct.sig τ)
    (h : Fin ct.H) (L : List (Fin ct.H)) (j : ℕ) (hn : L.length + 2 + j ≤ ct.d)
    (cm : ℤ) (hcm : |(cm : ℝ)| ≤ (ct.d : ℝ) * (ct.Xr ^ (ct.Δ / 10)) ^ (L.length + j + 2)) :
    H4.dist1 ((cm : ℝ) * ct.phi (L.length + 2, j, (ct.bd.p h : ℤ) - 2 * (ct.bd.a h : ℤ)
      - (((L.map (fun l : Fin ct.H => ct.bd.a l)).sum : ℕ) : ℤ) - (j : ℤ) * ct.A) x M)
    ≤ (ct.d : ℝ) * ct.Xr ^ (-(19.8 * ct.Δ)) +
      (ct.d : ℝ) * 2 ^ ct.d * claim_eq6_KP ct.P *
        (ct.Xr ^ ((ct.d : ℝ) * ct.Δ / 10) * ct.Xr ^ (-c0)) := by
  have hb1 : (1 : ℝ) ≤ ct.b := by exact_mod_cast (by omega : 1 ≤ ct.b)
  have hb0 : (0 : ℝ) < ct.b := by linarith
  have hX1 : 1 ≤ ct.Xr := one_le_pow₀ hb1
  have hX0 : 0 < ct.Xr := by linarith
  have hd0 : (0 : ℝ) < ct.d := by exact_mod_cast (by omega : 0 < ct.d)
  have hKP : 0 ≤ claim_eq6_KP ct.P := by
    unfold claim_eq6_KP
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)
  have hB1 : 0 ≤ (ct.d : ℝ) * ct.Xr ^ (-(19.8 * ct.Δ)) := by positivity
  have hB2 : 0 ≤ (ct.d : ℝ) * 2 ^ ct.d * claim_eq6_KP ct.P *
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
        ((L.length + 2 : ℕ) : ℝ) * mu ct.d) * ct.ν)
    · -- active case
      have hmem : (L.length + 2, j, D) ∈ ct.active := by
        unfold Ctx.active
        rw [mem_filter]
        exact ⟨hslot, hD0', by simpa using hact⟩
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
        with hTdef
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
          + c0) * ct.ν ≤ D := by
        have hs : ((ct.d - (L.length + 2 + j) : ℕ) : ℝ) = (ct.d : ℝ) - ((L.length + 2 : ℕ) : ℝ) - j := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hs]
        have h1 : (ct.ν : ℝ) * (T + c0) ≤ ct.ν * Nn := mul_le_mul_of_nonneg_left (by linarith) hν0.le
        have : ((ct.d : ℝ) - ((L.length + 2 : ℕ) : ℝ) - j + ((L.length + 2 : ℕ) : ℝ) * mu ct.d + c0)
            = T + c0 := by rw [hTdef]
        rw [this]; linarith
      have hMle : (M : ℝ) ≤ 2 * ct.Xr ^ mu ct.d := by
        unfold Ctx.Mset at hM
        rw [mem_Icc] at hM
        exact (Nat.cast_le.2 hM.2).trans (Nat.floor_le (by positivity))
      have hx4' : (x : ℝ) ≤ 4 * ct.Xr := by
        have : (x : ℝ) < 4 * ((ct.Xn : ℕ) : ℝ) := by exact_mod_cast hx4
        have e : ((ct.Xn : ℕ) : ℝ) = ct.Xr := by simp [Ctx.Xn, Ctx.Xr]
        rw [e] at this; exact this.le
      have hasse := claim_eq6_hasse_bound ct.P (L.length + 2 + j) (by
        show _ ≤ ct.d; omega) x ct.Xr hX1 hx0 hx4'
      have hXr : ct.Xr = (ct.b : ℝ) ^ ct.ν := rfl
      have hasse' : |(((hasseDeriv (L.length + 2 + j) ct.P).eval x : ℤ) : ℝ)| ≤
          claim_eq6_KP ct.P * ((ct.b : ℝ) ^ ct.ν) ^ (ct.d - (L.length + 2 + j)) := by
        rw [← hXr]; exact hasse
      have hMle' : (M : ℝ) ≤ 2 * ((ct.b : ℝ) ^ ct.ν) ^ mu ct.d := by rw [← hXr]; exact hMle
      have hsm := claim_eq6_small ct.b hb ct.ν (L.length + 2) (ct.d - (L.length + 2 + j))
        (mu ct.d) c0 (claim_eq6_KP ct.P) hμ hKP (M : ℝ)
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
              (2 ^ (L.length + 2) * claim_eq6_KP ct.P * ct.Xr ^ (-c0)) :=
            mul_le_mul hcm hsm (abs_nonneg _) (by positivity)
        _ ≤ ((ct.d : ℝ) * (ct.Xr ^ (ct.Δ / 10)) ^ ct.d) *
              (2 ^ ct.d * claim_eq6_KP ct.P * ct.Xr ^ (-c0)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hUN hd0.le)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2r hKP) hXc)
              (by positivity) (by positivity)
        _ = (ct.d : ℝ) * 2 ^ ct.d * claim_eq6_KP ct.P *
              (ct.Xr ^ ((ct.d : ℝ) * ct.Δ / 10) * ct.Xr ^ (-c0)) := by rw [hUd]; ring
        _ ≤ _ := le_add_of_nonneg_left hB1


lemma claim_eq6_ptent (σ t : ℝ) (hσ : 0 < σ) (h : H4.ptent σ t ≠ 0) : H4.dist1 t < σ := by
  by_contra hge
  push Not at hge
  apply h
  unfold H4.ptent
  have : max 0 (1 - H4.dist1 t / σ) = 0 :=
    max_eq_left (by rw [sub_nonpos, le_div_iff₀ hσ]; linarith)
  rw [this, mul_zero]

lemma claim_eq6_S {H : ℕ} (h : Fin H) (f : Fin H → ℤ) (Qy : ℤ) (t : Option (Fin H) → ℤ)
    (ht0 : t none = Qy) (hts : ∀ l, t (some l) = f l) :
    ((∑ i, (if i = h then 0 else f i)) + Qy) + f h = ∑ c, t c ∧
    ((∑ i, (if i = h then 0 else f i)) + Qy) = ∑ c ∈ univ.erase (some h), t c := by
  have h1 : ∑ i, (if i = h then 0 else f i) = ∑ i ∈ univ.erase h, f i := by
    rw [← Finset.sum_erase univ (f := fun i => if i = h then 0 else f i) (a := h) (by simp)]
    exact sum_congr rfl fun i hi => by simp [(mem_erase.1 hi).1]
  have h2 : ∑ c, t c = Qy + ∑ i, f i := by
    rw [Fintype.sum_option, ht0]; simp [hts]
  have h3 : ∑ i, f i = f h + ∑ i ∈ univ.erase h, f i := (Finset.add_sum_erase _ _ (mem_univ h)).symm
  have h4 : ∑ c ∈ univ.erase (some h), t c = ∑ c, t c - t (some h) :=
    Finset.sum_erase_eq_sub (mem_univ _)
  rw [h4, h2, hts, h3, h1]
  constructor <;> ring

lemma claim_eq6_val (b : ℕ) (hb : 0 < b) (p ah A α j nL M : ℕ) (u c κ an : ℤ) :
    ((an * (((b : ℤ) ^ ah * M * u) ^ 2 * (κ * (c * (M : ℤ) ^ nL * (b : ℤ) ^ (α + j * A)))) : ℤ) : ℝ)
      / (b : ℝ) ^ p =
    (((κ * (c * u ^ 2) : ℤ)) : ℝ) *
      ((M : ℝ) ^ (nL + 2) * (an : ℝ) / (b : ℝ) ^ ((p : ℤ) - 2 * (ah : ℤ) - (α : ℤ) - (j : ℤ) * A)) := by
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

lemma claim_eq6_final (X Δ c0 K1 K2 : ℝ) (d : ℕ) (hX : 1 ≤ X) (hΔ : 0 < Δ)
    (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (h1 : 2 * K1 ≤ X ^ (4.8 * Δ)) (h2 : 2 * K2 ≤ X ^ (c0 - (d : ℝ) * Δ / 10 - 15 * Δ)) :
    K1 * X ^ (-(19.8 * Δ)) + K2 * (X ^ ((d : ℝ) * Δ / 10) * X ^ (-c0)) ≤ X ^ (-(15 * Δ)) := by
  have hX0 : 0 < X := by linarith
  have e1 : X ^ (-(19.8 * Δ)) = X ^ (-(15 * Δ)) * (X ^ (4.8 * Δ))⁻¹ := by
    rw [← Real.rpow_neg hX0.le, ← Real.rpow_add hX0]; congr 1; ring
  have e2 : X ^ ((d : ℝ) * Δ / 10) * X ^ (-c0) =
      X ^ (-(15 * Δ)) * (X ^ (c0 - (d : ℝ) * Δ / 10 - 15 * Δ))⁻¹ := by
    rw [← Real.rpow_neg hX0.le, ← Real.rpow_add hX0, ← Real.rpow_add hX0]; congr 1; ring
  have p1 : 0 < X ^ (4.8 * Δ) := by positivity
  have p2 : 0 < X ^ (c0 - (d : ℝ) * Δ / 10 - 15 * Δ) := by positivity
  have p3 : 0 < X ^ (-(15 * Δ)) := by positivity
  have h1' : K1 * (X ^ (4.8 * Δ))⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ p1]; linarith
  have h2' : K2 * (X ^ (c0 - (d : ℝ) * Δ / 10 - 15 * Δ))⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ p2]; linarith
  rw [e1, e2]
  calc K1 * (X ^ (-(15 * Δ)) * (X ^ (4.8 * Δ))⁻¹) +
        K2 * (X ^ (-(15 * Δ)) * (X ^ (c0 - (d : ℝ) * Δ / 10 - 15 * Δ))⁻¹)
      = X ^ (-(15 * Δ)) * (K1 * (X ^ (4.8 * Δ))⁻¹ + K2 * (X ^ (c0 - (d : ℝ) * Δ / 10 - 15 * Δ))⁻¹) := by ring
    _ ≤ X ^ (-(15 * Δ)) * 1 := by
        apply mul_le_mul_of_nonneg_left _ p3.le; linarith
    _ = _ := mul_one _

lemma claim_eq6_Hbound (P : ℤ[X]) (pr : Prm) (ν : ℕ) (bd : Bands) (hν1 : 1 ≤ ν)
    (hCP : pr.CP ≤ ν) (hΔ : 0 < Dl P.natDegree pr) (hB : BandsOK P pr ν bd) :
    bd.H ≤ ⌈4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr⌉₊ := by
  obtain ⟨hH1, hbot, htop, hcont, hlen⟩ := hB
  have tele : ∀ n, n < bd.H → ∑ h ∈ Finset.range (n + 1),
      ((bd.top h : ℝ) - bd.bot h) = bd.top n - bd.bot 0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (by omega), hcont n (by omega)]
      ring
  have hsum := tele (bd.H - 1) (by omega)
  rw [show bd.H - 1 + 1 = bd.H by omega, htop, hbot] at hsum
  have hlow : ∀ h ∈ Finset.range bd.H,
      Dl P.natDegree pr * ν / 4 ≤ ((bd.top h : ℝ) - bd.bot h) :=
    fun h hh => (hlen h (Finset.mem_range.1 hh)).1
  have hcn := Finset.card_nsmul_le_sum _ _ _ hlow
  rw [Finset.card_range, nsmul_eq_mul, hsum] at hcn
  have hνr : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
  have hCPr : (pr.CP : ℝ) ≤ ν := by exact_mod_cast hCP
  have hA : (0 : ℝ) ≤ ((2 * Aex ν : ℕ) : ℝ) := by positivity
  push_cast at hcn hA
  have key : (bd.H : ℝ) * (Dl P.natDegree pr * ν) ≤ 4 * (((P.natDegree : ℝ) + 1) * ν) := by
    nlinarith
  have hle : (bd.H : ℝ) ≤ 4 * ((P.natDegree : ℝ) + 1) / Dl P.natDegree pr := by
    rw [le_div_iff₀ hΔ]
    have hν0 : (0 : ℝ) < ν := by linarith
    nlinarith
  exact Nat.cast_le.1 (hle.trans (Nat.le_ceil _))


structure claim_eq6_Hyps (ct : Ctx) (c0 : ℝ) (l' : ℕ) where
  hd3 : 3 ≤ ct.d
  hb : 2 ≤ ct.b
  hν : 1 ≤ ct.ν
  hc0 : 0 < c0
  hSep : SepOK ct.d ct.pr.m ct.pr.E ct.pr.a0 c0 l'
  hk : l' ≤ ct.pr.k
  ha1 : lam ct.d ≤ ct.pr.a0
  hνc : ((ct.d : ℝ) + 1) < c0 * ct.ν
  hΔ : 0 < ct.Δ
  hm : 1 ≤ ct.pr.m
  ll : Fin ct.H → ℤ
  ee : Fin ct.H → ℕ
  ee' : Fin ct.H → ℕ
  hll : ∀ i, 0 ≤ ll i ∧ ll i ≤ lmax ct.d
  hee : ∀ i, ee i ∈ digitSet ct.pr.m ct.pr.E ct.pr.k
  hee' : ∀ i, ee' i ∈ digitSet ct.pr.m ct.pr.E ct.pr.k
  hp : ∀ i : Fin ct.H, ct.bd.p i = ⌈2 * lam ct.d * ((ll i : ℝ) +
      ((ee i : ℝ) - ee' i) / (ct.pr.m : ℝ) ^ ct.pr.k) * ct.ν⌉₊
  ha : ∀ i : Fin ct.H, ct.bd.a i =
      ⌊(ct.pr.a0 + lam ct.d * ee i / (ct.pr.m : ℝ) ^ ct.pr.k) * ct.ν⌋₊
  hppos : ∀ i : Fin ct.H, 0 < ct.bd.p i

lemma claim_eq6_KP_nonneg (P : ℤ[X]) : 0 ≤ claim_eq6_KP P := by
  unfold claim_eq6_KP
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)

lemma claim_eq6_card (H Hmax N d : ℕ) (hH : H ≤ Hmax) (hN : N ≤ d) (pp : ℕ)
    (h0 : Option (Fin H)) :
    (Fintype.piFinset (fun i : Fin N =>
      if i.val < pp then (univ : Finset (Option (Fin H))) else univ.erase h0)).card
      ≤ (Hmax + 1) ^ d := by
  rw [Fintype.card_piFinset]
  calc ∏ i : Fin N, (if i.val < pp then (univ : Finset (Option (Fin H))) else univ.erase h0).card
      ≤ ∏ _i : Fin N, (Hmax + 1) := by
        apply Finset.prod_le_prod' 
        intro i _
        have h1 : (univ : Finset (Option (Fin H))).card = H + 1 := by simp
        split_ifs
        · omega
        · have := Finset.card_erase_le (s := (univ : Finset (Option (Fin H)))) (a := h0)
          omega
    _ = (Hmax + 1) ^ N := by simp
    _ ≤ (Hmax + 1) ^ d := Nat.pow_le_pow_right (by omega) hN

/-- the common bound of one term -/
noncomputable def claim_eq6_B (ct : Ctx) (c0 : ℝ) : ℝ :=
  (ct.d : ℝ) * ct.Xr ^ (-(19.8 * ct.Δ)) +
      (ct.d : ℝ) * 2 ^ ct.d * claim_eq6_KP ct.P *
        (ct.Xr ^ ((ct.d : ℝ) * ct.Δ / 10) * ct.Xr ^ (-c0))

set_option maxHeartbeats 4000000 in
lemma claim_eq6_core (ct : Ctx) (c0 : ℝ) (l' : ℕ) (hy : claim_eq6_Hyps ct c0 l')
    (Hmax : ℕ) (hH : ct.H ≤ Hmax) (e : ℕ) (hde : ct.d = e + 2)
    (x : ℤ) (hx0 : 0 ≤ x) (hx4 : x < 4 * (ct.Xn : ℤ)) (M : ℕ) (hM : M ∈ ct.Mset)
    (hW : ∀ τ ∈ ct.active, H4.dist1 (ct.phi τ x M) < ct.sig τ)
    (h : Fin ct.H) (u : Fin ct.H → ℤ) (y : ℤ)
    (hu : ∀ i, |(u i : ℝ)| ≤ ct.Xr ^ (ct.Δ / 10)) (hy' : |(y : ℝ)| ≤ ct.Xr ^ (ct.Δ / 10))
    (S w : ℤ) (hSdef : S = (∑ i : Fin ct.H, (if i = h then 0 else ct.q i M * u i)) +
      (ct.Q : ℤ) * y) (hwdef : w = ct.q h M * u h) :
    H4.dist1 (((ct.P.eval (x + S + w) - ct.P.eval (x + S) -
        w * (derivative ct.P).eval (x + S) : ℤ) : ℝ) / (ct.b : ℝ) ^ (ct.bd.p h))
      ≤ (ct.d : ℝ) * ((ct.d : ℝ) * (((Hmax : ℝ) + 1) ^ ct.d * claim_eq6_B ct c0)) := by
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
  have hBnn : 0 ≤ claim_eq6_B ct c0 := by
    unfold claim_eq6_B
    have := claim_eq6_KP_nonneg ct.P
    positivity
  have hterm : ∀ m ∈ range (e + 1), ∀ k ∈ range (m + 1), ∀ g ∈
      Fintype.piFinset (fun i : Fin (m - k + k) =>
        if i.val < m - k then (univ : Finset (Option (Fin ct.H))) else univ.erase (some h)),
      H4.dist1 ((((hasseDeriv (m + 2) ct.P).eval x * (w ^ 2 * (((k : ℤ) + 1) * ∏ i, t (g i))) : ℤ) : ℝ)
        / (ct.b : ℝ) ^ (ct.bd.p h)) ≤ claim_eq6_B ct c0 := by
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
    exact claim_eq6_term ct hy.hd3 hy.hb hy.hν c0 hy.hc0 l' hy.hSep hy.hk hy.ha1 hy.hνc hy.hΔ
      hy.hm hy.ll hy.ee hy.ee' hy.hll hy.hee hy.hee' hy.hp hy.ha hy.hppos x hx0 hx4 M hM hW h L j hn
      _ hcm
  rw [hRint]
  simp only [Int.cast_sum, Finset.sum_div]
  refine (claim_eq6_dist1_sum_le _ _).trans ?_
  have hX0 : 0 ≤ ((Hmax : ℝ) + 1) ^ ct.d * claim_eq6_B ct c0 := by positivity
  have hdR : (0 : ℝ) ≤ ct.d := by positivity
  have step : ∀ m ∈ range (e + 1), H4.dist1 (∑ k ∈ range (m + 1), ∑ g ∈
      Fintype.piFinset (fun i : Fin (m - k + k) =>
        if i.val < m - k then (univ : Finset (Option (Fin ct.H))) else univ.erase (some h)),
      (((hasseDeriv (m + 2) ct.P).eval x * (w ^ 2 * (((k : ℤ) + 1) * ∏ i, t (g i))) : ℤ) : ℝ)
        / (ct.b : ℝ) ^ (ct.bd.p h)) ≤ ct.d * (((Hmax : ℝ) + 1) ^ ct.d * claim_eq6_B ct c0) := by
    intro m hm
    have hm' := mem_range.1 hm
    refine (claim_eq6_dist1_sum_le _ _).trans ?_
    calc ∑ k ∈ range (m + 1), H4.dist1 (∑ g ∈
          Fintype.piFinset (fun i : Fin (m - k + k) =>
            if i.val < m - k then (univ : Finset (Option (Fin ct.H))) else univ.erase (some h)),
          (((hasseDeriv (m + 2) ct.P).eval x * (w ^ 2 * (((k : ℤ) + 1) * ∏ i, t (g i))) : ℤ) : ℝ)
            / (ct.b : ℝ) ^ (ct.bd.p h))
        ≤ ∑ k ∈ range (m + 1), (((Hmax : ℝ) + 1) ^ ct.d * claim_eq6_B ct c0) := by
          refine sum_le_sum fun k hk => ?_
          have hk' := mem_range.1 hk
          refine (claim_eq6_dist1_sum_le _ _).trans ?_
          calc _ ≤ ∑ g ∈ Fintype.piFinset (fun i : Fin (m - k + k) =>
                if i.val < m - k then (univ : Finset (Option (Fin ct.H))) else univ.erase (some h)),
                claim_eq6_B ct c0 := sum_le_sum fun g hg => hterm m hm k hk g hg
            _ = _ := by rw [sum_const, nsmul_eq_mul]
            _ ≤ ((Hmax : ℝ) + 1) ^ ct.d * claim_eq6_B ct c0 := by
                apply mul_le_mul_of_nonneg_right _ hBnn
                have := claim_eq6_card ct.H Hmax (m - k + k) ct.d hH (by omega) (m - k) (some h)
                exact_mod_cast this
      _ = ((m : ℝ) + 1) * (((Hmax : ℝ) + 1) ^ ct.d * claim_eq6_B ct c0) := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ ct.d * (((Hmax : ℝ) + 1) ^ ct.d * claim_eq6_B ct c0) := by
          apply mul_le_mul_of_nonneg_right _ hX0
          exact_mod_cast (by omega : m + 1 ≤ ct.d)
  calc _ ≤ ∑ m ∈ range (e + 1), (ct.d : ℝ) * (((Hmax : ℝ) + 1) ^ ct.d * claim_eq6_B ct c0) :=
        sum_le_sum step
    _ = ((e : ℝ) + 1) * ((ct.d : ℝ) * (((Hmax : ℝ) + 1) ^ ct.d * claim_eq6_B ct c0)) := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (ct.d : ℝ) * ((ct.d : ℝ) * (((Hmax : ℝ) + 1) ^ ct.d * claim_eq6_B ct c0)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (by omega : e + 1 ≤ ct.d)


lemma claim_eq6_nfold0 (E : Finset ℕ) (h0 : 0 ∈ E) : ∀ n, (0 : ℕ) ∈ nfold E n := by
  intro n
  induction n with
  | zero => simp [nfold]
  | succ n ih => rw [nfold_succ_eq]; exact Finset.mem_add.2 ⟨0, ih, 0, h0, rfl⟩

lemma claim_eq6_m_ge (d m : ℕ) (E : Finset ℕ) (hd : 3 ≤ d) (hE : HaightOK d m E) : 2 ≤ m := by
  obtain ⟨_, _, h0, _, h5⟩ := hE
  have hcard : 0 < ((nfold E d).image (· % m)).card :=
    Finset.card_pos.2 ⟨0 % m, mem_image.2 ⟨0, claim_eq6_nfold0 E h0 d, rfl⟩⟩
  nlinarith

lemma claim_eq6_tend (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) (K : ℝ) :
    ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν → K ≤ ((b : ℝ) ^ ν) ^ s := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have ht : Filter.Tendsto (fun ν : ℕ => ((b : ℝ) ^ ν) ^ s) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hs).comp (tendsto_pow_atTop_atTop_of_one_lt hb1)
  exact Filter.eventually_atTop.1 (ht.eventually_ge_atTop K)

set_option maxHeartbeats 4000000 in
theorem claim_eq6_proof (b : ℕ) (hb : 2 ≤ b) (P : ℤ[X]) (hd : 3 ≤ P.natDegree)
    (hlead : 0 < P.leadingCoeff) :
    Regime b P (fun pr => ForBands b P pr (fun cts => ∃ ν0 : ℕ, ∀ ν, ν0 ≤ ν →
      ∀ x : ℤ, 0 ≤ x → x < 4 * ((cts ν).Xn : ℤ) → ∀ M ∈ (cts ν).Mset, (cts ν).W 1 x M ≠ 0 →
      ∀ h : Fin (cts ν).H, ∀ (u : Fin (cts ν).H → ℤ) (y : ℤ),
        (∀ i, (|u i| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10)) →
        (|y| : ℝ) ≤ ((b : ℝ) ^ ν) ^ ((cts ν).Δ / 10) →
        let z : ℤ := x + ∑ i : Fin (cts ν).H, (if i = h then 0 else (cts ν).q i M * u i)
          + ((cts ν).Q : ℤ) * y
        dist1 (((P.eval (z + (cts ν).q h M * u h) - P.eval z
            - (cts ν).q h M * u h * (derivative P).eval z : ℤ) : ℝ) / (b : ℝ) ^ ((cts ν).bd.p h))
          ≤ ((b : ℝ) ^ ν) ^ (-(15 * (cts ν).Δ)))) := by
  intro m E hE a0 c0 l' ha1 ha2 hc0 hs CP hCP
  have hm2 : 2 ≤ m := claim_eq6_m_ge _ m E hd hE
  have hd0 : (0 : ℝ) < P.natDegree := by exact_mod_cast (by omega : 0 < P.natDegree)
  have hlam : 0 < lam P.natDegree := by unfold lam; positivity
  set K : ℝ := 2 * lam P.natDegree * ((P.natDegree : ℝ) + 15) / c0 with hK
  refine ⟨⌈K⌉₊, fun k hk hl' => ⟨1, one_pos, fun η1 hη1 _ => ⟨1, one_pos, fun χ hχ _ => ?_⟩⟩⟩
  intro ν1 bands hbands
  set pr : Prm := ⟨m, E, a0, k, CP, η1, χ⟩ with hpr
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hmk : (0 : ℝ) < (m : ℝ) ^ k := by positivity
  have hΔdef : Dl P.natDegree pr = 2 * lam P.natDegree / (m : ℝ) ^ k := rfl
  have hΔ : 0 < Dl P.natDegree pr := by rw [hΔdef]; positivity
  have hkK : K < (m : ℝ) ^ k := by
    have h1 : (k : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ k ≤ (m : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hmR k
    have h3 : K ≤ (k : ℝ) := (Nat.le_ceil K).trans (by exact_mod_cast hk)
    linarith
  have hgap : (P.natDegree : ℝ) * Dl P.natDegree pr / 10 + 15 * Dl P.natDegree pr < c0 := by
    have h1 : 2 * lam P.natDegree * ((P.natDegree : ℝ) + 15) < (m : ℝ) ^ k * c0 :=
      (div_lt_iff₀ hc0).1 hkK
    have h2 : Dl P.natDegree pr * ((P.natDegree : ℝ) + 15) < c0 := by
      rw [hΔdef, div_mul_eq_mul_div, div_lt_iff₀ hmk]
      linarith
    have h3 : (P.natDegree : ℝ) * Dl P.natDegree pr ≥ 0 := by positivity
    nlinarith
  set Δ : ℝ := Dl P.natDegree pr with hΔset
  set Hmax : ℕ := ⌈4 * ((P.natDegree : ℝ) + 1) / Δ⌉₊ with hHmax
  set KP : ℝ := claim_eq6_KP P with hKPdef
  have hKP0 : 0 ≤ KP := claim_eq6_KP_nonneg P
  set K0 : ℝ := (P.natDegree : ℝ) * ((P.natDegree : ℝ) * (((Hmax : ℝ) + 1) ^ P.natDegree)) with hK0
  have hK00 : 0 ≤ K0 := by positivity
  set K1 : ℝ := K0 * P.natDegree with hK1
  set K2 : ℝ := K0 * P.natDegree * 2 ^ P.natDegree * KP with hK2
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
  refine ⟨max (max ν1 (max CP 1)) (max νa (max νb νc)),
    fun ν hν x hx0 hx4 M hM hW h u y hu hy' => ?_⟩
  have hν1 : ν1 ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hν
  have hνCP : CP ≤ ν :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνone : 1 ≤ ν :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hν
  have hνa' : νa ≤ ν := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hν
  have hνb' : νb ≤ ν :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hν
  have hνc' : νc ≤ ν :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hν
  have hband := hbands ν hν1
  have hH : (bands ν).H ≤ Hmax := claim_eq6_Hbound P pr ν (bands ν) hνone hνCP hΔ hband
  have hex := fun i : Fin (bands ν).H => (hband.2.2.2.2 i i.2).2.2.2.2
  choose ll hll0 hll1 ee hee ee' hee' hpe hae using hex
  have hppos : ∀ i : Fin (bands ν).H, 0 < (bands ν).p i := by
    intro i
    obtain ⟨hl1, _, hl3, _⟩ := hband.2.2.2.2 i i.2
    have h1 : (0 : ℝ) < Dl P.natDegree pr * ν / 4 := by
      have : (0 : ℝ) < ν := by exact_mod_cast hνone
      positivity
    have h2 : (bands ν).bot i < (bands ν).top i := by
      exact_mod_cast (by linarith : ((bands ν).bot i : ℝ) < (bands ν).top i)
    omega
  have hy : claim_eq6_Hyps (⟨b, P, pr, ν, bands ν⟩ : Ctx) c0 l' :=
    { hd3 := hd, hb := hb, hν := hνone, hc0 := hc0, hSep := hs, hk := hl', ha1 := ha1,
      hνc := hνc ν hνc', hΔ := hΔ, hm := hE.1, ll := ll, ee := ee, ee' := ee',
      hll := fun i => ⟨hll0 i, hll1 i⟩, hee := hee, hee' := hee', hp := hpe, ha := hae,
      hppos := hppos }
  have hW' : ∀ τ ∈ (⟨b, P, pr, ν, bands ν⟩ : Ctx).active,
      H4.dist1 ((⟨b, P, pr, ν, bands ν⟩ : Ctx).phi τ x M) <
        (⟨b, P, pr, ν, bands ν⟩ : Ctx).sig τ := by
    intro τ hτ
    have h1 := Finset.prod_ne_zero_iff.1 hW τ hτ
    have hpos : 0 < (⟨b, P, pr, ν, bands ν⟩ : Ctx).sig τ := by
      unfold Ctx.sig
      apply Real.rpow_pos_of_pos
      have : (1 : ℝ) ≤ (b : ℝ) ^ ν := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))
      unfold Ctx.Xr; simp only; linarith
    rw [one_mul] at h1
    exact claim_eq6_ptent _ _ hpos h1
  have hde : (⟨b, P, pr, ν, bands ν⟩ : Ctx).d = (P.natDegree - 2) + 2 := by
    show P.natDegree = _; omega
  have core := claim_eq6_core (⟨b, P, pr, ν, bands ν⟩ : Ctx) c0 l' hy Hmax hH (P.natDegree - 2) hde
    x hx0 hx4 M hM hW' h u y hu hy'
    ((∑ i : Fin (⟨b, P, pr, ν, bands ν⟩ : Ctx).H, (if i = h then 0 else
        (⟨b, P, pr, ν, bands ν⟩ : Ctx).q i M * u i)) +
      ((⟨b, P, pr, ν, bands ν⟩ : Ctx).Q : ℤ) * y)
    ((⟨b, P, pr, ν, bands ν⟩ : Ctx).q h M * u h) rfl rfl
  intro z
  have hzS : z = x + ((∑ i : Fin (⟨b, P, pr, ν, bands ν⟩ : Ctx).H, (if i = h then 0 else
        (⟨b, P, pr, ν, bands ν⟩ : Ctx).q i M * u i)) +
      ((⟨b, P, pr, ν, bands ν⟩ : Ctx).Q : ℤ) * y) := by
    show (x + _) + _ = _
    ring
  rw [hzS]
  refine core.trans ?_
  have hfin := claim_eq6_final ((b : ℝ) ^ ν) Δ c0 K1 K2 P.natDegree
    (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ b))) hΔ hK1p hK2p (hνa ν hνa') (hνb ν hνb')
  have heq : (P.natDegree : ℝ) * ((P.natDegree : ℝ) * (((Hmax : ℝ) + 1) ^ P.natDegree *
      claim_eq6_B (⟨b, P, pr, ν, bands ν⟩ : Ctx) c0)) =
      K1 * ((b : ℝ) ^ ν) ^ (-(19.8 * Δ)) +
        K2 * (((b : ℝ) ^ ν) ^ ((P.natDegree : ℝ) * Δ / 10) * ((b : ℝ) ^ ν) ^ (-c0)) := by
    unfold claim_eq6_B
    have e1 : (⟨b, P, pr, ν, bands ν⟩ : Ctx).d = P.natDegree := rfl
    have e2 : (⟨b, P, pr, ν, bands ν⟩ : Ctx).Xr = (b : ℝ) ^ ν := rfl
    have e3 : (⟨b, P, pr, ν, bands ν⟩ : Ctx).Δ = Δ := rfl
    simp only [e1, e2, e3, hK1, hK2, hK0, hKPdef]
    ring
  exact le_of_eq_of_le heq hfin

example : type_of% @claim_eq6_proof = type_of% @claim_eq6 := rfl

end H4.Int
