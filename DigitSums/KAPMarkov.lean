import Mathlib

/-!
# Carry chain for `k`-term progressions (work package W5c)

Papers: `papers/D9-carries/carries_every_base.tex`, Proposition `pvr6-prop:markov4ap` (`k = 4`)
and its even-symmetry proof; `papers/D6-progressions/long_progressions.tex`, Lemma `pvus-lem:kAPmarkov`
(general `k`). Referee notes: `notes/round4-2026-11-25/verify/FU-KAP-referee.md`.

## Layout
* §A. Digits and carries of `x + j d`: recursion `carry_succ`, digit formula `bit_add`,
  `carry_le` (`c^{(j)} ≤ j`); the chain `step` on `St k = ∏_{j<k} {0,…,j}`, `cvec_succ`;
  every state reaches `0` in `⌈log₂ k⌉` steps (`iterate_step_zero_eq_zero`), so the reachable
  set is irreducible (`reach_irreducible`); loop at `0` (`loop_at_zero`, aperiodicity);
  `|S_k| = 4, 8, 14, 24` for `k = 3, 4, 5, 6` (`states_count`, kernel `decide`).
* §B. `E(γ)` on `(ℤ/2^λ)^2`; the involution `(x,d) ↦ (-1-x,-d)` complements all digits
  (`bit_compl`, `YI_neg_one_sub`); `E_neg` (`E(-γ) = E(γ)`), `conj_E`, `E_real`.
* §C. The transfer matrix `M k γ` and the exact identity `E(γ) = p_μ^T M(γ)^ℓ 1`
  (`Ssum_eq_transfer`, `E_eq_transfer`).
* §D. `M_neg` (`M(-γ) = conj M(γ)`), `M_neg_eigen`, contraction (`M_pow_norm_le`,
  `eigen_norm_le_one`), change of initial law (`change_initial`), the abstract
  "compare `ℓ` with `ℓ+1`" step `eigen_even` (λ₁ real and even), and the final error
  deduction `E_error`.
* §E. Pairwise independence: `sum_indep`, `cov_zero`, `cov_zero_of_lt` (general `k`),
  `markov4ap_cov` (`k = 4`, `μ ≥ 1`).

NOT formalized: analytic perturbation theory (existence of the simple eigenvalue `λ₁(γ)`, its
analyticity, the expansion `E = a λ₁^ℓ + O(ρ^ℓ)`, and the Taylor-coefficient comparison giving
`λ₁ = 1 - π²|γ|²/2 + O(|γ|⁴)`); these enter `eigen_even` and `E_error` as explicit hypotheses.
Also not formalized: the second-eigenvalue value `1/2`, the variance `ℓ/4`, the variant with
the bottom `v₁ ≤ 3` bits fixed (only its linear-algebra step `change_initial` is), and
Corollary `pvus-cor:kAP`.
-/

set_option linter.unusedSectionVars false

namespace DigitSums
namespace KAPMarkov

open Finset Matrix

/-! ## §A. Binary digits and the carries of `x + j d` -/

/-- The `i`-th binary digit of `u`. -/
def bit (u i : ℕ) : ℕ := u / 2 ^ i % 2

/-- The carry into position `n` of the addition `x + j d`, i.e.
`⌊((x mod 2^n) + j (d mod 2^n)) / 2^n⌋`. -/
def carry (n x d j : ℕ) : ℕ := (x % 2 ^ n + j * (d % 2 ^ n)) / 2 ^ n

theorem bit_lt (u i : ℕ) : bit u i < 2 := Nat.mod_lt _ (by norm_num)

theorem carry_zero (x d j : ℕ) : carry 0 x d j = 0 := by simp [carry, Nat.mod_one]

/-- The carry recursion: `c_{n+1} = ⌊(a_n + j b_n + c_n)/2⌋`. -/
theorem carry_succ (n x d j : ℕ) :
    carry (n + 1) x d j = (bit x n + j * bit d n + carry n x d j) / 2 := by
  unfold carry bit
  have h2 : 0 < 2 ^ n := by positivity
  rw [Nat.mod_pow_succ, Nat.mod_pow_succ]
  have : x % 2 ^ n + 2 ^ n * (x / 2 ^ n % 2) + j * (d % 2 ^ n + 2 ^ n * (d / 2 ^ n % 2))
      = (x % 2 ^ n + j * (d % 2 ^ n)) + 2 ^ n * (x / 2 ^ n % 2 + j * (d / 2 ^ n % 2)) := by ring
  rw [this, pow_succ, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ h2]
  congr 1; ring

/-- The digit formula: the `n`-th digit of `x + j d` is `a_n + j b_n + c_n mod 2`. -/
theorem bit_add (n x d j : ℕ) :
    bit (x + j * d) n = (bit x n + j * bit d n + carry n x d j) % 2 := by
  unfold bit carry
  have h2 : 0 < 2 ^ n := by positivity
  have hx := Nat.div_add_mod x (2 ^ n)
  have hd := Nat.div_add_mod d (2 ^ n)
  have : x + j * d = (x % 2 ^ n + j * (d % 2 ^ n)) + 2 ^ n * (x / 2 ^ n + j * (d / 2 ^ n)) := by
    conv_lhs => rw [← hx, ← hd]
    ring
  rw [this, Nat.add_mul_div_left _ _ h2]
  have e : (x % 2 ^ n + j * (d % 2 ^ n)) / 2 ^ n + (x / 2 ^ n + j * (d / 2 ^ n)) ≡
      x / 2 ^ n % 2 + j * (d / 2 ^ n % 2) + (x % 2 ^ n + j * (d % 2 ^ n)) / 2 ^ n [MOD 2] := by
    rw [add_comm]
    exact Nat.ModEq.add_right _ (Nat.ModEq.add (Nat.mod_modEq _ _).symm
      (Nat.ModEq.mul_left _ (Nat.mod_modEq _ _).symm))
  exact e

/-- The carry of `x + j d` is at most `j`. -/
theorem carry_le (n x d j : ℕ) : carry n x d j ≤ j := by
  unfold carry
  have h2 : 0 < 2 ^ n := by positivity
  have h1 := Nat.mod_lt x h2
  have h3 : d % 2 ^ n ≤ 2 ^ n := (Nat.mod_lt _ h2).le
  have h4 := Nat.mul_le_mul_left j h3
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul h2).2 (by nlinarith))

/-! ### The carry chain on the state space `∏_{j<k} {0, …, j}` -/

/-- Carry vectors `(c^{(0)}, …, c^{(k-1)})` with `c^{(j)} ∈ {0, …, j}` (the coordinate `j = 0`
is always `0`; it is kept for uniform indexing). -/
abbrev St (k : ℕ) := (j : Fin k) → Fin (j.val + 1)

/-- One step of the carry chain with input digits `(a, b)` of `(x, d)`:
`c^{(j)} ↦ ⌊(a + j b + c^{(j)})/2⌋`. -/
def step (k : ℕ) (a b : Fin 2) (c : St k) : St k := fun j =>
  ⟨(a.val + j.val * b.val + (c j).val) / 2, by
    have h1 := (c j).isLt
    have ha : a.val ≤ 1 := by omega
    have hb : b.val ≤ 1 := by omega
    have h3 : j.val * b.val ≤ j.val * 1 := Nat.mul_le_mul_left _ hb
    exact (Nat.div_lt_iff_lt_mul (by norm_num)).2 (by linarith)⟩

/-- The output digit of `x + j d` at a position with inputs `(a, b)` and incoming carry vector `c`. -/
def dig {k : ℕ} (a b : Fin 2) (c : St k) (j : Fin k) : ℕ := (a.val + j.val * b.val + (c j).val) % 2

/-- The `n`-th binary digit as an element of `Fin 2`. -/
def bitF (u n : ℕ) : Fin 2 := ⟨bit u n, bit_lt u n⟩

/-- The carry vector of `(x + j d)_{j<k}` into position `n`. -/
def cvec (k n x d : ℕ) : St k := fun j => ⟨carry n x d j.val, Nat.lt_succ_of_le (carry_le _ _ _ _)⟩

theorem cvec_zero (k x d : ℕ) : cvec k 0 x d = 0 := by
  funext j; ext; simp [cvec, carry_zero]

/-- Paper: D6, Lemma `pvus-lem:kAPmarkov`(1) (and D9, Prop. `pvr6-prop:markov4ap` for `k = 4`):
the carry vector of `x, x + d, …, x + (k-1)d` evolves by the chain `step`, reading the digits
`(a_n, b_n)` of `(x, d)` upward. -/
theorem cvec_succ (k n x d : ℕ) :
    cvec k (n + 1) x d = step k (bitF x n) (bitF d n) (cvec k n x d) := by
  funext j; ext; simp [cvec, step, bitF, carry_succ]

/-- The digits of `x + j d` are the output digits of the chain. -/
theorem bit_add_eq_dig (k n x d : ℕ) (j : Fin k) :
    bit (x + j.val * d) n = dig (bitF x n) (bitF d n) (cvec k n x d) j := by
  simp [dig, bitF, cvec, bit_add]

/-- One-step reachability in the carry chain. -/
def Edge (k : ℕ) (c c' : St k) : Prop := ∃ a b : Fin 2, step k a b c = c'

/-- `S_k`: the states reachable from `0`. -/
def Reach (k : ℕ) (c : St k) : Prop := Relation.ReflTransGen (Edge k) 0 c

theorem step_zero_zero (k : ℕ) (c : St k) (j : Fin k) :
    (step k 0 0 c j).val = (c j).val / 2 := by
  simp [step]

theorem iterate_step_zero (k m : ℕ) (c : St k) (j : Fin k) :
    ((step k 0 0)^[m] c j).val = (c j).val / 2 ^ m := by
  induction m generalizing c with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, step_zero_zero, Nat.div_div_eq_div_mul, pow_succ,
      mul_comm]

/-- Feeding the input `(0, 0)` halves every carry, so `0` is reached from every state in
`⌈log₂ k⌉` steps. -/
theorem iterate_step_zero_eq_zero (k : ℕ) (c : St k) :
    (step k 0 0)^[Nat.clog 2 k] c = 0 := by
  funext j; ext
  rw [iterate_step_zero]
  have h1 := (c j).isLt
  have h2 : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by norm_num) k
  have : (c j).val < 2 ^ Nat.clog 2 k := by have := j.isLt; omega
  simp [Nat.div_eq_of_lt this]

theorem reach_zero_of_iterate (k m : ℕ) (c : St k) :
    Relation.ReflTransGen (Edge k) c ((step k 0 0)^[m] c) := by
  induction m with
  | zero => exact Relation.ReflTransGen.refl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.tail ⟨0, 0, rfl⟩

/-- Paper: D6, Lemma `pvus-lem:kAPmarkov`(1). Every state of the carry chain reaches `0`; hence
the set `S_k` of states reachable from `0` is one communicating class (irreducible): any two
states of `S_k` are joined by a path inside the chain. -/
theorem reach_irreducible (k : ℕ) (c c' : St k) (_hc : Reach k c) (hc' : Reach k c') :
    Relation.ReflTransGen (Edge k) c c' := by
  have h := reach_zero_of_iterate k (Nat.clog 2 k) c
  rw [iterate_step_zero_eq_zero] at h
  exact h.trans hc'

/-- Paper: D6, Lemma `pvus-lem:kAPmarkov`(1): aperiodicity, via the loop `0 → 0`
(input `(0, 0)`). -/
theorem loop_at_zero (k : ℕ) : step k 0 0 (0 : St k) = 0 := by
  funext j; ext; simp [step]

/-! ### The number of reachable states (`|S_k| = 4, 8, 14, 24` for `k = 3, 4, 5, 6`) -/

/-- Breadth-first closure of `{0}` under the four steps. -/
def bfs (k : ℕ) : ℕ → Finset (St k)
  | 0 => {0}
  | t + 1 => bfs k t ∪ (bfs k t).biUnion
      (fun c => (Finset.univ : Finset (Fin 2 × Fin 2)).image (fun ab => step k ab.1 ab.2 c))

theorem bfs_reach (k : ℕ) : ∀ t, ∀ c ∈ bfs k t, Reach k c
  | 0, c, hc => by
    simp [bfs] at hc; subst hc; exact Relation.ReflTransGen.refl
  | t + 1, c, hc => by
    simp only [bfs, mem_union, mem_biUnion, mem_image, mem_univ, true_and] at hc
    rcases hc with hc | ⟨c₀, h₀, ⟨a, b⟩, rfl⟩
    · exact bfs_reach k t c hc
    · exact (bfs_reach k t c₀ h₀).tail ⟨a, b, rfl⟩

theorem bfs_mono (k t : ℕ) : bfs k t ⊆ bfs k (t + 1) := subset_union_left

theorem zero_mem_bfs (k : ℕ) : ∀ t, (0 : St k) ∈ bfs k t
  | 0 => by simp [bfs]
  | t + 1 => bfs_mono k t (zero_mem_bfs k t)

theorem reach_mem_bfs (k t : ℕ) (hfix : bfs k (t + 1) = bfs k t) (c : St k) (hc : Reach k c) :
    c ∈ bfs k t := by
  have h0 := zero_mem_bfs k t
  induction hc with
  | refl => exact h0
  | tail _ he ih =>
    obtain ⟨a, b, rfl⟩ := he
    rw [← hfix]
    simp only [bfs, mem_union, mem_biUnion, mem_image, mem_univ, true_and]
    exact Or.inr ⟨_, ih, ⟨a, b⟩, rfl⟩


theorem reach_finset_of_fix (k t : ℕ) (hfix : bfs k (t + 1) = bfs k t) :
    ∃ S : Finset (St k), S.card = (bfs k t).card ∧ ∀ c, c ∈ S ↔ Reach k c :=
  ⟨bfs k t, rfl, fun c => ⟨bfs_reach k t c, reach_mem_bfs k t hfix c⟩⟩

-- kernel `decide` on the explicit breadth-first closure (small finite computations)
theorem bfs3 : (bfs 3 3).card = 4 ∧ bfs 3 4 = bfs 3 3 := by decide
theorem bfs4 : (bfs 4 3).card = 8 ∧ bfs 4 4 = bfs 4 3 := by decide
set_option maxRecDepth 100000 in
theorem bfs5 : (bfs 5 4).card = 14 ∧ bfs 5 5 = bfs 5 4 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem bfs6 : (bfs 6 4).card = 24 ∧ bfs 6 5 = bfs 6 4 := by decide +kernel

/-- Paper: D6, Lemma `pvus-lem:kAPmarkov`(1), parenthetical, and D9, proof of
Prop. `pvr6-prop:markov4ap` ("8 reachable states"): the set `S_k` of carry vectors reachable
from `0` has `4, 8, 14, 24` elements for `k = 3, 4, 5, 6`. -/
theorem states_count :
    (∃ S : Finset (St 3), S.card = 4 ∧ ∀ c, c ∈ S ↔ Reach 3 c) ∧
    (∃ S : Finset (St 4), S.card = 8 ∧ ∀ c, c ∈ S ↔ Reach 4 c) ∧
    (∃ S : Finset (St 5), S.card = 14 ∧ ∀ c, c ∈ S ↔ Reach 5 c) ∧
    (∃ S : Finset (St 6), S.card = 24 ∧ ∀ c, c ∈ S ↔ Reach 6 c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← bfs3.1]; exact reach_finset_of_fix 3 3 bfs3.2
  · rw [← bfs4.1]; exact reach_finset_of_fix 4 3 bfs4.2
  · rw [← bfs5.1]; exact reach_finset_of_fix 5 4 bfs5.2
  · rw [← bfs6.1]; exact reach_finset_of_fix 6 4 bfs6.2

/-! ## §B. The expectation `E(γ)` and the complement involution -/

/-- `e(t) = exp(2π i t)`. -/
noncomputable def eC (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

theorem eC_add (s t : ℝ) : eC (s + t) = eC s * eC t := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem eC_zero : eC 0 = 1 := by simp [eC]

theorem eC_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ) : eC (∑ i ∈ S, f i) = ∏ i ∈ S, eC (f i) := by
  unfold eC; push_cast; rw [mul_sum, Complex.exp_sum]

theorem conj_eC (t : ℝ) : (starRingEnd ℂ) (eC t) = eC (-t) := by
  unfold eC; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; push_cast; ring

theorem norm_eC (t : ℝ) : ‖eC t‖ = 1 := by
  unfold eC
  rw [show (2 * Real.pi * Complex.I * t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `Y_I(u) = ∑_{i ∈ I} (ε_i(u) - 1/2)`, `I = {μ, …, λ-1}`. -/
noncomputable def YI (μ lam : ℕ) (u : ℕ) : ℝ := ∑ i ∈ Ico μ lam, ((bit u i : ℝ) - 1 / 2)

/-- The unnormalized sum `∑_{x,d ∈ ℤ/2^λ} ∏_{j<k} e(γ_j Y_I(x + j d))`. -/
noncomputable def Ssum (k μ lam : ℕ) (γ : Fin k → ℝ) : ℂ :=
  ∑ x : ZMod (2 ^ lam), ∑ d : ZMod (2 ^ lam),
    ∏ j : Fin k, eC (γ j * YI μ lam (x + (j.val : ZMod (2 ^ lam)) * d).val)

/-- `E(γ) = E_{(x,d) ∈ (ℤ/2^λ)^2} ∏_{j<k} e(γ_j Y_I(x + j d))`, with `x + j d` reduced mod `2^λ`. -/
noncomputable def E (k μ lam : ℕ) (γ : Fin k → ℝ) : ℂ :=
  (1 / ((2 : ℂ) ^ lam * 2 ^ lam)) * Ssum k μ lam γ

/-- Complementing: the `i`-th digit of `2^λ - 1 - v` is `1 - ε_i(v)` for `i < λ`. -/
theorem bit_compl {lam v i : ℕ} (hv : v < 2 ^ lam) (hi : i < lam) :
    bit (2 ^ lam - 1 - v) i = 1 - bit v i := by
  unfold bit
  have hpos : 0 < 2 ^ i := by positivity
  obtain ⟨P', hP'⟩ : ∃ P', 2 ^ (lam - i) = 2 * P' :=
    ⟨2 ^ (lam - i - 1), by rw [← pow_succ']; congr 1; omega⟩
  have hsplit : 2 ^ lam = 2 ^ i * (2 * P') := by rw [← hP', ← pow_add]; congr 1; omega
  have hv' := Nat.div_add_mod v (2 ^ i)
  have hr := Nat.mod_lt v hpos
  generalize v / 2 ^ i = q at hv' ⊢
  generalize v % 2 ^ i = r at hv' hr ⊢
  generalize 2 ^ i = T at hpos hsplit hv' hr ⊢
  rw [hsplit] at hv ⊢
  subst hv'
  have hq : q < 2 * P' := by
    by_contra h; push Not at h
    have := Nat.mul_le_mul_left T h; nlinarith
  obtain ⟨s, hs⟩ : ∃ s, 2 * P' = q + 1 + s := ⟨2 * P' - q - 1, by omega⟩
  have key : T * (2 * P') - 1 - (T * q + r) = (T - 1 - r) + T * s := by
    rw [hs, mul_add, mul_add, mul_one]; omega
  rw [key, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), zero_add]
  have : s = 2 * P' - q - 1 := by omega
  subst this
  omega

theorem val_neg_one_sub {n : ℕ} [NeZero n] (u : ZMod n) : (-1 - u).val = n - 1 - u.val := by
  have hu := ZMod.val_lt u
  have : (-1 - u : ZMod n) = ((n - 1 - u.val : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp
  rw [this, ZMod.val_natCast_of_lt (by omega)]

/-- Complementing all digits below `λ` negates `Y_I` (for `I ⊆ [0, λ)`). -/
theorem YI_neg_one_sub (μ lam : ℕ) (u : ZMod (2 ^ lam)) :
    YI μ lam (-1 - u).val = - YI μ lam u.val := by
  unfold YI
  rw [← sum_neg_distrib]
  refine sum_congr rfl (fun i hi => ?_)
  have hi' : i < lam := (mem_Ico.1 hi).2
  rw [val_neg_one_sub, bit_compl (ZMod.val_lt u) hi']
  have hb := bit_lt u.val i
  rw [Nat.cast_sub (by omega)]
  push_cast; ring

/-- Paper: D6, Lemma `pvus-lem:kAPmarkov`(2), first assertion (and the involution step in the
proof of D9, Prop. `pvr6-prop:markov4ap`): `E(-γ) = E(γ)` for every `k, μ, λ` and every
`γ ∈ ℝ^k`, via the involution `(x, d) ↦ (-1 - x, -d)` of `(ℤ/2^λ)^2`. -/
theorem Ssum_neg (k μ lam : ℕ) (γ : Fin k → ℝ) : Ssum k μ lam (-γ) = Ssum k μ lam γ := by
  unfold Ssum
  refine Fintype.sum_equiv (Equiv.subLeft (-1 : ZMod (2 ^ lam))) _ _ (fun x => ?_)
  refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun d => ?_)
  refine prod_congr rfl (fun j _ => ?_)
  simp only [Equiv.subLeft_apply, Equiv.neg_apply, Pi.neg_apply]
  rw [show (-1 - x + (j.val : ZMod (2 ^ lam)) * -d) = -1 - (x + (j.val : ZMod (2 ^ lam)) * d) by
    ring, YI_neg_one_sub]
  ring_nf

theorem E_neg (k μ lam : ℕ) (γ : Fin k → ℝ) : E k μ lam (-γ) = E k μ lam γ := by
  rw [E, E, Ssum_neg]

theorem conj_Ssum (k μ lam : ℕ) (γ : Fin k → ℝ) :
    (starRingEnd ℂ) (Ssum k μ lam γ) = Ssum k μ lam (-γ) := by
  unfold Ssum
  simp only [map_sum, map_prod, conj_eC]
  refine sum_congr rfl (fun x _ => sum_congr rfl (fun d _ => prod_congr rfl (fun j _ => ?_)))
  simp only [Pi.neg_apply]; ring_nf

/-- `E(-γ)` is the complex conjugate of `E(γ)`. -/
theorem conj_E (k μ lam : ℕ) (γ : Fin k → ℝ) :
    (starRingEnd ℂ) (E k μ lam γ) = E k μ lam (-γ) := by
  rw [E, E, map_mul, conj_Ssum]
  congr 1
  simp only [map_div₀, map_one, map_mul, map_pow, map_ofNat]

/-- Paper: D6, Lemma `pvus-lem:kAPmarkov`(2): `E(γ)` is real. -/
theorem E_real (k μ lam : ℕ) (γ : Fin k → ℝ) : (E k μ lam γ).im = 0 := by
  have h : (starRingEnd ℂ) (E k μ lam γ) = E k μ lam γ := by rw [conj_E, E_neg]
  exact Complex.conj_eq_iff_im.1 h

/-! ## §C. The transfer matrix `M(γ)` and `E(γ) = p_μ^T M(γ)^ℓ 1` -/

/-- The weight of the input `(a, b)` at the state `c`: `e(∑_j γ_j (digit of x + j d - 1/2))`. -/
noncomputable def wt {k : ℕ} (γ : Fin k → ℝ) (a b : Fin 2) (c : St k) : ℂ :=
  eC (∑ j, γ j * ((dig a b c j : ℝ) - 1 / 2))

/-- The transfer matrix: `M(γ)_{c,c'} = 1/4 ∑_{(a,b) : c → c'} e(∑_j γ_j (digit_j - 1/2))`. -/
noncomputable def M (k : ℕ) (γ : Fin k → ℝ) : Matrix (St k) (St k) ℂ := fun c c' =>
  (1 / 4 : ℂ) * ∑ ab : Fin 2 × Fin 2, if step k ab.1 ab.2 c = c' then wt γ ab.1 ab.2 c else 0

theorem M_mulVec (k : ℕ) (γ : Fin k → ℝ) (v : St k → ℂ) (c : St k) :
    (M k γ *ᵥ v) c = (1 / 4 : ℂ) * ∑ ab : Fin 2 × Fin 2, wt γ ab.1 ab.2 c * v (step k ab.1 ab.2 c) := by
  simp only [Matrix.mulVec, dotProduct, M, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun ab _ => ?_)
  simp [ite_mul, mul_assoc]

/-- The run product `∏_{t<n} wt(a_t, b_t, c_t)` of the chain started at `c` on the digits of
`(x, d)`, lowest digit first. -/
noncomputable def F {k : ℕ} (γ : Fin k → ℝ) : ℕ → St k → ℕ → ℕ → ℂ
  | 0, _, _, _ => 1
  | n + 1, c, x, d =>
      wt γ (bitF x 0) (bitF d 0) c * F γ n (step k (bitF x 0) (bitF d 0) c) (x / 2) (d / 2)

theorem sum_range_mul_split {R : Type*} [AddCommMonoid R] (g n : ℕ) (f : ℕ → R) :
    ∑ u ∈ range (g * n), f u = ∑ a ∈ range g, ∑ u ∈ range n, f (a + g * u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show g * (n + 1) = g * n + g by ring, sum_range_add, ih]
    simp only [sum_range_succ, sum_add_distrib]
    congr 1
    refine sum_congr rfl (fun a _ => by rw [add_comm])

theorem bitF_two_mul (u : ℕ) : bitF (0 + 2 * u) 0 = 0 := by
  ext; simp [bitF, bit]

theorem bitF_two_mul_one (u : ℕ) : bitF (1 + 2 * u) 0 = 1 := by
  ext; simp only [bitF, bit, pow_zero, Nat.div_one]; omega

/-- The block-sum identity: `∑_{x,d < 2^n} F_n(c, x, d) = 4^n (M(γ)^n 1)(c)`. -/
theorem sum_F (k : ℕ) (γ : Fin k → ℝ) (n : ℕ) (c : St k) :
    ∑ x ∈ range (2 ^ n), ∑ d ∈ range (2 ^ n), F γ n c x d
      = 4 ^ n * (((M k γ) ^ n) *ᵥ (fun _ => (1 : ℂ))) c := by
  induction n generalizing c with
  | zero => simp [F]
  | succ n ih =>
    rw [pow_succ' 2 n, sum_range_mul_split]
    simp only [sum_range_mul_split 2 (2 ^ n) (fun d => F γ (n + 1) c _ d)]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    have h0 : ∀ u : ℕ, 2 * u / 2 = u := fun u => by omega
    have h1 : ∀ u : ℕ, (1 + 2 * u) / 2 = u := fun u => by omega
    have hb0 : ∀ u : ℕ, bitF (2 * u) 0 = 0 := fun u => by rw [← zero_add (2 * u), bitF_two_mul]
    simp only [F, bitF_two_mul_one, h1, hb0, h0, sum_add_distrib, ← mul_sum, ih]
    rw [pow_succ' (M k γ), ← Matrix.mulVec_mulVec, M_mulVec]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    ring

theorem bit_mod_two_pow (y lam i : ℕ) (hi : i < lam) : bit (y % 2 ^ lam) i = bit y i := by
  unfold bit
  rw [show 2 ^ lam = 2 ^ i * 2 ^ (lam - i) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact dvd_pow_self 2 (by omega)

theorem YI_mod (μ lam y : ℕ) : YI μ lam (y % 2 ^ lam) = YI μ lam y := by
  unfold YI
  refine sum_congr rfl (fun i hi => ?_)
  rw [bit_mod_two_pow _ _ _ (mem_Ico.1 hi).2]

theorem val_add_mul (lam : ℕ) (x d : ZMod (2 ^ lam)) (j : ℕ) :
    (x + (j : ZMod (2 ^ lam)) * d).val = (x.val + j * d.val) % 2 ^ lam := by
  rw [← ZMod.val_natCast]
  congr 1
  push_cast
  simp [ZMod.natCast_val]

/-- The product over `j` is the product of the weights along the run of the chain. -/
theorem prod_eq_prod_wt (k μ lam : ℕ) (γ : Fin k → ℝ) (x d : ℕ) :
    ∏ j : Fin k, eC (γ j * YI μ lam (x + j.val * d))
      = ∏ i ∈ Ico μ lam, wt γ (bitF x i) (bitF d i) (cvec k i x d) := by
  unfold YI wt
  rw [← eC_sum, ← eC_sum]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [bit_add_eq_dig]

theorem bitF_div (x n : ℕ) : bitF (x / 2 ^ n) 0 = bitF x n := by
  ext; simp [bitF, bit]

theorem F_eq_prod (k : ℕ) (γ : Fin k → ℝ) (x d : ℕ) : ∀ t n : ℕ,
    F γ t (cvec k n x d) (x / 2 ^ n) (d / 2 ^ n)
      = ∏ s ∈ range t, wt γ (bitF x (n + s)) (bitF d (n + s)) (cvec k (n + s) x d)
  | 0, n => by simp [F]
  | t + 1, n => by
    rw [F, bitF_div, bitF_div, ← cvec_succ, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
      ← pow_succ, F_eq_prod k γ x d t (n + 1), prod_range_succ']
    have hp : ∏ s ∈ range t, wt γ (bitF x (n + 1 + s)) (bitF d (n + 1 + s)) (cvec k (n + 1 + s) x d)
        = ∏ s ∈ range t, wt γ (bitF x (n + (s + 1))) (bitF d (n + (s + 1)))
          (cvec k (n + (s + 1)) x d) :=
      prod_congr rfl (fun s _ => by rw [show n + 1 + s = n + (s + 1) by ring])
    rw [hp, add_zero, mul_comm]

theorem cvec_split (k μ a b u v : ℕ) (_ha : a < 2 ^ μ) (_hb : b < 2 ^ μ) :
    cvec k μ (a + 2 ^ μ * u) (b + 2 ^ μ * v) = cvec k μ a b := by
  funext j; ext
  simp only [cvec, carry]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]

theorem sum_zmod_eq_sum_range (n : ℕ) [NeZero n] (g : ℕ → ℂ) :
    ∑ x : ZMod n, g x.val = ∑ i ∈ range n, g i := by
  refine Finset.sum_bij' (fun x _ => x.val) (fun i _ => (i : ZMod n)) ?_ ?_ ?_ ?_ ?_
  · intro x _; exact mem_range.2 (ZMod.val_lt x)
  · intro i _; exact mem_univ _
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro i hi; exact ZMod.val_natCast_of_lt (mem_range.1 hi)
  · intro x _; rfl

/-- Paper: D6, Lemma `pvus-lem:kAPmarkov`, proof of (1) (and D9, proof of
Prop. `pvr6-prop:markov4ap`): the exact transfer-matrix formula
`∑_{x,d ∈ ℤ/2^λ} ∏_j e(γ_j Y_I(x + j d)) = 4^ℓ ∑_{a,b < 2^μ} (M(γ)^ℓ 1)(c_μ(a, b))`,
i.e. `E(γ) = p_μ^T M(γ)^ℓ 1` with `p_μ` the law of the carry vector `c_μ` into position `μ`. -/
theorem Ssum_eq_transfer (k μ lam : ℕ) (hμ : μ ≤ lam) (γ : Fin k → ℝ) :
    Ssum k μ lam γ = 4 ^ (lam - μ) * ∑ a ∈ range (2 ^ μ), ∑ b ∈ range (2 ^ μ),
      (((M k γ) ^ (lam - μ)) *ᵥ (fun _ => (1 : ℂ))) (cvec k μ a b) := by
  unfold Ssum
  have hv : ∀ (x d : ZMod (2 ^ lam)) (j : Fin k),
      YI μ lam (x + ((j.val : ℕ) : ZMod (2 ^ lam)) * d).val = YI μ lam (x.val + j.val * d.val) := by
    intro x d j; rw [val_add_mul, YI_mod]
  simp only [hv]
  rw [sum_zmod_eq_sum_range (2 ^ lam)
    (fun a => ∑ d : ZMod (2 ^ lam), ∏ j : Fin k, eC (γ j * YI μ lam (a + j.val * d.val)))]
  have h2 : ∀ a : ℕ, ∑ d : ZMod (2 ^ lam), ∏ j : Fin k, eC (γ j * YI μ lam (a + j.val * d.val))
      = ∑ b ∈ range (2 ^ lam), ∏ j : Fin k, eC (γ j * YI μ lam (a + j.val * b)) := fun a =>
    sum_zmod_eq_sum_range _ (fun b => ∏ j : Fin k, eC (γ j * YI μ lam (a + j.val * b)))
  simp only [h2]
  simp only [prod_eq_prod_wt, prod_Ico_eq_prod_range]
  have hsplit : 2 ^ lam = 2 ^ μ * 2 ^ (lam - μ) := by rw [← pow_add]; congr 1; omega
  rw [hsplit, sum_range_mul_split]
  have h3 : ∀ a : ℕ, ∑ d ∈ range (2 ^ μ * 2 ^ (lam - μ)), ∏ s ∈ range (lam - μ),
      wt γ (bitF a (μ + s)) (bitF d (μ + s)) (cvec k (μ + s) a d)
      = ∑ b ∈ range (2 ^ μ), ∑ v ∈ range (2 ^ (lam - μ)), ∏ s ∈ range (lam - μ),
      wt γ (bitF a (μ + s)) (bitF (b + 2 ^ μ * v) (μ + s)) (cvec k (μ + s) a (b + 2 ^ μ * v)) :=
    fun a => sum_range_mul_split _ _ _
  simp only [h3]
  rw [mul_sum]
  refine sum_congr rfl (fun a ha => ?_)
  rw [sum_comm, mul_sum]
  refine sum_congr rfl (fun b hb => ?_)
  rw [← sum_F]
  refine sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => ?_))
  have ha' := mem_range.1 ha
  have hb' := mem_range.1 hb
  rw [← F_eq_prod, cvec_split k μ a b u v ha' hb']
  have hpos : 0 < 2 ^ μ := by positivity
  rw [Nat.add_mul_div_left _ _ hpos, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ha',
    Nat.div_eq_of_lt hb', zero_add, zero_add]

/-- `E(γ) = 4^{-μ} ∑_{a,b<2^μ} (M(γ)^ℓ 1)(c_μ(a,b)) = p_μ^T M(γ)^ℓ 1`, `ℓ = λ - μ`. -/
theorem E_eq_transfer (k μ lam : ℕ) (hμ : μ ≤ lam) (γ : Fin k → ℝ) :
    E k μ lam γ = (1 / (4 : ℂ) ^ μ) * ∑ a ∈ range (2 ^ μ), ∑ b ∈ range (2 ^ μ),
      (((M k γ) ^ (lam - μ)) *ᵥ (fun _ => (1 : ℂ))) (cvec k μ a b) := by
  rw [E, Ssum_eq_transfer k μ lam hμ, ← mul_assoc]
  congr 1
  have h4 : (2 : ℂ) ^ lam * 2 ^ lam = 4 ^ μ * 4 ^ (lam - μ) := by
    rw [← mul_pow, ← pow_add]; norm_num; congr 1; omega
  rw [h4]
  field_simp

/-! ## §D. Conjugation, contraction, and the evenness of `λ₁` -/

theorem wt_neg {k : ℕ} (γ : Fin k → ℝ) (a b : Fin 2) (c : St k) :
    wt (-γ) a b c = (starRingEnd ℂ) (wt γ a b c) := by
  rw [wt, wt, conj_eC]
  congr 1
  rw [← sum_neg_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  simp only [Pi.neg_apply]; ring

/-- Paper: D6, Lemma `pvus-lem:kAPmarkov`, proof of (2) (and D9, proof of
Prop. `pvr6-prop:markov4ap`): `M(-γ) = conj M(γ)` entrywise. -/
theorem M_neg (k : ℕ) (γ : Fin k → ℝ) (c c' : St k) :
    M k (-γ) c c' = (starRingEnd ℂ) (M k γ c c') := by
  simp only [M, map_mul, map_sum, wt_neg]
  congr 1
  · simp only [one_div, map_inv₀, map_ofNat]
  · refine sum_congr rfl (fun ab _ => ?_)
    split_ifs <;> simp

/-- Hence every eigenvalue `λ` of `M(γ)` gives the eigenvalue `conj λ` of `M(-γ)`
(eigenvector: the conjugate vector). -/
theorem M_neg_eigen (k : ℕ) (γ : Fin k → ℝ) (v : St k → ℂ) (l : ℂ)
    (hv : M k γ *ᵥ v = l • v) :
    M k (-γ) *ᵥ (fun c => (starRingEnd ℂ) (v c)) = (starRingEnd ℂ) l • (fun c => (starRingEnd ℂ) (v c)) := by
  funext c
  have h := congrFun hv c
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h ⊢
  simp only [M_neg, ← map_mul, ← map_sum, h]

/-- The entries of `M(γ)` are bounded in modulus by those of `M(0)`, so `M(γ)` contracts the
sup norm: `|(M(γ) v)(c)| ≤ max |v|`. -/
theorem M_mulVec_norm_le (k : ℕ) (γ : Fin k → ℝ) (v : St k → ℂ) (B : ℝ)
    (hB : ∀ c, ‖v c‖ ≤ B) (c : St k) : ‖(M k γ *ᵥ v) c‖ ≤ B := by
  rw [M_mulVec, norm_mul]
  have h1 : ‖∑ ab : Fin 2 × Fin 2, wt γ ab.1 ab.2 c * v (step k ab.1 ab.2 c)‖ ≤ 4 * B := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ ab : Fin 2 × Fin 2, ‖wt γ ab.1 ab.2 c * v (step k ab.1 ab.2 c)‖ ≤ B := by
      intro ab; rw [norm_mul, wt, norm_eC, one_mul]; exact hB _
    refine (sum_le_sum (fun ab _ => this ab)).trans ?_
    simp
  have h2 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  rw [h2]; linarith

theorem M_pow_norm_le (k : ℕ) (γ : Fin k → ℝ) (n : ℕ) (c : St k) :
    ‖(((M k γ) ^ n) *ᵥ (fun _ => (1 : ℂ))) c‖ ≤ 1 := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact M_mulVec_norm_le k γ _ 1 ih c

/-- Changing the initial distribution: `|p'^T w - p^T w| ≤ ‖p' - p‖_1` when `|w| ≤ 1` entrywise
(used for the fixed-bottom-bits variant in (3), with `w = M(γ)^ℓ 1`). -/
theorem change_initial {V : Type*} [Fintype V] (p p' : V → ℝ) (w : V → ℂ) (hw : ∀ c, ‖w c‖ ≤ 1) :
    ‖∑ c, (p' c : ℂ) * w c - ∑ c, (p c : ℂ) * w c‖ ≤ ∑ c, |p' c - p c| := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun c _ => ?_))
  rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hw c)

theorem le_zero_of_le_geom {x K q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (h : ∀ ℓ : ℕ, x ≤ K * q ^ ℓ) :
    x ≤ 0 := by
  have ht : Filter.Tendsto (fun ℓ : ℕ => K * q ^ ℓ) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul K
  exact ge_of_tendsto' ht h

/-- Paper: D6, Lemma `pvus-lem:kAPmarkov`(2) (proof), and D9, proof of
Prop. `pvr6-prop:markov4ap` ("comparing `ℓ` with `ℓ + 1`"). The abstract deduction: suppose
`e_ℓ = a λ^ℓ + O(ρ^ℓ)` and `e'_ℓ = a' λ'^ℓ + O(ρ^ℓ)` for every `ℓ`, with `ρ < |λ|`,
`λ' = conj λ`, `a' ≠ 0`, and `e'_ℓ = e_ℓ` for every `ℓ`. Then `λ' = λ` and `a' = a`; in
particular `λ` is real. (Applied with `e_ℓ = E(γ)`, `e'_ℓ = E(-γ)`, `λ = λ₁(γ)`,
`λ' = λ₁(-γ)`, using `E_neg` and `M_neg`; the expansions `E = a λ₁^ℓ + O(ρ^ℓ)` come from
analytic perturbation of the simple eigenvalue `1` of `M(0)`, which is not formalized here.) -/
theorem eigen_even (e e' : ℕ → ℂ) (l l' a a' : ℂ) (ρ C : ℝ) (hρ : 0 ≤ ρ) (hρl : ρ < ‖l‖)
    (hconj : l' = (starRingEnd ℂ) l) (ha' : a' ≠ 0)
    (h : ∀ ℓ, ‖e ℓ - a * l ^ ℓ‖ ≤ C * ρ ^ ℓ) (h' : ∀ ℓ, ‖e' ℓ - a' * l' ^ ℓ‖ ≤ C * ρ ^ ℓ)
    (heq : ∀ ℓ, e' ℓ = e ℓ) : l' = l ∧ a' = a ∧ l.im = 0 := by
  have hl0 : l ≠ 0 := by intro h0; rw [h0, norm_zero] at hρl; linarith
  have hnl : 0 < ‖l‖ := norm_pos_iff.2 hl0
  set ω := l' / l with hω
  have hωn : ‖ω‖ = 1 := by
    rw [hω, norm_div, hconj, Complex.norm_conj, div_self (ne_of_gt hnl)]
  set q := ρ / ‖l‖ with hq
  have hq0 : 0 ≤ q := div_nonneg hρ hnl.le
  have hq1 : q < 1 := (div_lt_one hnl).2 hρl
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (h 0); simpa using this
  -- ‖a' ω^ℓ - a‖ ≤ 2 C q^ℓ
  have key : ∀ ℓ : ℕ, ‖a' * ω ^ ℓ - a‖ ≤ 2 * C * q ^ ℓ := by
    intro ℓ
    have hpow : 0 < ‖l‖ ^ ℓ := pow_pos hnl ℓ
    have e1 : a' * ω ^ ℓ - a = (a' * l' ^ ℓ - a * l ^ ℓ) / l ^ ℓ := by
      rw [hω, div_pow]; field_simp
    have e2 : ‖a' * l' ^ ℓ - a * l ^ ℓ‖ ≤ 2 * C * ρ ^ ℓ := by
      have : a' * l' ^ ℓ - a * l ^ ℓ = (e ℓ - a * l ^ ℓ) - (e' ℓ - a' * l' ^ ℓ) := by
        rw [heq]; ring
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      linarith [h ℓ, h' ℓ]
    rw [e1, norm_div, norm_pow, div_le_iff₀ hpow, hq, div_pow, mul_assoc, div_mul_cancel₀ _
      (ne_of_gt hpow)]
    exact e2
  have hω1 : ω = 1 := by
    have hx : ‖a'‖ * ‖ω - 1‖ ≤ 0 := by
      refine le_zero_of_le_geom (K := 4 * C) hq0 hq1 (fun ℓ => ?_)
      have : a' * (ω - 1) * ω ^ ℓ = (a' * ω ^ (ℓ + 1) - a) - (a' * ω ^ ℓ - a) := by ring
      have hn : ‖a' * (ω - 1) * ω ^ ℓ‖ = ‖a'‖ * ‖ω - 1‖ := by
        rw [norm_mul, norm_mul, norm_pow, hωn, one_pow, mul_one]
      rw [← hn, this]
      refine (norm_sub_le _ _).trans ?_
      have h1 := key (ℓ + 1)
      have h2 := key ℓ
      have hq' : q ^ (ℓ + 1) ≤ q ^ ℓ := pow_le_pow_of_le_one hq0 hq1.le (Nat.le_succ ℓ)
      nlinarith
    have hpos : 0 < ‖a'‖ := norm_pos_iff.2 ha'
    have : ‖ω - 1‖ ≤ 0 := by
      by_contra hc; push Not at hc; nlinarith
    have := norm_le_zero_iff.1 this
    exact sub_eq_zero.1 this
  have hll : l' = l := by
    have : l' = ω * l := by rw [hω, div_mul_cancel₀ _ hl0]
    rw [this, hω1, one_mul]
  have haa : a' = a := by
    have hx : ‖a' - a‖ ≤ 0 := by
      refine le_zero_of_le_geom (K := 2 * C) hq0 hq1 (fun ℓ => ?_)
      have := key ℓ
      rwa [hω1, one_pow, mul_one] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hx)
  refine ⟨hll, haa, ?_⟩
  have : (starRingEnd ℂ) l = l := by rw [← hconj, hll]
  exact Complex.conj_eq_iff_im.1 this

/-- Every eigenvalue of `M(γ)` has modulus `≤ 1` (the paper's `|λ₁| ≤ 1`). -/
theorem eigen_norm_le_one (k : ℕ) (γ : Fin k → ℝ) (v : St k → ℂ) (l : ℂ) (hv0 : v ≠ 0)
    (hv : M k γ *ᵥ v = l • v) : ‖l‖ ≤ 1 := by
  obtain ⟨c₀, -, hc₀⟩ := Finset.exists_max_image Finset.univ (fun c => ‖v c‖) Finset.univ_nonempty
  have hpos : 0 < ‖v c₀‖ := by
    by_contra h; push Not at h
    apply hv0; funext c
    have := (hc₀ c (mem_univ _)).trans h
    exact norm_le_zero_iff.1 this
  have h := M_mulVec_norm_le k γ v ‖v c₀‖ (fun c => hc₀ c (mem_univ _)) c₀
  rw [hv, Pi.smul_apply, smul_eq_mul, norm_mul] at h
  by_contra hl; push Not at hl
  nlinarith

theorem pow_sub_pow_norm_le (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ n * ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖x‖ * ‖x ^ n - y ^ n‖ ≤ ‖x ^ n - y ^ n‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hx
    have h2 : ‖x - y‖ * ‖y‖ ^ n ≤ ‖x - y‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy)
    push_cast
    linarith

/-- The final step of (3): from `E = a λ₁^ℓ + O(ρ^ℓ)`, `a = 1 + O(|γ|²)`,
`λ₁ = ∏ cos(πγ_j) + O(|γ|⁴)` and `|λ₁|, |∏ cos| ≤ 1` one gets
`E = ∏ cos^ℓ + O(|γ|² + ℓ|γ|⁴ + ρ^ℓ)`. -/
theorem assembly (Ev a l P : ℂ) (ℓ : ℕ) (A B C ρ g2 g4 : ℝ) (hl : ‖l‖ ≤ 1) (hP : ‖P‖ ≤ 1)
    (hE : ‖Ev - a * l ^ ℓ‖ ≤ C * ρ ^ ℓ) (ha : ‖a - 1‖ ≤ A * g2) (hlP : ‖l - P‖ ≤ B * g4) :
    ‖Ev - P ^ ℓ‖ ≤ A * g2 + ℓ * (B * g4) + C * ρ ^ ℓ := by
  have e : Ev - P ^ ℓ = (Ev - a * l ^ ℓ) + (a - 1) * l ^ ℓ + (l ^ ℓ - P ^ ℓ) := by ring
  rw [e]
  have h1 : ‖(a - 1) * l ^ ℓ‖ ≤ A * g2 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hl)).trans ha
  have h2 : ‖l ^ ℓ - P ^ ℓ‖ ≤ ℓ * (B * g4) :=
    (pow_sub_pow_norm_le l P hl hP ℓ).trans (mul_le_mul_of_nonneg_left hlP (Nat.cast_nonneg _))
  have h3 := norm_add₃_le (a := Ev - a * l ^ ℓ) (b := (a - 1) * l ^ ℓ) (c := l ^ ℓ - P ^ ℓ)
  linarith

theorem norm_prod_cos_le {k : ℕ} (γ : Fin k → ℝ) :
    ‖∏ j, ((Real.cos (Real.pi * γ j) : ℝ) : ℂ)‖ ≤ 1 := by
  rw [norm_prod]
  refine prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _

/-- Paper: D6, Lemma `pvus-lem:kAPmarkov`(3) (unconditioned case), and D9,
Prop. `pvr6-prop:markov4ap` (`k = 4`, error `O(η² + ℓη⁴ + e^{-cℓ})`): the DEDUCTION of the
error bound. Hypotheses (the analytic inputs of the paper's proof, NOT formalized here):
`l` is an eigenvalue of `M(γ)` (eigenvector `v ≠ 0`) with
`‖E(γ) - a l^ℓ‖ ≤ C ρ^ℓ` (analytic perturbation of the simple eigenvalue `1` of `M(0)`),
`‖a - 1‖ ≤ A |γ|²` and `‖l - ∏_j cos(π γ_j)‖ ≤ B |γ|⁴` (the Taylor statements obtained from
evenness, `eigen_even`, and pairwise independence). Conclusion:
`|E(γ) - ∏_j cos^ℓ(π γ_j)| ≤ A|γ|² + ℓ B|γ|⁴ + C ρ^ℓ`. The bound `|l| ≤ 1` is proved
(`eigen_norm_le_one`). -/
theorem E_error (k μ lam : ℕ) (γ : Fin k → ℝ) (v : St k → ℂ) (l a : ℂ) (A B C ρ : ℝ)
    (hv0 : v ≠ 0) (hv : M k γ *ᵥ v = l • v)
    (hE : ‖E k μ lam γ - a * l ^ (lam - μ)‖ ≤ C * ρ ^ (lam - μ))
    (ha : ‖a - 1‖ ≤ A * ∑ j, γ j ^ 2)
    (hl : ‖l - ∏ j, ((Real.cos (Real.pi * γ j) : ℝ) : ℂ)‖ ≤ B * (∑ j, γ j ^ 2) ^ 2) :
    ‖E k μ lam γ - ∏ j, ((Real.cos (Real.pi * γ j) ^ (lam - μ) : ℝ) : ℂ)‖
      ≤ A * ∑ j, γ j ^ 2 + (lam - μ : ℕ) * (B * (∑ j, γ j ^ 2) ^ 2) + C * ρ ^ (lam - μ) := by
  have hP : ∏ j, ((Real.cos (Real.pi * γ j) ^ (lam - μ) : ℝ) : ℂ)
      = (∏ j, ((Real.cos (Real.pi * γ j) : ℝ) : ℂ)) ^ (lam - μ) := by
    rw [← prod_pow]; push_cast; rfl
  rw [hP]
  exact assembly _ a l _ _ A B C ρ _ _ (eigen_norm_le_one k γ v l hv0 hv) (norm_prod_cos_le γ) hE ha hl

/-! ## §E. Pairwise independence: `E[Y_I(x + j₁d) Y_I(x + j₂d)] = 0` -/

theorem isUnit_odd (lam m : ℕ) (hm : Odd m) : IsUnit (m : ZMod (2 ^ lam)) := by
  have h : Nat.Coprime m (2 ^ lam) := Nat.Coprime.pow_right _ hm.coprime_two_right
  rw [← ZMod.coe_unitOfCoprime m h]; exact Units.isUnit _

/-- The change of variables `(x, d) ↦ (x + j₁ d, m d)` (`m` a unit) of `(ℤ/n)^2`. -/
theorem sum_reindex (n : ℕ) [NeZero n] (j1 : ZMod n) (m : ZMod n) (hm : IsUnit m)
    (F : ZMod n → ZMod n → ℂ) :
    ∑ x : ZMod n, ∑ d : ZMod n, F (x + j1 * d) (m * d) = ∑ u : ZMod n, ∑ s : ZMod n, F u s := by
  obtain ⟨w, rfl⟩ := hm
  let e : ZMod n × ZMod n ≃ ZMod n × ZMod n :=
    { toFun := fun p => (p.1 + j1 * p.2, (w : ZMod n) * p.2)
      invFun := fun q => (q.1 - j1 * ((w⁻¹ : (ZMod n)ˣ) * q.2), (w⁻¹ : (ZMod n)ˣ) * q.2)
      left_inv := fun p => by
        ext
        · simp only
          rw [← mul_assoc ((w⁻¹ : (ZMod n)ˣ) : ZMod n), Units.inv_mul, one_mul]; ring
        · simp only; rw [← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun q => by
        ext
        · simp only; ring
        · simp only; rw [← mul_assoc, Units.mul_inv, one_mul] }
  rw [← Fintype.sum_prod_type' (fun x d => F (x + j1 * d) ((w : ZMod n) * d)),
    ← Fintype.sum_prod_type' F]
  exact Fintype.sum_equiv e _ _ (fun p => rfl)

theorem sum_range_shift_mod (N c : ℕ) [NeZero N] (G : ℕ → ℂ) :
    ∑ q ∈ range N, G ((c + q) % N) = ∑ t ∈ range N, G t := by
  rw [← sum_zmod_eq_sum_range N (fun q => G ((c + q) % N)), ← sum_zmod_eq_sum_range N G]
  have h : ∀ q : ZMod N, (c + q.val) % N = ((c : ZMod N) + q).val := by
    intro q; rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_add_mod]
  simp only [h]
  exact Fintype.sum_equiv (Equiv.addLeft (c : ZMod N)) _ _ (fun q => rfl)

/-- For fixed `u`, the digits of `u + 2^v s` in the positions `≥ v` are uniform as `s` runs
over `ℤ/2^λ`: `∑_s G(⌊(u + 2^v s)/2^v⌋) = 2^v ∑_{t < 2^{λ-v}} G(t)`. -/
theorem sum_shift_digits (lam v : ℕ) (hv : v ≤ lam) (u : ZMod (2 ^ lam)) (G : ℕ → ℂ) :
    ∑ s : ZMod (2 ^ lam), G ((u + ((2 ^ v : ℕ) : ZMod (2 ^ lam)) * s).val / 2 ^ v)
      = 2 ^ v * ∑ t ∈ range (2 ^ (lam - v)), G t := by
  simp only [val_add_mul]
  rw [sum_zmod_eq_sum_range (2 ^ lam) (fun i => G ((u.val + 2 ^ v * i) % 2 ^ lam / 2 ^ v))]
  generalize u.val = U
  have hsplit : 2 ^ lam = 2 ^ v * 2 ^ (lam - v) := by rw [← pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ v := by positivity
  have h1 : ∀ i, (U + 2 ^ v * i) % 2 ^ lam / 2 ^ v = (U / 2 ^ v + i) % 2 ^ (lam - v) := by
    intro i
    rw [hsplit, Nat.mod_mul_right_div_self, Nat.add_mul_div_left _ _ hpos]
  simp only [h1]
  rw [show 2 ^ lam = 2 ^ (lam - v) * 2 ^ v by rw [hsplit, mul_comm], sum_range_mul_split]
  have h2 : ∀ q r, (U / 2 ^ v + (q + 2 ^ (lam - v) * r)) % 2 ^ (lam - v)
      = (U / 2 ^ v + q) % 2 ^ (lam - v) := by
    intro q r; rw [← add_assoc, Nat.add_mul_mod_self_left]
  simp only [h2, sum_const, card_range, nsmul_eq_mul]
  rw [← mul_sum, sum_range_shift_mod]
  push_cast; ring

/-- Paper: D6, Lemma `pvus-lem:kAPmarkov`, proof of (3) (unconditioned case, i.e. `v₁ = 0`),
and D9, proof of Prop. `pvr6-prop:markov4ap`: if `j₂ - j₁ = 2^v m` with `m` odd, then the
digits of `x + j₂ d` in positions `≥ v` are uniform and independent of `x + j₁ d`:
`∑_{x,d} f(x + j₁d) G(⌊(x + j₂ d)/2^v⌋) = 2^v (∑_u f(u)) (∑_{t<2^{λ-v}} G(t))`. -/
theorem sum_indep (lam v m j1 : ℕ) (hv : v ≤ lam) (hm : Odd m) (f : ZMod (2 ^ lam) → ℂ)
    (G : ℕ → ℂ) :
    ∑ x : ZMod (2 ^ lam), ∑ d : ZMod (2 ^ lam),
      f (x + (j1 : ZMod (2 ^ lam)) * d) *
        G ((x + ((j1 + 2 ^ v * m : ℕ) : ZMod (2 ^ lam)) * d).val / 2 ^ v)
      = 2 ^ v * (∑ u, f u) * ∑ t ∈ range (2 ^ (lam - v)), G t := by
  have e : ∀ x d : ZMod (2 ^ lam), x + ((j1 + 2 ^ v * m : ℕ) : ZMod (2 ^ lam)) * d
      = (x + (j1 : ZMod (2 ^ lam)) * d) + ((2 ^ v : ℕ) : ZMod (2 ^ lam)) * ((m : ZMod (2 ^ lam)) * d) := by
    intro x d; push_cast; ring
  simp only [e]
  rw [sum_reindex (2 ^ lam) (j1 : ZMod (2 ^ lam)) (m : ZMod (2 ^ lam)) (isUnit_odd lam m hm)
    (fun u s => f u * G ((u + ((2 ^ v : ℕ) : ZMod (2 ^ lam)) * s).val / 2 ^ v))]
  simp only [← mul_sum, sum_shift_digits lam v hv]
  rw [mul_assoc, ← sum_mul, mul_comm]
  ring

theorem bit_div_two_pow (w v i : ℕ) : bit (w / 2 ^ v) i = bit w (v + i) := by
  unfold bit; rw [Nat.div_div_eq_div_mul, ← pow_add]

/-- Digits in positions `≥ v` only: `Y_{[μ,λ)}(w) = Y_{[μ-v, λ-v)}(⌊w/2^v⌋)` for `v ≤ μ ≤ λ`. -/
theorem YI_div (μ lam v w : ℕ) (hvμ : v ≤ μ) (hμ : μ ≤ lam) :
    YI μ lam w = YI (μ - v) (lam - v) (w / 2 ^ v) := by
  unfold YI
  rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, show lam - v - (μ - v) = lam - μ by omega]
  refine sum_congr rfl (fun t _ => ?_)
  rw [bit_div_two_pow, show v + (μ - v + t) = μ + t by omega]

/-- `∑_{t < 2^L} Y_{[a,b)}(t) = 0` for `b ≤ L` (complement symmetry). -/
theorem sum_YI_eq_zero (a b L : ℕ) (hb : b ≤ L) : ∑ t ∈ range (2 ^ L), YI a b t = 0 := by
  have hrefl := sum_range_reflect (fun t => YI a b t) (2 ^ L)
  have hneg : ∀ t ∈ range (2 ^ L), YI a b (2 ^ L - 1 - t) = - YI a b t := by
    intro t ht
    unfold YI
    rw [← sum_neg_distrib]
    refine sum_congr rfl (fun i hi => ?_)
    have hi' : i < L := lt_of_lt_of_le (mem_Ico.1 hi).2 hb
    rw [bit_compl (mem_range.1 ht) hi']
    have := bit_lt t i
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [sum_congr rfl hneg, sum_neg_distrib] at hrefl
  linarith

/-- Paper: D6, Lemma `pvus-lem:kAPmarkov`, proof of (3) ("`Y_I(x + j₁d)` and `Y_I(x + j₂d)` are
independent", unconditioned case) and D9, proof of Prop. `pvr6-prop:markov4ap` (pairwise
independence, `k = 4`, all `μ ≥ 1`): for `j₂ - j₁ = 2^v m`, `m` odd, `v ≤ μ ≤ λ`,
`∑_{x,d} Y_I(x + j₁d) Y_I(x + j₂d) = 0`, i.e. the covariance vanishes (both means are `0`,
`sum_YI_eq_zero`). This is exact for every `ℓ`, the input for `Σ = π² I_k`. -/
theorem cov_zero (lam μ v m j1 : ℕ) (hvμ : v ≤ μ) (hμ : μ ≤ lam) (hm : Odd m) :
    ∑ x : ZMod (2 ^ lam), ∑ d : ZMod (2 ^ lam),
      (YI μ lam (x + (j1 : ZMod (2 ^ lam)) * d).val : ℂ) *
        (YI μ lam (x + ((j1 + 2 ^ v * m : ℕ) : ZMod (2 ^ lam)) * d).val : ℂ) = 0 := by
  have h : ∀ w : ℕ, (YI μ lam w : ℂ) = (YI (μ - v) (lam - v) (w / 2 ^ v) : ℂ) := by
    intro w; rw [YI_div μ lam v w hvμ hμ]
  simp only [h (ZMod.val (_ + ((j1 + 2 ^ v * m : ℕ) : ZMod (2 ^ lam)) * _))]
  rw [sum_indep lam v m j1 (hvμ.trans hμ) hm (fun u => (YI μ lam u.val : ℂ))
    (fun t => (YI (μ - v) (lam - v) t : ℂ))]
  have h0 : ∑ t ∈ range (2 ^ (lam - v)), (YI (μ - v) (lam - v) t : ℂ) = 0 := by
    rw [← Complex.ofReal_sum, sum_YI_eq_zero _ _ _ le_rfl, Complex.ofReal_zero]
  rw [h0, mul_zero]

/-- Paper: D6, Lemma `pvus-lem:kAPmarkov`, proof of (3), unconditioned case: for any
`j₁ < j₂` with `j₂ - j₁ ≤ 2^μ` (implied by the lemma's hypothesis `μ > log₂ k + 2`, as
`j₂ - j₁ < k < 2^μ`) and `μ ≤ λ`, `∑_{x,d} Y_I(x + j₁d) Y_I(x + j₂d) = 0`. -/
theorem cov_zero_of_lt (lam μ j1 j2 : ℕ) (hj : j1 < j2) (hD : j2 - j1 ≤ 2 ^ μ) (hμ : μ ≤ lam) :
    ∑ x : ZMod (2 ^ lam), ∑ d : ZMod (2 ^ lam),
      (YI μ lam (x + (j1 : ZMod (2 ^ lam)) * d).val : ℂ) *
        (YI μ lam (x + (j2 : ZMod (2 ^ lam)) * d).val : ℂ) = 0 := by
  obtain ⟨v, m, hm, hvm⟩ := Nat.exists_eq_two_pow_mul_odd (n := j2 - j1) (by omega)
  have hvμ : v ≤ μ := by
    have h1 : 2 ^ v ≤ 2 ^ μ := by
      have : 1 ≤ m := hm.pos
      calc 2 ^ v ≤ 2 ^ v * m := Nat.le_mul_of_pos_right _ this
        _ = j2 - j1 := hvm.symm
        _ ≤ 2 ^ μ := hD
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  have hj2 : j2 = j1 + 2 ^ v * m := by omega
  subst hj2
  exact cov_zero lam μ v m j1 hvμ hμ hm

theorem cov_zero' (lam μ v m j1 j2 : ℕ) (hvμ : v ≤ μ) (hμ : μ ≤ lam) (hm : Odd m)
    (h : j2 = j1 + 2 ^ v * m) :
    ∑ x : ZMod (2 ^ lam), ∑ d : ZMod (2 ^ lam),
      (YI μ lam (x + (j1 : ZMod (2 ^ lam)) * d).val : ℂ) *
        (YI μ lam (x + (j2 : ZMod (2 ^ lam)) * d).val : ℂ) = 0 := by
  subst h; exact cov_zero lam μ v m j1 hvμ hμ hm

/-- Paper: D9, Prop. `pvr6-prop:markov4ap`, proof ("pairwise independent", `k = 4`): for all
`0 ≤ j₁ < j₂ ≤ 3` and `1 ≤ μ ≤ λ`, `∑_{x,d} Y(x + j₁d) Y(x + j₂d) = 0`. (For `j₂ - j₁ = 2`
this uses `μ ≥ 1`: the paper's "they share only bit 0 ∉ I".) -/
theorem markov4ap_cov (lam μ : ℕ) (hμ1 : 1 ≤ μ) (hμ : μ ≤ lam) (j1 j2 : ℕ) (hj : j1 < j2)
    (h3 : j2 ≤ 3) :
    ∑ x : ZMod (2 ^ lam), ∑ d : ZMod (2 ^ lam),
      (YI μ lam (x + (j1 : ZMod (2 ^ lam)) * d).val : ℂ) *
        (YI μ lam (x + (j2 : ZMod (2 ^ lam)) * d).val : ℂ) = 0 := by
  have o1 : Odd 1 := odd_one
  have o3 : Odd 3 := by decide
  interval_cases j2 <;> interval_cases j1 <;>
    first
    | exact cov_zero' lam μ 0 1 _ _ (Nat.zero_le _) hμ o1 rfl
    | exact cov_zero' lam μ 1 1 _ _ hμ1 hμ o1 rfl
    | exact cov_zero' lam μ 0 3 _ _ (Nat.zero_le _) hμ o3 rfl

#print axioms cvec_succ
#print axioms bit_add_eq_dig
#print axioms carry_le
#print axioms iterate_step_zero_eq_zero
#print axioms reach_irreducible
#print axioms loop_at_zero
#print axioms states_count
#print axioms E_neg
#print axioms conj_E
#print axioms E_real
#print axioms Ssum_eq_transfer
#print axioms E_eq_transfer
#print axioms M_neg
#print axioms M_neg_eigen
#print axioms M_pow_norm_le
#print axioms eigen_norm_le_one
#print axioms change_initial
#print axioms eigen_even
#print axioms E_error
#print axioms sum_indep
#print axioms cov_zero
#print axioms cov_zero_of_lt
#print axioms markov4ap_cov

end KAPMarkov
end DigitSums
