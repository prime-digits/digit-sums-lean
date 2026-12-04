import Mathlib
import DigitSums.D8RowMidband5
import DigitSums.D8Windows3

/-!
# D8 Row 4, continuation (work package D8-MB5): the bound `(1 - 2^{-11})^K` of Lemma `pvmb-lem:parity_cancel`

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`
(md5 `9f926721…`), Lemma `pvmb-lem:parity_cancel` (Lemma 6.21), the "Consequently" bound and the
last paragraph of its proof ("Read the digits of `Y` from the bottom … Submultiplicativity of the
maximal row sum gives the bound").

Route: the transducer identity is `D8Windows3.avg_eq_chain`, used as is (not generalized). Each of
the `2^k` points is the single shift `x_ε = Σ_i ε_i h_i + ε₁ε₂e₁` (so carries and borrows of the
chain are in `{0,1}`). On a block `I_ℓ` the digit of `x_ε` is `16|ε| + c'_ε` with `c'_ε ≤ 2`
(the carry of the lower parts of the at most three summands, `blockDigit_xe`), so the block is the
lemma's `Ψ`-block with incoming carry `c_ε = c'_ε + κ_ε ∈ {0..3}` and borrow
`d_ε = c_ε + β_ε ∈ {0..4}`; the pair of `D8RowMidband5.parity_pair` then gives the column bound
`1 - 2^{-11}` (`colNorm_mk`). The chain bound `D8Analytic.chain_bound` with
`β b = 1 - 2^{-11}` on the blocks with that column bound and `1` elsewhere finishes.
-/

set_option autoImplicit false

namespace DigitSums.D8RowMidband6

open Finset DigitSums.D8RowMidband DigitSums.D8RowMidband5 DigitSums.ClassicalIneq

/-! ## Part 1: the block phase in terms of `s₁₂` -/

theorem two12 : (2 : ℕ) ^ 12 = 4096 := by norm_num

theorem bPh_eq {n0 c0 κ β y : ℕ} (hn0 : n0 < 4096) (hβ : β ≤ 1) :
    D8Windows3.bPh 12 n0 c0 κ β y =
      (s12 ((y : ℤ) + c0 + κ) : ℤ) - s12 ((n0 : ℤ) - y - c0 - κ - β) := by
  have hn0' : n0 < 2 ^ 12 := by rw [two12]; exact hn0
  obtain ⟨hR, hRlt⟩ := D8Windows3.bR_spec (c0 := c0) (κ := κ) (x := y) hn0' hβ
  have hBle := D8Windows3.bB_le 12 n0 c0 κ β y
  unfold D8Windows3.bPh s12
  set P := D8Windows3.bP 12 c0 κ y with hP
  set R := D8Windows3.bR 12 n0 c0 κ β y
  set Bo := D8Windows3.bB 12 n0 c0 κ β y
  have hPdef : P = (y + c0 + κ) % 4096 := by rw [hP]; unfold D8Windows3.bP; rw [two12]
  rw [two12] at hR hRlt
  have e1 : (((y : ℤ) + c0 + κ) % 4096).toNat = P := by
    rw [hPdef]; norm_cast
  have e2 : (((n0 : ℤ) - y - c0 - κ - β) % 4096).toNat = R := by
    have hq : (n0 : ℤ) - y - c0 - κ - β =
        (R : ℤ) + 4096 * (-((Bo : ℤ) + ((y + c0 + κ) / 4096 : ℕ))) := by
      have h1 : ((R + P + β : ℕ) : ℤ) = ((n0 + 4096 * Bo : ℕ) : ℤ) := by rw [hR]
      have h2 : ((P + 4096 * ((y + c0 + κ) / 4096) : ℕ) : ℤ) = ((y + c0 + κ : ℕ) : ℤ) := by
        rw [hPdef, Nat.mod_add_div]
      push_cast at h1 h2 ⊢
      linarith
    rw [hq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hRlt)]
    simp
  rw [e1, e2]

theorem bK_eq' (c0 κ y : ℕ) : D8Windows3.bK 12 c0 κ y = (y + c0 + κ) / 4096 := by
  unfold D8Windows3.bK; rw [two12]

theorem bB_eq' (n0 c0 κ β y : ℕ) :
    D8Windows3.bB 12 n0 c0 κ β y = if n0 < (y + c0 + κ) % 4096 + β then 1 else 0 := by
  unfold D8Windows3.bB D8Windows3.bP; rw [two12]

/-! ## Part 2: the transition block of `D8Windows3.blocks` -/

/-- **Column bound of a transition block** in the chain of `D8Windows3.avg_eq_chain`
(frequency `1/2`, all signs `1`, carry caps `1`), the points indexed by `Fin m ≃ {0,1}^k`:
if the block digit of point `ω` is `16|ε| + c'_ω` with `c'_ω ≤ 2` and `N_I = n₀` has the
transition at bits `(7,8)`, every column has `ℓ¹`-norm `≤ 1 - 2^{-11}`. -/
theorem colNorm_mk {k m : ℕ} (hk : k = 1 ∨ k = 2) (e : Fin m ≃ (Fin k → Bool)) (n0 : ℕ)
    (hn0 : n0 < 4096) (htr : n0 / 64 % 8 ∈ ({2, 3, 4, 5} : Finset ℕ)) (c0 cp : Fin m → ℕ)
    (hcp : ∀ ω, cp ω ≤ 2) (hc0 : ∀ ω, c0 ω = 16 * wt (e ω) + cp ω) (st : D8Windows3.St m) :
    D8Analytic.colNorm (D8Windows3.mkBlk (1 / 2) (fun _ => 1) (fun _ => 1) 12 n0 c0) st ≤
      1 - 2 ^ (-11 : ℤ) := by
  set κ : Fin m → ℕ := fun ω => min (st ω).1 1 with hκ
  set β : Fin m → ℕ := fun ω => min (st ω).2 1 with hβ
  have hκ1 : ∀ ω, κ ω ≤ 1 := fun ω => min_le_right _ _
  have hβ1 : ∀ ω, β ω ≤ 1 := fun ω => min_le_right _ _
  set cc : (Fin k → Bool) → ℤ := fun ε => ((cp (e.symm ε) + κ (e.symm ε) : ℕ) : ℤ) with hcc
  set dd : (Fin k → Bool) → ℤ := fun ε => cc ε + (β (e.symm ε) : ℤ) with hdd
  obtain ⟨Y₁, Y₂, h10, h11, h20, h21, hne, hcb, hodd⟩ := parity_pair k hk n0 hn0 htr cc dd
    (fun ε => by
      have := hcp (e.symm ε); have := hκ1 (e.symm ε)
      simp only [hcc]; constructor <;> omega)
    (fun ε => by
      have := hcp (e.symm ε); have := hκ1 (e.symm ε); have := hβ1 (e.symm ε)
      simp only [hdd, hcc]; constructor <;> omega)
  obtain ⟨y1, rfl⟩ : ∃ y : ℕ, (y : ℤ) = Y₁ := ⟨Y₁.toNat, Int.toNat_of_nonneg h10⟩
  obtain ⟨y2, rfl⟩ : ∃ y : ℕ, (y : ℤ) = Y₂ := ⟨Y₂.toNat, Int.toNat_of_nonneg h20⟩
  have hy1 : y1 < 4096 := by exact_mod_cast h11
  have hy2 : y2 < 4096 := by exact_mod_cast h21
  have hne' : y1 ≠ y2 := fun h => hne (by rw [h])
  have hccω : ∀ ω, cc (e ω) = ((cp ω + κ ω : ℕ) : ℤ) := fun ω => by simp [hcc]
  have hddω : ∀ ω, dd (e ω) = ((cp ω + κ ω : ℕ) : ℤ) + β ω := fun ω => by simp [hdd, hcc]
  -- the outputs agree
  have hout : (D8Windows3.mkBlk (1 / 2) (fun _ => 1) (fun _ => 1) 12 n0 c0).out st y1 =
      (D8Windows3.mkBlk (1 / 2) (fun _ => 1) (fun _ => 1) 12 n0 c0).out st y2 := by
    funext ω
    have h1 := (hcb (e ω)).1
    have h2 := (hcb (e ω)).2
    rw [hccω] at h1
    rw [hddω] at h2
    have hw := hc0 ω
    have hwt : wt (e ω) ≤ 2 := by have := wt_le (e ω); rcases hk with rfl | rfl <;> omega
    have := hcp ω; have := hκ1 ω; have := hβ1 ω
    have hO : ∀ y, (D8Windows3.mkBlk (1 / 2) (fun _ => 1) (fun _ => 1) 12 n0 c0).out st y ω =
        (D8Windows3.bK 12 (c0 ω) (κ ω) y, D8Windows3.bB 12 n0 (c0 ω) (κ ω) (β ω) y) := fun y => rfl
    rw [hO, hO, bK_eq', bK_eq', bB_eq', bB_eq']
    push_cast at h1 h2
    rw [hw]
    refine Prod.ext ?_ ?_
    · simp only; omega
    · simp only
      split_ifs <;> omega
  -- the phases differ by half an odd integer
  set A : ℕ → ℤ := fun y => ∑ ε : Fin k → Bool,
    ((s12 ((y : ℤ) + 16 * wt ε + cc ε) : ℤ) - s12 ((n0 : ℤ) - y - 16 * wt ε - dd ε)) with hA
  have hPsiA : ∀ y : ℕ, Even (Psi k n0 cc dd y - A y) := by
    intro y
    unfold Psi
    rw [hA, ← sum_sub_distrib]
    apply Finset.even_sum
    intro ε _
    rcases neg_one_pow_eq_or ℤ (wt ε + k) with h | h <;> rw [h]
    · exact ⟨0, by ring⟩
    · exact ⟨-((s12 ((y : ℤ) + 16 * wt ε + cc ε) : ℤ) - s12 ((n0 : ℤ) - y - 16 * wt ε - dd ε)),
        by ring⟩
  have hoddA : Odd (A y2 - A y1) := by
    have e1 := hPsiA y1; have e2 := hPsiA y2
    have : A y2 - A y1 = (Psi k n0 cc dd y2 - Psi k n0 cc dd y1) -
        ((Psi k n0 cc dd y2 - A y2) - (Psi k n0 cc dd y1 - A y1)) := by ring
    rw [this]; exact hodd.sub_even (e2.sub e1)
  have hφA : ∀ y : ℕ, (D8Windows3.mkBlk (1 / 2) (fun _ => 1) (fun _ => 1) 12 n0 c0).φ st y =
      (1 / 2 : ℝ) * (A y : ℝ) := by
    intro y
    simp only [D8Windows3.mkBlk]
    congr 1
    rw [hA]; push_cast
    rw [← Equiv.sum_comp e]
    apply sum_congr rfl
    intro ω _
    rw [bPh_eq hn0 (hβ1 ω), hc0 ω, hccω, hddω]
    simp only [hκ, hβ]; push_cast; ring_nf
  obtain ⟨m', hm'⟩ := hoddA
  have hφ : (D8Windows3.mkBlk (1 / 2) (fun _ => 1) (fun _ => 1) 12 n0 c0).φ st y2 -
      (D8Windows3.mkBlk (1 / 2) (fun _ => 1) (fun _ => 1) 12 n0 c0).φ st y1 = (m' : ℝ) + 1 / 2 := by
    rw [hφA, hφA]
    have : ((A y2 - A y1 : ℤ) : ℝ) = 2 * m' + 1 := by rw [hm']; push_cast; ring
    push_cast at this
    linear_combination (1 / 2 : ℝ) * this
  have hB : (D8Windows3.mkBlk (1 / 2) (fun _ => 1) (fun _ => 1) 12 n0 c0).B = 4096 := by
    simp [D8Windows3.mkBlk]
  have hpair := D8Analytic.colNorm_le_pair _ st y1 y2 (by rw [hB]; exact hy1) (by rw [hB]; exact hy2)
    hne' hout _ hφ
  have hzero : ‖1 + eC ((m' : ℝ) + 1 / 2)‖ = 0 := by
    rw [eC_add]
    have h1 : eC (m' : ℝ) = 1 := by have := eC_intCast m'; exact_mod_cast this
    have h2 : eC (1 / 2 : ℝ) = -1 := by
      unfold eC
      rw [show (2 : ℂ) * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I]
    rw [h1, h2]; simp
  rw [hzero, hB] at hpair
  refine hpair.trans (le_of_eq ?_)
  norm_num


/-! ## Part 3: the digit of `x_ε` on a block -/

/-- On a block `[lo, lo+12)` on which every `h_i` has the digit `16` and below which `e₁` lies,
the block digit of `x_ε = Σ ε_i h_i + ε₁ε₂ e₁` is `16|ε| + c'` with `c' ≤ 2` (`k ≤ 2`). -/
theorem blockDigit_xe {k : ℕ} (hk : k = 1 ∨ k = 2) (h : Fin k → ℕ) (e1 lo : ℕ)
    (hh : ∀ i, h i / 2 ^ lo % 4096 = 16) (he : e1 < 2 ^ lo) (ε : Fin k → Bool) :
    ∃ c' : ℕ, c' ≤ 2 ∧ xe h e1 ε / 2 ^ lo % 4096 = 16 * wt ε + c' := by
  set P := 2 ^ lo with hP
  have hP0 : 0 < P := by positivity
  set t : Fin k → ℕ := fun i => if ε i then h i else 0 with ht
  set E := if k = 2 ∧ ε = one k then e1 else 0 with hE
  have hE' : E < P := by rw [hE]; split_ifs <;> omega
  have hsplit : ∑ i, t i = P * ∑ i, t i / P + ∑ i, t i % P := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => (Nat.div_add_mod (t i) P).symm)
  have hr : ∑ i, t i % P ≤ 2 * (P - 1) := by
    calc ∑ i, t i % P ≤ ∑ _i : Fin k, (P - 1) :=
          sum_le_sum (fun i _ => by have := Nat.mod_lt (t i) hP0; omega)
      _ = k * (P - 1) := by simp
      _ ≤ 2 * (P - 1) := Nat.mul_le_mul_right _ (by rcases hk with rfl | rfl <;> omega)
  set R := ∑ i, t i % P + E with hR
  have hRlt : R / P ≤ 2 := by
    rw [Nat.div_le_iff_le_mul_add_pred hP0]; omega
  have hx : xe h e1 ε = R + P * ∑ i, t i / P := by
    unfold xe; rw [← ht, ← hE, hsplit, hR]; ring
  have hq : (∑ i, t i / P) % 4096 = 16 * wt ε := by
    rw [Finset.sum_nat_mod]
    have : ∀ i, t i / P % 4096 = if ε i then 16 else 0 := by
      intro i; rw [ht]; simp only; split_ifs
      · exact hh i
      · simp
    simp only [this]
    rw [← Finset.sum_filter, sum_const, smul_eq_mul]
    have hw := wt_le ε
    have hw2 : wt ε ≤ 2 := by rcases hk with rfl | rfl <;> omega
    unfold wt at hw2 ⊢
    rw [Nat.mod_eq_of_lt (by omega)]; ring
  refine ⟨R / P, hRlt, ?_⟩
  rw [hx, Nat.add_mul_div_left _ _ hP0, Nat.add_mod, hq]
  have hw := wt_le ε
  have hw2 : wt ε ≤ 2 := by rcases hk with rfl | rfl <;> omega
  rw [Nat.mod_eq_of_lt (by omega : R / P < 4096), Nat.mod_eq_of_lt (by omega)]
  ring


/-! ## Part 4: the tiling, the count of transition blocks, and the bound -/

/-- The widths of the tiling of `[prev, λ)` by the gaps and the 12-bit blocks `[lo, lo+12)`. -/
def mkWs (lam : ℕ) : ℕ → List ℕ → List ℕ
  | prev, [] => [lam - prev]
  | prev, lo :: rest => (lo - prev) :: 12 :: mkWs lam (lo + 12) rest

theorem mkWs_sum (lam : ℕ) : ∀ (L : List ℕ) (prev : ℕ), prev ≤ lam →
    (∀ lo ∈ L, prev ≤ lo ∧ lo + 12 ≤ lam) → L.Pairwise (fun a b => a + 12 ≤ b) →
    (mkWs lam prev L).sum = lam - prev
  | [], prev, _, _, _ => by simp [mkWs]
  | lo :: rest, prev, hp, hL, hpw => by
    simp only [mkWs, List.sum_cons]
    have h1 := hL lo List.mem_cons_self
    rw [List.pairwise_cons] at hpw
    rw [mkWs_sum lam rest (lo + 12) h1.2 (fun lo' h' => ⟨hpw.1 lo' h',
      (hL lo' (List.mem_cons_of_mem _ h')).2⟩) hpw.2]
    omega

/-- The column-bound property of a block. -/
def Good {σ : Type} [DecidableEq σ] (b : D8Analytic.Blk σ) : Prop :=
  ∀ st, D8Analytic.colNorm b st ≤ 1 - 2 ^ (-11 : ℤ)

/-- `Good` as a Boolean (classically). -/
noncomputable def goodB {σ : Type} [DecidableEq σ] (b : D8Analytic.Blk σ) : Bool := by
  classical exact decide (Good b)

theorem goodB_iff {σ : Type} [DecidableEq σ] (b : D8Analytic.Blk σ) : goodB b = true ↔ Good b := by
  classical
  unfold goodB
  exact decide_eq_true_iff

theorem prod_map_ite {σ : Type} [DecidableEq σ] (c : ℝ) :
    ∀ bs : List (D8Analytic.Blk σ),
      (bs.map (fun b => if goodB b = true then c else 1)).prod = c ^ bs.countP goodB
  | [] => by simp
  | b :: bs => by
    rw [List.map_cons, List.prod_cons, prod_map_ite c bs, List.countP_cons]
    by_cases h : goodB b = true
    · simp [h, pow_succ, mul_comm]
    · simp at h; simp [h]

/-- The points: `Fin m ≃ {0,1}^k`, `m = 2^k`. -/
noncomputable def eqv (k : ℕ) : Fin (Fintype.card (Fin k → Bool)) ≃ (Fin k → Bool) :=
  (Fintype.equivFin (Fin k → Bool)).symm

theorem good_trans {k : ℕ} (hk : k = 1 ∨ k = 2) (h : Fin k → ℕ) (e1 N lo : ℕ)
    (hh : ∀ i, h i / 2 ^ lo % 4096 = 16) (he : e1 < 2 ^ lo) (htr : bit N (lo + 7) ≠ bit N (lo + 8))
    (n0 : ℕ) (c0 : Fin (Fintype.card (Fin k → Bool)) → ℕ) (hn0 : n0 = N / 2 ^ lo % 2 ^ 12)
    (hc0 : ∀ ω, c0 ω = xe h e1 (eqv k ω) / 2 ^ lo % 2 ^ 12) :
    Good (D8Windows3.mkBlk (1 / 2) (fun _ => 1) (fun _ => 1) 12 n0 c0) := by
  intro st
  have hcp := fun ω => blockDigit_xe hk h e1 lo hh he (eqv k ω)
  choose cp hcp1 hcp2 using hcp
  refine colNorm_mk hk (eqv k) n0 (by rw [hn0, two12]; exact Nat.mod_lt _ (by norm_num)) ?_ c0 cp
    hcp1 (fun ω => by rw [hc0 ω, two12, hcp2 ω]) st
  rw [← transition_iff]
  rw [hn0, two12]
  unfold bit at htr
  have e7 : N / 2 ^ (lo + 7) = N / 2 ^ lo / 128 := by
    rw [pow_add, ← Nat.div_div_eq_div_mul]; norm_num
  have e8 : N / 2 ^ (lo + 8) = N / 2 ^ lo / 256 := by
    rw [pow_add, ← Nat.div_div_eq_div_mul]; norm_num
  rw [e7, e8] at htr
  omega

theorem count_ge {k : ℕ} (hk : k = 1 ∨ k = 2) (h : Fin k → ℕ) (e1 N lam : ℕ) :
    ∀ (L : List ℕ) (prev : ℕ),
      (∀ lo ∈ L, prev ≤ lo ∧ (∀ i, h i / 2 ^ lo % 4096 = 16) ∧ e1 < 2 ^ lo ∧
        bit N (lo + 7) ≠ bit N (lo + 8)) →
      L.Pairwise (fun a b => a + 12 ≤ b) →
      L.length ≤ (D8Windows3.blocks (1 / 2) (fun _ => 1) (fun _ => 1) (mkWs lam prev L)
        (N / 2 ^ prev) (fun ω => xe h e1 (eqv k ω) / 2 ^ prev)).countP goodB
  | [], prev, _, _ => by simp
  | lo :: rest, prev, hL, hpw => by
    obtain ⟨hp, hh, he, htr⟩ := hL lo List.mem_cons_self
    rw [List.pairwise_cons] at hpw
    have ih := count_ge hk h e1 N lam rest (lo + 12)
      (fun lo' h' => by
        obtain ⟨_, a2, a3, a4⟩ := hL lo' (List.mem_cons_of_mem _ h')
        exact ⟨hpw.1 lo' h', a2, a3, a4⟩) hpw.2
    have ediv : ∀ x : ℕ, x / 2 ^ prev / 2 ^ (lo - prev) = x / 2 ^ lo := by
      intro x; rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
    have ediv2 : ∀ x : ℕ, x / 2 ^ lo / 2 ^ 12 = x / 2 ^ (lo + 12) := by
      intro x; rw [Nat.div_div_eq_div_mul, ← pow_add]
    simp only [mkWs, D8Windows3.blocks, List.countP_cons, ediv, ediv2]
    have hg : Good (D8Windows3.mkBlk (1 / 2) (fun _ => 1) (fun _ => 1) 12 (N / 2 ^ lo % 2 ^ 12)
        (fun ω => xe h e1 (eqv k ω) / 2 ^ lo % 2 ^ 12)) :=
      good_trans hk h e1 N lo hh he htr _ _ rfl (fun _ => rfl)
    simp only [List.length_cons]
    have : goodB (D8Windows3.mkBlk (1 / 2) (fun _ => 1) (fun _ => 1) 12 (N / 2 ^ lo % 2 ^ 12)
        (fun ω => xe h e1 (eqv k ω) / 2 ^ lo % 2 ^ 12)) = true := (goodB_iff _).2 hg
    rw [this]
    simp only [ite_true]
    omega

theorem sQ_nat (lam a : ℕ) : D8Interfaces.sQ lam (a : ℤ) = s (a % 2 ^ lam) := by
  unfold D8Interfaces.sQ
  rw [show ((a : ℤ) % (2 ^ lam : ℤ)) = ((a % 2 ^ lam : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]

/-- **Lemma `pvmb-lem:parity_cancel`, the "Consequently" bound**, for `k ∈ {1, 2}`:
`|E_{Y<2^λ} (-1)^{Σ_ε s_λ(Y + x_ε) + s_λ(N - Y - x_ε)}| ≤ (1 - 2^{-11})^K`.
Paper: D8 Subsection 6.3, Lemma `pvmb-lem:parity_cancel` (Lemma 6.21), the displayed bound and the
last paragraph of the proof. Full, from `D8Windows3.avg_eq_chain` (transducer),
`D8Analytic.chain_bound`, `colNorm_mk` (the pair) and `blockDigit_xe`. -/
theorem parityCancelBound {k : ℕ} (hk : k = 1 ∨ k = 2) : ParityCancelBound k := by
  intro lam N e1 h Bs hlam hgap htr hh he
  classical
  set L := Bs.sort with hLdef
  have hLmem : ∀ lo, lo ∈ L ↔ lo ∈ Bs := fun lo => Finset.mem_sort _
  have hLlen : L.length = Bs.card := Finset.length_sort _
  have hpw : L.Pairwise (fun a b => a + 12 ≤ b) := by
    have hs : L.Pairwise (· < ·) := (Finset.sortedLT_sort Bs).pairwise
    exact hs.imp_of_mem (fun {a b} ha hb hab => hgap a ((hLmem a).1 ha) b ((hLmem b).1 hb) hab)
  set c : Fin (Fintype.card (Fin k → Bool)) → ℕ := fun ω => xe h e1 (eqv k ω) with hc
  set ws := mkWs lam 0 L with hws
  have hsum : ws.sum = lam :=
    (mkWs_sum lam L 0 (Nat.zero_le _) (fun lo h' => ⟨Nat.zero_le _, hlam lo ((hLmem lo).1 h')⟩)
      hpw).trans (Nat.sub_zero lam)
  have hchain := D8Windows3.avg_eq_chain (1 / 2) (fun _ => 1) (fun _ => 1) (fun _ => le_rfl) ws N c
    (fun _ => (0, 0)) (fun _ h0 => absurd h0 one_ne_zero) (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
  rw [hsum] at hchain
  -- the bound on the chain
  set cB : ℝ := 1 - 2 ^ (-11 : ℤ) with hcB
  have hcB0 : 0 ≤ cB := by rw [hcB]; norm_num
  have hcB1 : cB ≤ 1 := by rw [hcB]; norm_num
  have hbound := D8Analytic.chain_bound (fun b => if goodB b = true then cB else 1)
    (fun _ => (1 : ℂ))
    (fun _ => by simp) (D8Windows3.blocks (1 / 2) (fun _ => 1) (fun _ => 1) ws N c)
    (fun b _ => by
      by_cases hg : goodB b = true
      · simp only [hg, ite_true]; exact ⟨hcB0, (goodB_iff b).1 hg⟩
      · simp only [hg]; exact ⟨zero_le_one, fun st => D8Analytic.colNorm_le_one b st⟩)
    (fun _ => (0, 0))
  rw [prod_map_ite] at hbound
  have hcount := count_ge hk h e1 N lam L 0
    (fun lo h' => ⟨Nat.zero_le _, hh lo ((hLmem lo).1 h'), he lo ((hLmem lo).1 h'),
      htr lo ((hLmem lo).1 h')⟩) hpw
  simp only [pow_zero, Nat.div_one] at hcount
  have hpow : cB ^ (D8Windows3.blocks (1 / 2) (fun _ => 1) (fun _ => 1) ws N c).countP
      goodB ≤ cB ^ Bs.card := by
    rw [← hLlen]; exact pow_le_pow_of_le_one hcB0 hcB1 hcount
  -- the average is the chain
  have havg : (((1 / 2 ^ lam : ℝ) * ∑ Y ∈ range (2 ^ lam), (-1 : ℝ) ^ (∑ ε : Fin k → Bool,
      (s ((Y + xe h e1 ε) % 2 ^ lam) + s (Int.toNat (((N : ℤ) - Y - xe h e1 ε) % 2 ^ lam))))
        : ℝ) : ℂ) =
      ((1 / (2 ^ lam : ℕ) : ℝ) : ℂ) * ∑ Y ∈ range (2 ^ lam),
        eC (1 / 2 * ∑ ω, (((fun _ => (1 : ℤ)) ω : ℤ) : ℝ) *
          (D8Windows3.pv lam N (c ω) ((fun _ => ((0 : ℕ), (0 : ℕ))) ω).1
            ((fun _ => ((0 : ℕ), (0 : ℕ))) ω).2 Y : ℝ)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    · push_cast; ring
    apply sum_congr rfl
    intro Y _
    have hpv : ∀ ω, (D8Windows3.pv lam N (c ω) 0 0 Y : ℝ) =
        (D8Interfaces.sQ lam ((Y + c ω : ℕ) : ℤ) : ℝ) -
          (D8Interfaces.sQ lam ((N : ℤ) - Y - (c ω : ℕ)) : ℝ) := by
      intro ω
      unfold D8Windows3.pv
      push_cast
      simp only [add_zero, sub_zero]
    simp only [Int.cast_one, one_mul, hpv]
    rw [sum_sub_distrib]
    have hA : ∑ ω, (D8Interfaces.sQ lam ((Y + c ω : ℕ) : ℤ) : ℝ) =
        ((∑ ω, D8Interfaces.sQ lam ((Y + c ω : ℕ) : ℤ) : ℕ) : ℝ) := by push_cast; rfl
    have hB : ∑ ω, (D8Interfaces.sQ lam ((N : ℤ) - Y - (c ω : ℕ)) : ℝ) =
        ((∑ ω, D8Interfaces.sQ lam ((N : ℤ) - Y - (c ω : ℕ)) : ℕ) : ℝ) := by push_cast; rfl
    rw [hA, hB, D8Analytic4.eC_half_sub, ← sum_add_distrib]
    rw [← Equiv.sum_comp (eqv k)]
    push_cast
    congr 1
  rw [← Complex.norm_real, havg, hchain]
  exact hbound.trans hpow

end DigitSums.D8RowMidband6

#print axioms DigitSums.D8RowMidband6.colNorm_mk
#print axioms DigitSums.D8RowMidband6.blockDigit_xe
#print axioms DigitSums.D8RowMidband6.parityCancelBound
