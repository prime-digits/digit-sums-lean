import Mathlib.Tactic

/-!
# P21 Base-13 Weighted $L^p$ Gate Transfer and Certificate Arithmetic (`L070`)

Formalizes the algebra and rational certificate inequalities of Section `sec:base13_Lp`
(`prop:weighted_Lp_transfer`, `thm:base13_Lp`, `tab:base13_Lp_cert`) of
`D19-two-missing-digits/two_missing_digits.tex`:

1. The exponent algebra of the weighted $L^p$ gate transfer $c \mapsto c_2(w) = 1 - d_2(w)$,
   including the Markov monomial identity $(Bp - A)v_p + B\sigma_p = (2B - A)v_p$,
   the endpoint checks $Bp - A \ge 0$ at $p = 4/3$ (and all $p \in [4/3, 2)$), and the
   gate implication chain among Conditions C1--C11.
2. Exact integer arithmetic for the base-13 symmetric weight vector
   `w_base = [63, 94, 97, 98, 99, 100, 99, 98, 97, 94, 63]` ($W_1 = 1002$, $W_2 = 93238$,
   $w_{\max} = 100$, coprime weight sums $1002$ and $939$).
3. Rational verification of every gate comparison in `tab:base13_Lp_cert` using the
   certified rational bounds quoted from the table, together with the `thm:M2` auxiliary
   checks and the final prime-count exponent lower bound `0.898490`.

**Scope note:** The outward-rounded interval-arithmetic computation that produces the
certified moment bounds (`v43_ub`, `sigma1_ub`, `d2_ub`, `c1_lb`) is out of scope; those
certified values are entered here as rational constants quoted verbatim from
`tab:base13_Lp_cert` and `thm:base13_Lp`.
-/

namespace DigitSums.P21Base13

/-! ## Part 1: Weighted $L^p$ Transfer Exponent Algebra -/

/-- Effective $L^p$ exceptional-set exponent $v_p(\sigma_p) := \sigma_p / (2 - p)$. -/
def vp (p sigma_p : ℚ) : ℚ := sigma_p / (2 - p)

/-- Parseval exponent $c_2(d_2) := 1 - d_2$. -/
def c2_of_d2 (d2 : ℚ) : ℚ := 1 - d2

/-- Weakened $L^1$ exponent $\tilde\sigma_1 := \max(\sigma_1, c_2 / 3)$ (Condition C7). -/
def sigma1_tilde (sigma1 c2 : ℚ) : ℚ := max sigma1 (c2 / 3)

/-- At $p = 3/2$, $v_{3/2}(\sigma) = 2\sigma$, recovering Karwatowski's parameter $v$. -/
theorem vp_at_three_halves (σ : ℚ) : vp (3 / 2) σ = 2 * σ := by
  unfold vp
  ring

/-- At the lower endpoint $p = 4/3$, $2 - p = 2/3$ and $v_{4/3}(\sigma) = \frac{3}{2}\sigma$. -/
theorem vp_at_four_thirds (σ : ℚ) : vp (4 / 3) σ = (3 / 2) * σ := by
  unfold vp
  ring

/-- Markov exceptional-set monomial identity: for any $p < 2$,
$(Bp - A)v_p + B\sigma_p = (2B - A)v_p$, independent of $p$ once expressed in terms of $v_p$. -/
theorem markov_monomial_invariance {p σ A B : ℚ} (hp : p < 2) :
    (B * p - A) * vp p σ + B * σ = (2 * B - A) * vp p σ := by
  unfold vp
  have h2p : (2 : ℚ) - p ≠ 0 := by linarith
  field_simp [h2p]
  ring

/-- On any dyadic level $\alpha \in [0, v_p]$, when $Bp - A \ge 0$, the exponent
$(Bp - A)\alpha + B\sigma_p$ is maximized at $\alpha = v_p$ with value $(2B - A)v_p$. -/
theorem markov_monomial_max {p σ A B α : ℚ} (hp : p < 2)
    (hAB : 0 ≤ B * p - A) (hα : α ≤ vp p σ) :
    (B * p - A) * α + B * σ ≤ (2 * B - A) * vp p σ := by
  have h1 : (B * p - A) * α ≤ (B * p - A) * vp p σ := mul_le_mul_of_nonneg_left hα hAB
  linarith [markov_monomial_invariance (p := p) (σ := σ) (A := A) (B := B) hp]

/-- Every $(A, B)$ pair appearing in `prop:Lp_transfer` and `prop:weighted_Lp_transfer`
satisfies $Bp - A \ge 0$ for all $p \in [4/3, 2)$ (with exact equality at $p = 4/3$ for C10b). -/
theorem markov_pairs_nonneg_on_range {p : ℚ} (hp : (4 / 3 : ℚ) ≤ p) :
    0 ≤ (1 : ℚ) * p - 0 ∧          -- Lemma 5 (Gate A): (A, B) = (0, 1)
    0 ≤ (2 : ℚ) * p - 2 ∧          -- Lemma 5 (Gate A): (A, B) = (2, 2)
    0 ≤ (1 : ℚ) * p - 1 ∧          -- Lemma 6 Case 2b (Gate D): (A, B) = (1, 1)
    0 ≤ (13 / 4 : ℚ) * p - 4 ∧     -- Lemma 7 term 1 (Gate B): (A, B) = (4, 13/4)
    0 ≤ (3 / 2 : ℚ) * p - 2 ∧      -- Lemma 7 term 2 (C10b): (A, B) = (2, 3/2)
    0 ≤ (7 / 2 : ℚ) * p - 3 := by  -- Lemma 7 term 3 (C10c): (A, B) = (3, 7/2)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Exact values of $Bp - A$ at the lower endpoint $p = 4/3$, confirming C10b is sharp ($= 0$). -/
theorem markov_pairs_at_four_thirds :
    (1 : ℚ) * (4 / 3) - 1 = 1 / 3 ∧
    (13 / 4 : ℚ) * (4 / 3) - 4 = 1 / 3 ∧
    (3 / 2 : ℚ) * (4 / 3) - 2 = 0 ∧
    (7 / 2 : ℚ) * (4 / 3) - 3 = 5 / 3 := by
  norm_num

/-- Gate implication chain for $v_p$: Gate A ($v_p < 23/80$) implies C2--C3 ($v_p < 1$),
Gate B ($v_p < 36/125$), C10b ($v_p < 9/25$), C10c ($v_p < 79/200$), and (for $c_2 \ge 7/8$)
Gate D ($v_p < (2 + c_2)/10$). -/
theorem gateA_implies_v_gates {v c2 : ℚ} (hA : v < 23 / 80) (hc2 : 7 / 8 ≤ c2) :
    v < 1 ∧
    v < 36 / 125 ∧
    v < 9 / 25 ∧
    v < 79 / 200 ∧
    v < (2 + c2) / 10 := by
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Gate implication chain for $\tilde\sigma_1$: Gate C1 ($\tilde\sigma_1 < 1/3$) implies
C1 ($\tilde\sigma_1 < 1/2$), Gate G ($\tilde\sigma_1 < 9/25$), and (for $c_2 > 2/3$)
Gate E1 ($\tilde\sigma_1 < c_2/2$). -/
theorem gateC1_implies_sigma1_gates {s1 c2 : ℚ} (hC1 : s1 < 1 / 3) (hc2 : 2 / 3 < c2) :
    s1 < 1 / 2 ∧
    s1 < 9 / 25 ∧
    s1 < c2 / 2 := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ## Part 2: Exact Integer Arithmetic for `w_base` in Base 13 -/

/-- The symmetric smoothed integer weight vector of Theorem `thm:base13_Lp`. -/
def wBase : List ℕ := [63, 94, 97, 98, 99, 100, 99, 98, 97, 94, 63]

/-- $W_1 = \sum w_{\mathrm{base}} = 1002$. -/
theorem wBase_W1 : wBase.sum = 1002 := by decide

/-- $W_2 = \sum w_{\mathrm{base}}^2 = 93238$. -/
theorem wBase_W2 : (wBase.map (fun x => x * x)).sum = 93238 := by decide

/-- Length of $w_{\mathrm{base}}$ is $11 = 13 - 2$. -/
theorem wBase_len : wBase.length = 11 := by decide

/-- $w_{\max} = 100$ bounds every entry of $w_{\mathrm{base}}$. -/
theorem wBase_le_max : ∀ x ∈ wBase, x ≤ 100 := by decide

/-- Structural positivity checks for the three interval pairs $\{0, 12\}$, $\{0, 1\}$, $\{11, 12\}$:
coprime weight sums $W_{\mathrm{cop}} \in \{1002, 939\} > 0$ and $w_0(0) \in \{0, 63\} < 1002$. -/
theorem base13_structural_checks :
    (0 : ℕ) < 1002 ∧ (0 : ℕ) < 1002 - 63 ∧ 1002 - 63 = 939 ∧ (63 : ℕ) < 1002 := by
  norm_num

/-! ## Part 3: Rational Certificate Comparisons (`tab:base13_Lp_cert` and `thm:base13_Lp`) -/

/-- Certified upper bound on $v_{4/3}(w)$ quoted from `tab:base13_Lp_cert`. -/
def v43_ub : ℚ := 287385 / 1000000

/-- Certified lower bound on $v_{4/3}(w)$ quoted from `tab:base13_Lp_cert`. -/
def v43_lb : ℚ := 287218 / 1000000

/-- Certified upper bound on $\sigma_1(w)$ quoted from `tab:base13_Lp_cert`. -/
def sigma1_ub : ℚ := 298969 / 1000000

/-- Certified upper bound on $d_2(w)$ quoted from `thm:base13_Lp`. -/
def d2_ub : ℚ := 73434 / 1000000

/-- Certified lower bound on $c_2(w) = 1 - d_2(w)$ derived from `d2_ub` ($= 0.926566$). -/
def c2_lb : ℚ := c2_of_d2 d2_ub

/-- Weakened $\tilde\sigma_1 = \max(\sigma_1, c_2/3)$ upper bound quoted from `tab:base13_Lp_cert`. -/
def s1_tilde_cert : ℚ := 308856 / 1000000

/-- Certified lower bound on $c_1(w) = \log(1002/100)/\log 13$ quoted from `thm:base13_Lp`. -/
def c1_cert : ℚ := 89849068 / 100000000

/-- Final prime-count exponent lower bound stated in `thm:base13_Lp` (after `R374` fix). -/
def c1_target : ℚ := 898490 / 1000000

/-- Sanity check: `v43_lb < v43_ub` and `sigma1_ub ≤ c2_lb / 3 ≤ s1_tilde_cert`. -/
theorem cert_constants_consistent :
    v43_lb < v43_ub ∧
    sigma1_ub < c2_lb / 3 ∧
    c2_lb / 3 < s1_tilde_cert ∧
    sigma1_tilde sigma1_ub c2_lb = c2_lb / 3 := by
  unfold v43_lb v43_ub sigma1_ub c2_lb c2_of_d2 d2_ub s1_tilde_cert sigma1_tilde
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [max_eq_right]
  norm_num

/-- Every gate in `tab:base13_Lp_cert` passes strictly at $p = 4/3$ using the conservative
rational bounds `v43_ub`, `c2_lb`, and `s1_tilde_cert`. -/
theorem tab_base13_Lp_cert_all_gates :
    -- C4 (Gate A): v_{4/3} < 23/80
    v43_ub < 23 / 80 ∧
    -- C10a (Gate B): v_{4/3} < 36/125
    v43_ub < 36 / 125 ∧
    -- C9a (Gate C1): \tilde\sigma_1 < 1/3
    s1_tilde_cert < 1 / 3 ∧
    -- C9b (Gate C2): ((1 - \tilde\sigma_1)/2) * (1 - \tilde\sigma_1 + c_2/2) - v_{4/3} > 0
    0 < ((1 - s1_tilde_cert) / 2) * (1 - s1_tilde_cert + c2_lb / 2) - v43_ub ∧
    -- C8 (Gate D): v_{4/3} < (2 + c_2)/10
    v43_ub < (2 + c2_lb) / 10 ∧
    -- C5 (Gate E1): \tilde\sigma_1 < c_2/2
    s1_tilde_cert < c2_lb / 2 ∧
    -- C6 (Gate E2): (1 - \tilde\sigma_1) - 2 * v_{4/3} * (2 - c_2) > 0
    0 < (1 - s1_tilde_cert) - 2 * v43_ub * (2 - c2_lb) ∧
    -- C11 (Gate G): \tilde\sigma_1 < 9/25
    s1_tilde_cert < 9 / 25 ∧
    -- C10b--c (implied by Gate A, verified explicitly)
    v43_ub < 9 / 25 ∧
    v43_ub < 79 / 200 := by
  unfold v43_ub s1_tilde_cert c2_lb c2_of_d2 d2_ub
  norm_num

/-- Exact rational margins from the quoted 6-decimal upper/lower bounds. -/
theorem tab_base13_Lp_cert_margins :
    (23 / 80 : ℚ) - v43_ub = 115 / 1000000 ∧
    (36 / 125 : ℚ) - v43_ub = 615 / 1000000 ∧
    (1 / 3 : ℚ) - s1_tilde_cert > 24477 / 1000000 ∧
    ((1 - s1_tilde_cert) / 2) * (1 - s1_tilde_cert + c2_lb / 2) - v43_ub > 111552 / 1000000 ∧
    (2 + c2_lb) / 10 - v43_ub > 5271 / 1000000 ∧
    c2_lb / 2 - s1_tilde_cert = 154427 / 1000000 ∧
    (1 - s1_tilde_cert) - 2 * v43_ub * (2 - c2_lb) > 74166 / 1000000 ∧
    (9 / 25 : ℚ) - s1_tilde_cert = 51144 / 1000000 := by
  unfold v43_ub s1_tilde_cert c2_lb c2_of_d2 d2_ub
  norm_num

/-- Auxiliary `thm:M2` checks and final exponent lower bound `0.898490` in `thm:base13_Lp`. -/
theorem thm_base13_Lp_exponent_and_M2_aux :
    sigma1_ub < 27 / 77 ∧
    d2_ub < 1 / 8 ∧
    (1 / 2 : ℚ) < c1_target ∧
    c1_target < c1_cert := by
  unfold sigma1_ub d2_ub c1_target c1_cert
  norm_num

#print axioms vp_at_three_halves
#print axioms vp_at_four_thirds
#print axioms markov_monomial_invariance
#print axioms markov_monomial_max
#print axioms markov_pairs_nonneg_on_range
#print axioms markov_pairs_at_four_thirds
#print axioms gateA_implies_v_gates
#print axioms gateC1_implies_sigma1_gates
#print axioms wBase_W1
#print axioms wBase_W2
#print axioms cert_constants_consistent
#print axioms tab_base13_Lp_cert_all_gates
#print axioms tab_base13_Lp_cert_margins
#print axioms thm_base13_Lp_exponent_and_M2_aux

end DigitSums.P21Base13
