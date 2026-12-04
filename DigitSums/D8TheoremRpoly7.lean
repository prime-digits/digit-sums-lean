import DigitSums.D8TheoremRpoly6

/-!
# D8 §4: Theorem R^poly — Lemmas `lem:wg14-F` and `lem:wg14-dec` by a carry transfer (D8-R7 file)

Paper: `notes/round4-2026-11-25/papers-staging/D8-central-without-note/central_without_the_note.tex`
(md5 9f926721…), Section `sec:few`, Lemmas `lem:wg14-F` (free positions) and `lem:wg14-dec` (odd
moduli).

The paper groups the `u < 2^k` by their carries and bounds the number of free positions
(`E(4/3)^F ≤ 2^r`). Here the same bound is obtained by a two-state transfer over the positions
`j = 0, 1, …, k-1`: `U_j(c)` is the twisted sum over the `u < 2^j` (with prescribed low bits) whose
carry `c_j(u) = 1[(u mod 2^j) > (n mod 2^j)]` equals `c`. Going from `j` to `j+1`, a free class
(`c = n_j`) sends its mass to the class `c_{j+1} = u_j` with a unimodular factor, and a stuck class
(`c ≠ n_j`) keeps its carry and gains the factor `Σ_x e(θ 2^j x) e(α(2x - c))`, of modulus
`2|cos π(θ2^j + 2α)|`. The potential `Ψ_j = 2‖U_j(n_j)‖ + ‖U_j(1-n_j)‖` satisfies
`Ψ_{j+1} ≤ max(3/2, κ_j) Ψ_j` inside a run of `n` and `Ψ_{j+1} ≤ 4 Ψ_j` at a transition; this is
the content of Lemma `lem:wg14-F` with `ρ₀ ≥ 3/4` (the paper's `1/ρ₀ < 4/3`).

The digit function is `Y_k(u) = 2 s(u) - Σ_{i=1}^{k} c_i(u)`, the restriction of
`D(m) = 2s(m) - s(n) - C(m)` (`eq:wg14-D`) to the low `k` digits.

Status: Lean-checked (kernel); statement fidelity not yet refereed.
-/

set_option autoImplicit false

namespace DigitSums.D8TheoremRpoly7

open Finset Real DigitSums

/-! ## Part A: the carry indicator and its recursion -/

/-- `c_i(u) = 1[(u mod 2^i) > (n mod 2^i)]`. -/
def cind (n u i : ℕ) : ℕ := if n % 2 ^ i < u % 2 ^ i then 1 else 0

lemma cind_le (n u i : ℕ) : cind n u i ≤ 1 := by unfold cind; split_ifs <;> omega

/-- The next carry: `g(x, n_j, c) = 1` if `x > n_j`, `0` if `x < n_j`, `c` if `x = n_j`. -/
def gnext (x nb c : ℕ) : ℕ := if nb < x then 1 else if x < nb then 0 else c

lemma cind_low {n u j x i : ℕ} (hi : i ≤ j) : cind n (u + 2 ^ j * x) i = cind n u i := by
  unfold cind
  have : (u + 2 ^ j * x) % 2 ^ i = u % 2 ^ i := by
    have hd : 2 ^ i ∣ 2 ^ j := pow_dvd_pow 2 hi
    obtain ⟨q, hq⟩ := hd
    rw [hq, mul_assoc, Nat.add_mul_mod_self_left]
  rw [this]

lemma cind_step {n u j x : ℕ} (hu : u < 2 ^ j) (hx : x ≤ 1) :
    cind n (u + 2 ^ j * x) (j + 1) = gnext x (bit n j) (cind n u j) := by
  unfold cind gnext bit
  have hP : 0 < 2 ^ j := by positivity
  have h1 : (u + 2 ^ j * x) % 2 ^ (j + 1) = u + 2 ^ j * x := by
    apply Nat.mod_eq_of_lt
    rw [pow_succ]; interval_cases x <;> omega
  have h2 : n % 2 ^ (j + 1) = n % 2 ^ j + 2 ^ j * (n / 2 ^ j % 2) := Nat.mod_pow_succ
  have h3 : u % 2 ^ j = u := Nat.mod_eq_of_lt hu
  have hr : n % 2 ^ j < 2 ^ j := Nat.mod_lt _ hP
  rw [h1, h2, h3]
  have hb : n / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by norm_num)
  generalize n / 2 ^ j % 2 = nb at *
  generalize n % 2 ^ j = r at *
  generalize 2 ^ j = P at *
  interval_cases nb <;> interval_cases x <;> simp <;> (try split_ifs) <;> omega

/-- `Y_k(u) = 2 s(u) - Σ_{i=1}^{k} c_i(u)`. -/
def Yk (n k u : ℕ) : ℤ := 2 * (s u : ℤ) - ∑ i ∈ Ico 1 (k + 1), (cind n u i : ℤ)

lemma s_le_one_eq {x : ℕ} (hx : x ≤ 1) : s x = x := by
  interval_cases x
  · rfl
  · rfl

lemma Yk_step {n u j x : ℕ} (hu : u < 2 ^ j) (hx : x ≤ 1) :
    Yk n (j + 1) (u + 2 ^ j * x) = Yk n j u + 2 * x - gnext x (bit n j) (cind n u j) := by
  unfold Yk
  rw [s_add_two_pow_mul hu, s_le_one_eq hx, show j + 1 + 1 = (j + 1) + 1 from rfl,
    sum_Ico_succ_top (by omega), cind_step hu hx]
  have : ∑ i ∈ Ico 1 (j + 1), (cind n (u + 2 ^ j * x) i : ℤ) =
      ∑ i ∈ Ico 1 (j + 1), (cind n u i : ℤ) :=
    sum_congr rfl fun i hi => by rw [cind_low (by simp at hi; omega)]
  rw [this]; push_cast; ring

lemma gnext_free {x nb : ℕ} (hx : x ≤ 1) (hnb : nb ≤ 1) : gnext x nb nb = x := by
  unfold gnext; split_ifs <;> omega

lemma gnext_stuck {x nb c : ℕ} (hx : x ≤ 1) (hnb : nb ≤ 1) (hc : c ≤ 1) (h : c ≠ nb) :
    gnext x nb c = c := by
  unfold gnext; split_ifs <;> omega

/-! ## Part B: the transfer -/

/-- The prescribed low bits: `u_i = σ_i` for `i < min(j, R)`. -/
def okb (R σ j u : ℕ) : Prop := ∀ i ∈ range (min j R), bit u i = bit σ i

instance (R σ j u : ℕ) : Decidable (okb R σ j u) := by unfold okb; infer_instance

/-- Bit `x` is allowed at position `j`. -/
def allowed (R σ j x : ℕ) : Prop := j < R → x = bit σ j

instance (R σ j x : ℕ) : Decidable (allowed R σ j x) := by unfold allowed; infer_instance

lemma bit_top {v j x : ℕ} (hv : v < 2 ^ j) (hx : x ≤ 1) : bit (v + 2 ^ j * x) j = x := by
  rw [bit_add_mul_ge hv le_rfl, Nat.sub_self]; unfold bit; simp; omega

lemma okb_step {R σ j v x : ℕ} (hv : v < 2 ^ j) (hx : x ≤ 1) :
    okb R σ (j + 1) (v + 2 ^ j * x) ↔ okb R σ j v ∧ allowed R σ j x := by
  unfold okb allowed
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun hj => ?_⟩
    · have hi' : i < min j R := mem_range.1 hi
      rw [← bit_add_mul_lt (q := x) (by omega : i < j)]
      exact h i (mem_range.2 (by omega))
    · have := h j (mem_range.2 (by omega))
      rwa [bit_top hv hx] at this
  · rintro ⟨h1, h2⟩ i hi
    have hi' : i < min (j + 1) R := mem_range.1 hi
    rcases Nat.lt_or_ge i j with hij | hij
    · rw [bit_add_mul_lt hij]; exact h1 i (mem_range.2 (by omega))
    · have : i = j := by omega
      subst this
      rw [bit_top hv hx]; exact h2 (by omega)

/-- The class sums `U_j(c) = Σ_{u < 2^j, low bits σ, c_j(u) = c} e(θu + α Y_j(u))`. -/
noncomputable def Ucls (n R σ : ℕ) (θ α : ℝ) (j c : ℕ) : ℂ :=
  ∑ u ∈ range (2 ^ j), if okb R σ j u ∧ cind n u j = c then ee (θ * u + α * Yk n j u) else 0

/-- The transfer coefficient. -/
noncomputable def coef (n R σ : ℕ) (θ α : ℝ) (j x c c' : ℕ) : ℂ :=
  if allowed R σ j x ∧ gnext x (bit n j) c = c' then
    ee (θ * (2 ^ j * x : ℕ) + α * ((2 * x : ℤ) - gnext x (bit n j) c : ℤ)) else 0

lemma sum_range_two_pow_succC (f : ℕ → ℂ) (j : ℕ) :
    ∑ u ∈ range (2 ^ (j + 1)), f u = ∑ v ∈ range (2 ^ j), ∑ x ∈ range 2, f (v + 2 ^ j * x) := by
  rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_range_succ, sum_range_one]; simp [add_comm]

/-- **The transfer step**: `U_{j+1}(c') = Σ_{x<2} Σ_{c<2} coef(x, c, c') U_j(c)`. -/
theorem Ucls_step (n R σ : ℕ) (θ α : ℝ) (j c' : ℕ) :
    Ucls n R σ θ α (j + 1) c' =
      ∑ x ∈ range 2, ∑ c ∈ range 2, coef n R σ θ α j x c c' * Ucls n R σ θ α j c := by
  unfold Ucls
  rw [sum_range_two_pow_succC]
  symm
  calc _ = ∑ x ∈ range 2, ∑ v ∈ range (2 ^ j), ∑ c ∈ range 2, coef n R σ θ α j x c c' *
        (if okb R σ j v ∧ cind n v j = c then ee (θ * v + α * Yk n j v) else 0) := by
        refine sum_congr rfl fun x _ => ?_
        simp_rw [mul_sum]; exact sum_comm
    _ = _ := sum_comm
  symm
  refine sum_congr rfl fun v hv => ?_
  have hv' : v < 2 ^ j := mem_range.1 hv
  refine sum_congr rfl fun x hx => ?_
  have hx' : x ≤ 1 := by simp at hx; omega
  have hc := cind_le n v j
  -- the sum over `c` picks `c = c_j(v)`
  rw [sum_eq_single (cind n v j)]
  · simp only [okb_step hv' hx', cind_step hv' hx', Yk_step hv' hx']
    unfold coef
    by_cases hok : okb R σ j v
    · by_cases hal : allowed R σ j x
      · by_cases hg : gnext x (bit n j) (cind n v j) = c'
        · rw [if_pos ⟨⟨hok, hal⟩, hg⟩, if_pos ⟨hal, hg⟩, if_pos ⟨hok, trivial⟩, ← ee_add]
          congr 1; push_cast; ring
        · rw [if_neg (fun h => hg h.2), if_neg (fun h => hg h.2), zero_mul]
      · rw [if_neg (fun h => hal h.1.2), if_neg (fun h => hal h.1), zero_mul]
    · rw [if_neg (fun h => hok h.1.1)]
      simp [hok]
  · intro c _ hne
    rw [if_neg (fun h => hne h.2.symm), mul_zero]
  · intro h; exfalso; exact h (mem_range.2 (by omega))

/-- The stuck factor `κ_j = |Σ_{x allowed} e(θ 2^j x + α(2x - (1 - n_j)))|`. -/
noncomputable def kap (n R σ : ℕ) (θ α : ℝ) (j : ℕ) : ℝ :=
  ‖∑ x ∈ range 2, if allowed R σ j x then
      ee (θ * (2 ^ j * x : ℕ) + α * ((2 * x : ℤ) - (1 - bit n j : ℕ) : ℤ)) else 0‖

lemma bit_le_one' (n j : ℕ) : bit n j ≤ 1 := by unfold bit; omega

/-- **The norm step**: `‖U_{j+1}(c')‖ ≤ ‖U_j(n_j)‖ + [c' = 1 - n_j] κ_j ‖U_j(1 - n_j)‖`. -/
theorem norm_Ucls_step (n R σ : ℕ) (θ α : ℝ) (j c' : ℕ) :
    ‖Ucls n R σ θ α (j + 1) c'‖ ≤ ‖Ucls n R σ θ α j (bit n j)‖ +
      (if c' = 1 - bit n j then kap n R σ θ α j else 0) * ‖Ucls n R σ θ α j (1 - bit n j)‖ := by
  set nb := bit n j with hnb
  have hnb1 : nb ≤ 1 := bit_le_one' n j
  rw [Ucls_step, sum_comm]
  have hr : ∀ f : ℕ → ℂ, ∑ c ∈ range 2, f c = f nb + f (1 - nb) := by
    intro f
    rw [sum_range_succ, sum_range_one]
    rcases (by omega : nb = 0 ∨ nb = 1) with h | h <;> rw [h] <;> simp [add_comm]
  rw [hr]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- the free class
    rw [← sum_mul, norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    refine (norm_sum_le _ _).trans ?_
    have hle : ∀ x ∈ range 2, ‖coef n R σ θ α j x nb c'‖ ≤ if x = c' then 1 else 0 := by
      intro x hx
      have hx1 : x ≤ 1 := by simp at hx; omega
      unfold coef
      rw [gnext_free hx1 hnb1]
      by_cases h : x = c'
      · rw [if_pos h]; split_ifs <;> simp [norm_ee]
      · rw [if_neg h, if_neg (fun h' => h h'.2)]; simp
    refine (sum_le_sum hle).trans ?_
    rw [sum_ite_eq']
    split_ifs <;> norm_num
  · -- the stuck class
    rw [← sum_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (norm_nonneg _)
    unfold coef kap
    have hg : ∀ x ∈ range 2, gnext x nb (1 - nb) = 1 - nb := fun x hx =>
      gnext_stuck (by simp at hx; omega) hnb1 (by omega) (by omega)
    rw [sum_congr rfl fun x hx => by rw [hg x hx]]
    by_cases hc : c' = 1 - nb
    · subst hc; rw [if_pos rfl]
      congr 1; refine sum_congr rfl fun x _ => ?_
      by_cases ha : allowed R σ j x
      · rw [if_pos ⟨ha, rfl⟩, if_pos ha]
      · rw [if_neg (fun h => ha h.1), if_neg ha]
    · rw [if_neg hc]
      simp only [show ∀ x, ¬ (allowed R σ j x ∧ 1 - nb = c') from fun x h => hc h.2.symm,
        if_false, sum_const_zero, norm_zero]

lemma kap_nonneg (n R σ : ℕ) (θ α : ℝ) (j : ℕ) : 0 ≤ kap n R σ θ α j := norm_nonneg _

lemma kap_le_two (n R σ : ℕ) (θ α : ℝ) (j : ℕ) : kap n R σ θ α j ≤ 2 := by
  unfold kap
  refine (norm_sum_le _ _).trans ?_
  calc ∑ x ∈ range 2, ‖(if allowed R σ j x then
        ee (θ * (2 ^ j * x : ℕ) + α * ((2 * x : ℤ) - (1 - bit n j : ℕ) : ℤ)) else 0 : ℂ)‖
      ≤ ∑ _x ∈ range 2, (1 : ℝ) := sum_le_sum fun x _ => by split_ifs <;> simp [norm_ee]
    _ = 2 := by simp

/-- At a position `j ≥ R` (both bits allowed): `κ_j = 2|cos π(θ 2^j + 2α)|`. -/
lemma kap_eq_cos {n R σ : ℕ} {θ α : ℝ} {j : ℕ} (hj : R ≤ j) :
    kap n R σ θ α j = 2 * |Real.cos (Real.pi * (θ * 2 ^ j + 2 * α))| := by
  unfold kap
  have ha : ∀ x, allowed R σ j x := fun x h => absurd h (by omega)
  simp only [ha, if_true, sum_range_succ, sum_range_zero, zero_add]
  rw [norm_ee_add_ee]
  congr 3
  push_cast; ring

/-- The potential `Ψ_j = 2‖U_j(n_j)‖ + ‖U_j(1 - n_j)‖`. -/
noncomputable def Psi (n R σ : ℕ) (θ α : ℝ) (j : ℕ) : ℝ :=
  2 * ‖Ucls n R σ θ α j (bit n j)‖ + ‖Ucls n R σ θ α j (1 - bit n j)‖

/-- The step factor: `max(3/2, κ_j)` inside a run, `max(3/2, 2κ_j)` at a transition. -/
noncomputable def lam (n R σ : ℕ) (θ α : ℝ) (j : ℕ) : ℝ :=
  if bit n (j + 1) = bit n j then max (3 / 2) (kap n R σ θ α j)
  else max (3 / 2) (2 * kap n R σ θ α j)

lemma lam_nonneg (n R σ : ℕ) (θ α : ℝ) (j : ℕ) : 0 ≤ lam n R σ θ α j := by
  unfold lam; split_ifs <;> exact le_trans (by norm_num) (le_max_left _ _)

/-- **`Ψ_{j+1} ≤ λ_j Ψ_j`** (this is Lemma `lem:wg14-F` in transfer form). -/
theorem Psi_step (n R σ : ℕ) (θ α : ℝ) (j : ℕ) :
    Psi n R σ θ α (j + 1) ≤ lam n R σ θ α j * Psi n R σ θ α j := by
  set nb := bit n j with hnb
  have hnb1 : nb ≤ 1 := bit_le_one' n j
  have hnb'1 : bit n (j + 1) ≤ 1 := bit_le_one' n (j + 1)
  set A := ‖Ucls n R σ θ α j nb‖
  set B := ‖Ucls n R σ θ α j (1 - nb)‖
  set κ := kap n R σ θ α j
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have hκ : 0 ≤ κ := kap_nonneg _ _ _ _ _ _
  have hfree := norm_Ucls_step n R σ θ α j nb
  have hstuck := norm_Ucls_step n R σ θ α j (1 - nb)
  rw [if_neg (by omega)] at hfree
  rw [if_pos rfl] at hstuck
  simp only [zero_mul, add_zero] at hfree
  unfold Psi lam
  by_cases hs : bit n (j + 1) = nb
  · rw [if_pos hs, hs]
    have hm1 := le_max_left (3 / 2 : ℝ) κ
    have hm2 := le_max_right (3 / 2 : ℝ) κ
    calc 2 * ‖Ucls n R σ θ α (j + 1) nb‖ + ‖Ucls n R σ θ α (j + 1) (1 - nb)‖
        ≤ 2 * A + (A + κ * B) := by linarith
      _ = 3 / 2 * (2 * A) + κ * B := by ring
      _ ≤ max (3 / 2) κ * (2 * A) + max (3 / 2) κ * B := by gcongr
      _ = max (3 / 2) κ * (2 * A + B) := by ring
  · rw [if_neg hs]
    have hs' : bit n (j + 1) = 1 - nb := by omega
    rw [hs', show 1 - (1 - nb) = nb by omega]
    have hm1 := le_max_left (3 / 2 : ℝ) (2 * κ)
    have hm2 := le_max_right (3 / 2 : ℝ) (2 * κ)
    calc 2 * ‖Ucls n R σ θ α (j + 1) (1 - nb)‖ + ‖Ucls n R σ θ α (j + 1) nb‖
        ≤ 2 * (A + κ * B) + A := by linarith
      _ = 3 / 2 * (2 * A) + 2 * κ * B := by ring
      _ ≤ max (3 / 2) (2 * κ) * (2 * A) + max (3 / 2) (2 * κ) * B := by gcongr
      _ = max (3 / 2) (2 * κ) * (2 * A + B) := by ring

lemma Ucls_zero (n R σ : ℕ) (θ α : ℝ) (c : ℕ) :
    Ucls n R σ θ α 0 c = if c = 0 then 1 else 0 := by
  unfold Ucls
  have hok : okb R σ 0 0 := by unfold okb; simp
  have hc : cind n 0 0 = 0 := by unfold cind; simp
  have hY : Yk n 0 0 = 0 := by unfold Yk; simp [s]
  simp only [pow_zero, sum_range_one, hc, hY]
  by_cases h : c = 0
  · subst h; rw [if_pos ⟨hok, rfl⟩, if_pos rfl]; simp [ee_zero]
  · rw [if_neg (fun h' => h h'.2.symm), if_neg h]

lemma Psi_zero_le (n R σ : ℕ) (θ α : ℝ) : Psi n R σ θ α 0 ≤ 2 := by
  unfold Psi
  rw [Ucls_zero, Ucls_zero]
  have := bit_le_one' n 0
  rcases (by omega : bit n 0 = 0 ∨ bit n 0 = 1) with h | h <;> rw [h] <;> norm_num

/-- **`Ψ_k ≤ 2 Π_{j<k} λ_j`.** -/
theorem Psi_le_prod (n R σ : ℕ) (θ α : ℝ) :
    ∀ k, Psi n R σ θ α k ≤ 2 * ∏ j ∈ range k, lam n R σ θ α j
  | 0 => by simpa using Psi_zero_le n R σ θ α
  | k + 1 => by
    rw [prod_range_succ]
    refine (Psi_step n R σ θ α k).trans ?_
    have ih := Psi_le_prod n R σ θ α k
    have := lam_nonneg n R σ θ α k
    calc lam n R σ θ α k * Psi n R σ θ α k ≤ lam n R σ θ α k * (2 * ∏ j ∈ range k, lam n R σ θ α j) :=
          mul_le_mul_of_nonneg_left ih this
      _ = _ := by ring

/-- **The block sum** (proof of `lem:wg14-dec`, "Hence `D(m) = D_k(u) + h(c_k(u))`"): for any
`h`, `|Σ_{u < 2^k, low bits σ} e(θu + α(Y_k(u) + h(c_k(u))))| ≤ Ψ_k ≤ 2 Π_{j<k} λ_j`. -/
theorem block_sum_le (n R σ : ℕ) (θ α : ℝ) (k : ℕ) (h : ℕ → ℝ) :
    ‖∑ u ∈ range (2 ^ k), if okb R σ k u then
        ee (θ * u + α * ((Yk n k u : ℝ) + h (cind n u k))) else 0‖ ≤
      2 * ∏ j ∈ range k, lam n R σ θ α j := by
  have hsplit : ∑ u ∈ range (2 ^ k), (if okb R σ k u then
        ee (θ * u + α * ((Yk n k u : ℝ) + h (cind n u k))) else 0) =
      ee (α * h (bit n k)) * Ucls n R σ θ α k (bit n k) +
        ee (α * h (1 - bit n k)) * Ucls n R σ θ α k (1 - bit n k) := by
    unfold Ucls
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    have hc := cind_le n u k
    have hb := bit_le_one' n k
    by_cases hok : okb R σ k u
    · rw [if_pos hok]
      rcases (by omega : cind n u k = bit n k ∨ cind n u k = 1 - bit n k) with h1 | h1
      · rw [if_pos ⟨hok, h1⟩, if_neg (fun h' => by omega), h1, mul_zero, add_zero, ← ee_add]
        congr 1; ring
      · rw [if_neg (fun h' => by omega), if_pos ⟨hok, h1⟩, h1, mul_zero, zero_add, ← ee_add]
        congr 1; ring
    · rw [if_neg hok, if_neg (fun h' => hok h'.1), if_neg (fun h' => hok h'.1)]; simp
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_ee, norm_ee, one_mul, one_mul]
  refine le_trans ?_ (Psi_le_prod n R σ θ α k)
  unfold Psi
  have := norm_nonneg (Ucls n R σ θ α k (bit n k))
  linarith

/-- The number of transitions of `n` read in `[0, k]`: `#{j < k : n_{j+1} ≠ n_j}`. -/
def Tb (n k : ℕ) : ℕ := ((range k).filter (fun j => bit n (j + 1) ≠ bit n j)).card

/-- **The product of the step factors** (Lemma `lem:wg14-F` with the good positions of
`lem:wg14-dec`): if `|cos π(θ2^j + 2α)| ≤ ρ` at every `j` of a set `G ⊆ [R, k)` and
`3/4 ≤ ρ ≤ 1`, then `Π_{j<k} λ_j ≤ 2^k 2^{T} ρ^{|G| - T}`, `T` the number of transitions read.
(The paper: `2^k 2^r ρ₀^{|G|}`; here the transitions cost `(2/ρ)` each instead of `2`.) -/
theorem prod_lam_le (n R σ : ℕ) (θ α : ℝ) (k : ℕ) {ρ : ℝ} (hρ : 3 / 4 ≤ ρ) (hρ1 : ρ ≤ 1)
    (G : Finset ℕ) (hG : ∀ j ∈ G, R ≤ j ∧ j < k ∧
      |Real.cos (Real.pi * (θ * 2 ^ j + 2 * α))| ≤ ρ) :
    ∏ j ∈ range k, lam n R σ θ α j ≤ 2 ^ k * 2 ^ Tb n k * ρ ^ (G.card - Tb n k) := by
  set f : ℕ → ℝ := fun j => if bit n (j + 1) ≠ bit n j then 2 else if j ∈ G then ρ else 1
    with hf
  have hρ0 : 0 ≤ ρ := by linarith
  have hlam : ∀ j ∈ range k, lam n R σ θ α j ≤ 2 * f j := by
    intro j _
    have hκ2 := kap_le_two n R σ θ α j
    unfold lam
    simp only [hf]
    by_cases hb : bit n (j + 1) = bit n j
    · rw [if_pos hb, if_neg (not_not.2 hb)]
      by_cases hj : j ∈ G
      · rw [if_pos hj]
        obtain ⟨hRj, -, hc⟩ := hG j hj
        rw [kap_eq_cos hRj]
        exact max_le (by linarith) (by linarith)
      · rw [if_neg hj]; exact max_le (by norm_num) (by linarith)
    · rw [if_neg hb, if_pos hb]; exact max_le (by norm_num) (by linarith)
  have hf0 : ∀ j ∈ range k, 0 ≤ lam n R σ θ α j := fun j _ => lam_nonneg _ _ _ _ _ _
  calc ∏ j ∈ range k, lam n R σ θ α j ≤ ∏ j ∈ range k, (2 * f j) := Finset.prod_le_prod₀ hf0 hlam
    _ = 2 ^ k * ∏ j ∈ range k, f j := by rw [prod_mul_distrib, prod_const, card_range]
    _ ≤ 2 ^ k * (2 ^ Tb n k * ρ ^ (G.card - Tb n k)) := by
        gcongr
        simp only [hf]
        rw [prod_ite, prod_const, prod_ite, prod_const_one, mul_one, prod_const]
        unfold Tb
        set T := ((range k).filter (fun j => bit n (j + 1) ≠ bit n j)).card
        set S := ((range k).filter (fun j => ¬ bit n (j + 1) ≠ bit n j)).filter (fun j => j ∈ G)
        refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1 ?_) (by positivity)
        -- `|G| - T ≤ |S|`: every `j ∈ G` is either a transition or in `S`
        have hsub : G ⊆ S ∪ (range k).filter (fun j => bit n (j + 1) ≠ bit n j) := by
          intro j hj
          obtain ⟨-, hjk, -⟩ := hG j hj
          by_cases hb : bit n (j + 1) ≠ bit n j
          · exact mem_union_right _ (mem_filter.2 ⟨mem_range.2 hjk, hb⟩)
          · exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_range.2 hjk, hb⟩, hj⟩)
        have := (card_le_card hsub).trans (card_union_le _ _)
        omega
    _ = 2 ^ k * 2 ^ Tb n k * ρ ^ (G.card - Tb n k) := by ring

end DigitSums.D8TheoremRpoly7

#print axioms DigitSums.D8TheoremRpoly7.Psi_step
#print axioms DigitSums.D8TheoremRpoly7.block_sum_le
#print axioms DigitSums.D8TheoremRpoly7.prod_lam_le
