import DigitSums.H4P.HL.E.R13_MajorSingular
import DigitSums.H4P.HL.E.R13_Tile
import DigitSums.H4P.HL.E.R13_OneHat

/-!
# R13.6b-i (seat r13): generic lemmas for `SWtoArcApprox`

Paper: `H4-final-v7.3.tex`, l.288 ("On a major arc `α = a/q₀ + ξ`, by Siegel–Walfisz …
`f̂(α) = g(q₀, a)·1̂(ξ) + O(X' L^{-B})` with `|g| ≤ μ²(q₀)/φ(q₀)`").

The paper gives no details; this file supplies the four ingredients (see the plan in
`R13_MajorSingular`):
* `abel_bound` — partial summation against a phase with bounded increments;
* `psi0_SW` — Siegel–Walfisz (window form, the accepted Input `SiegelWalfisz`) ⇒
  `ψ(y; q, v) = y/φ(q) + O(C y (log z)^{-N} + z log z)` for all `y ≥ z`, by dyadic halving;
* `class_sum` — the class `n ≡ u (q₀)` of `n ↦ Wn + c` is the class `m ≡ Wu + c (Wq₀)`;
* `singular_le` — the singular factor `(φ(W)/φ(Wq₀)) ∑_{u<q₀, (Wu+c,q₀)=1} e(-ua/q₀)` has norm
  `≤ gB W q₀` for `q₀ > 1`, `(a, q₀) = 1`, `(c, W) = 1` (Ramanujan sum when `(q₀, W) = 1`; zero
  otherwise, by the shift `u ↦ u + q₀/p`).
-/

open Finset Filter

namespace H4P.HL.E.R13.SWArc

open H4P.SpecHL H4P.HL H4P.HL.E.R13

/-! ### Partial summation -/

/-- If the partial sums of `b` over `(A, y]` are `≤ ε` and `z` has steps `≤ δ`, `|z| ≤ 1`, then
`|∑_{A<n≤B} b_n z_n| ≤ ε + (B - A) ε δ`. -/
theorem abel_bound (A : ℕ) (b z : ℕ → ℂ) (ε δ : ℝ) (hε : 0 ≤ ε)
    (B : ℕ) (hAB : A ≤ B)
    (hP : ∀ y, A ≤ y → y ≤ B → ‖∑ n ∈ Ioc A y, b n‖ ≤ ε) (hz1 : ∀ n, ‖z n‖ ≤ 1)
    (hz : ∀ n, ‖z (n + 1) - z n‖ ≤ δ) :
    ‖∑ n ∈ Ioc A B, b n * z n‖ ≤ ε + ((B : ℝ) - A) * (ε * δ) := by
  have hT : ∀ B', A ≤ B' → B' ≤ B →
      ‖∑ n ∈ Ioc A B', b n * z n - (∑ n ∈ Ioc A B', b n) * z B'‖ ≤
      ((B' : ℝ) - A) * (ε * δ) := by
    intro B' hB'
    induction B', hB' using Nat.le_induction with
    | base => intro _; simp
    | succ B hB ih =>
      intro hBB
      have ih := ih (by omega)
      rw [Finset.sum_Ioc_succ_top hB, Finset.sum_Ioc_succ_top hB]
      have e1 : (∑ n ∈ Ioc A B, b n * z n + b (B + 1) * z (B + 1)) -
          (∑ n ∈ Ioc A B, b n + b (B + 1)) * z (B + 1) =
          (∑ n ∈ Ioc A B, b n * z n - (∑ n ∈ Ioc A B, b n) * z B) -
            (∑ n ∈ Ioc A B, b n) * (z (B + 1) - z B) := by ring
      rw [e1]
      have h2 : ‖(∑ n ∈ Ioc A B, b n) * (z (B + 1) - z B)‖ ≤ ε * δ := by
        rw [norm_mul]
        exact mul_le_mul (hP B hB (by omega)) (hz B) (norm_nonneg _) hε
      calc _ ≤ ‖∑ n ∈ Ioc A B, b n * z n - (∑ n ∈ Ioc A B, b n) * z B‖ +
            ‖(∑ n ∈ Ioc A B, b n) * (z (B + 1) - z B)‖ := norm_sub_le _ _
        _ ≤ ((B : ℝ) - A) * (ε * δ) + ε * δ := add_le_add ih h2
        _ = (((B + 1 : ℕ) : ℝ) - A) * (ε * δ) := by push_cast; ring
  have h1 : ‖(∑ n ∈ Ioc A B, b n) * z B‖ ≤ ε := by
    rw [norm_mul]
    calc ‖∑ n ∈ Ioc A B, b n‖ * ‖z B‖ ≤ ε * 1 :=
          mul_le_mul (hP B hAB le_rfl) (hz1 B) (norm_nonneg _) hε
      _ = ε := mul_one ε
  have e2 : ∑ n ∈ Ioc A B, b n * z n = (∑ n ∈ Ioc A B, b n) * z B +
      (∑ n ∈ Ioc A B, b n * z n - (∑ n ∈ Ioc A B, b n) * z B) := by ring
  rw [e2]
  exact (norm_add_le _ _).trans (add_le_add h1 (hT B hAB le_rfl))

/-- `‖e t - 1‖ ≤ 2π|t|`. -/
theorem norm_e_sub_one_le (t : ℝ) : ‖e t - 1‖ ≤ 2 * Real.pi * |t| := by
  have h : e t = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
    unfold e; congr 1; push_cast; ring
  rw [h]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

/-- The phase `z_n = e(-nβ)`. -/
theorem phase_step (β : ℝ) (n : ℕ) :
    ‖e (-(((n + 1 : ℕ) : ℝ) * β)) - e (-((n : ℝ) * β))‖ ≤ 2 * Real.pi * |β| := by
  have h : e (-(((n + 1 : ℕ) : ℝ) * β)) - e (-((n : ℝ) * β)) =
      e (-((n : ℝ) * β)) * (e (-β) - 1) := by
    rw [mul_sub, ← e_add', mul_one]; push_cast; congr 2; ring
  rw [h, norm_mul, norm_e, one_mul]
  refine (norm_e_sub_one_le _).trans (le_of_eq ?_)
  rw [abs_neg]

/-! ### Siegel–Walfisz on initial segments -/

/-- `ψ(y; q, v) = ∑_{m ≤ y, m % q = v} Λ(m)`. -/
noncomputable def psi0 (q v : ℕ) (y : ℝ) : ℝ :=
  ∑ m ∈ Finset.Ioc 0 ⌊y⌋₊, if m % q = v then vM m else 0

theorem psi0_nonneg (q v : ℕ) (y : ℝ) : 0 ≤ psi0 q v y := by
  unfold psi0
  refine sum_nonneg fun m _ => ?_
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

theorem psi0_le (q v : ℕ) (y : ℝ) (hy : 1 ≤ y) : psi0 q v y ≤ y * Real.log y := by
  unfold psi0
  have hterm : ∀ m ∈ Finset.Ioc 0 ⌊y⌋₊, (if m % q = v then vM m else 0) ≤ Real.log y := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
    have hmy : (m : ℝ) ≤ y := (Nat.le_floor_iff (by linarith)).1 hm.2
    have h1 : vM m ≤ Real.log m := ArithmeticFunction.vonMangoldt_le_log
    have h2 : Real.log m ≤ Real.log y := Real.log_le_log (by linarith) hmy
    have h0 : 0 ≤ Real.log m := Real.log_nonneg hm1
    split_ifs <;> linarith
  calc _ ≤ ∑ m ∈ Finset.Ioc 0 ⌊y⌋₊, Real.log y := sum_le_sum hterm
    _ = (⌊y⌋₊ : ℝ) * Real.log y := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]
    _ ≤ y * Real.log y :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (by linarith)) (Real.log_nonneg hy)

theorem psi0_split (q v : ℕ) (y : ℝ) (hy : 0 ≤ y) :
    psi0 q v y = psi0 q v (y / 2) + ∑ m ∈ win (y / 2), if m % q = v then vM m else 0 := by
  unfold psi0 win
  rw [show 2 * (y / 2) = y by ring]
  rw [Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_le_floor (by linarith))]

/-- **SW on initial segments.** From the window form, by halving down to `z`. -/
theorem psi0_SW (hSW : H4P.HL.D.Inputs.SiegelWalfisz) (N : ℝ) (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 2 ≤ z → ∀ q v : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log z ^ N → v < q →
      Nat.Coprime v q → ∀ y : ℝ, z ≤ y →
        |psi0 q v y - y / (Nat.totient q : ℝ)| ≤
          C * y / Real.log z ^ N + 2 * z * (Real.log (2 * z) + 1) := by
  obtain ⟨C0, hC0⟩ := hSW N hN
  refine ⟨max C0 0, le_max_right _ _, ?_⟩
  intro z hz q v hq hqz hv hcop
  set C := max C0 0 with hCdef
  have hC : 0 ≤ C := le_max_right _ _
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hLN : 0 < Real.log z ^ N := Real.rpow_pos_of_pos hlz N
  have hφ : (1 : ℝ) ≤ Nat.totient q := by
    exact_mod_cast Nat.totient_pos.2 (by omega)
  have hl2z : 0 ≤ Real.log (2 * z) := Real.log_nonneg (by linarith)
  have key : ∀ n : ℕ, ∀ y : ℝ, z ≤ y → y < 2 ^ n * z →
      |psi0 q v y - y / (Nat.totient q : ℝ)| ≤
        C * y / Real.log z ^ N + 2 * z * (Real.log (2 * z) + 1) := by
    intro n
    induction n with
    | zero =>
      intro y hy1 hy2
      rw [pow_zero, one_mul] at hy2
      linarith
    | succ n ih =>
      intro y hy1 hy2
      by_cases hy : y < 2 * z
      · have h0 := psi0_nonneg q v y
        have h1 := psi0_le q v y (by linarith)
        have h2 : y * Real.log y ≤ 2 * z * Real.log (2 * z) :=
          mul_le_mul hy.le (Real.log_le_log (by linarith) hy.le)
            (Real.log_nonneg (by linarith)) (by linarith)
        have h3 : 0 ≤ y / (Nat.totient q : ℝ) := div_nonneg (by linarith) (by linarith)
        have h4 : y / (Nat.totient q : ℝ) ≤ y := div_le_self (by linarith) hφ
        have h5 : 0 ≤ C * y / Real.log z ^ N := div_nonneg (mul_nonneg hC (by linarith)) hLN.le
        rw [abs_le]
        constructor <;> nlinarith
      · push_neg at hy
        have hy2' : y / 2 < 2 ^ n * z := by
          rw [pow_succ] at hy2; linarith
        have ih' := ih (y / 2) (by linarith) hy2'
        have hsplit := psi0_split q v y (by linarith)
        have hX2 : 2 ≤ y / 2 := by linarith
        have hlog : Real.log z ≤ Real.log (y / 2) := Real.log_le_log (by linarith) (by linarith)
        have hpow : Real.log z ^ N ≤ Real.log (y / 2) ^ N :=
          Real.rpow_le_rpow hlz.le hlog hN.le
        have hsw := hC0 (y / 2) hX2 q v hq (hqz.trans hpow) hv hcop
        rw [Finset.sum_filter] at hsw
        have hpos' : 0 < Real.log (y / 2) ^ N := lt_of_lt_of_le hLN hpow
        have hsw' : C0 * (y / 2) / Real.log (y / 2) ^ N ≤ C * (y / 2) / Real.log z ^ N := by
          calc C0 * (y / 2) / Real.log (y / 2) ^ N ≤ C * (y / 2) / Real.log (y / 2) ^ N := by
                apply div_le_div_of_nonneg_right _ hpos'.le
                exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
            _ ≤ C * (y / 2) / Real.log z ^ N :=
                div_le_div_of_nonneg_left (mul_nonneg hC (by linarith)) hLN hpow
        rw [hsplit]
        have e1 : psi0 q v (y / 2) + (∑ m ∈ win (y / 2), if m % q = v then vM m else 0) -
            y / (Nat.totient q : ℝ) =
            (psi0 q v (y / 2) - y / 2 / (Nat.totient q : ℝ)) +
              ((∑ m ∈ win (y / 2), if m % q = v then vM m else 0) -
                y / 2 / (Nat.totient q : ℝ)) := by ring
        rw [e1]
        calc _ ≤ |psi0 q v (y / 2) - y / 2 / (Nat.totient q : ℝ)| +
              |(∑ m ∈ win (y / 2), if m % q = v then vM m else 0) -
                y / 2 / (Nat.totient q : ℝ)| := abs_add_le _ _
          _ ≤ (C * (y / 2) / Real.log z ^ N + 2 * z * (Real.log (2 * z) + 1)) +
              C * (y / 2) / Real.log z ^ N := add_le_add ih' (hsw.trans hsw')
          _ = C * y / Real.log z ^ N + 2 * z * (Real.log (2 * z) + 1) := by ring
  intro y hy
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (y / z) (by norm_num : (1 : ℝ) < 2)
  refine key n y hy ?_
  rwa [div_lt_iff₀ (by linarith)] at hn

/-! ### Residue classes under `n ↦ Wn + c` -/

theorem class_image (W q₀ c u A Y : ℕ) (hW : 0 < W) (hu : u < q₀) :
    (Finset.Ioc (W * A + c) (W * Y + c)).filter
        (fun m => m % (W * q₀) = (W * u + c) % (W * q₀)) =
      ((Finset.Ioc A Y).filter (fun n => n % q₀ = u)).image (fun n => W * n + c) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have hcm : c ≤ m := by omega
    have hmod : m ≡ W * u + c [MOD W * q₀] := h3
    have hmodW : m ≡ W * u + c [MOD W] := Nat.ModEq.of_mul_right q₀ hmod
    have hWu : W * u + c ≡ c [MOD W] := by
      unfold Nat.ModEq
      rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
    have hmc : c ≡ m [MOD W] := (hmodW.trans hWu).symm
    obtain ⟨n, hn⟩ : W ∣ m - c := (Nat.modEq_iff_dvd' hcm).1 hmc
    have hm : m = W * n + c := by omega
    subst hm
    refine ⟨n, ⟨⟨?_, ?_⟩, ?_⟩, rfl⟩
    · by_contra h
      push_neg at h
      have := Nat.mul_le_mul_left W h
      omega
    · by_contra h
      push_neg at h
      have := Nat.mul_lt_mul_of_pos_left h hW
      omega
    · have h4 : W * n ≡ W * u [MOD W * q₀] := Nat.ModEq.add_right_cancel' c hmod
      have h5 : n ≡ u [MOD q₀] := Nat.ModEq.mul_left_cancel' hW.ne' h4
      unfold Nat.ModEq at h5
      rw [Nat.mod_eq_of_lt hu] at h5
      exact h5
  · rintro ⟨n, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have := Nat.mul_lt_mul_of_pos_left h1 hW
      omega
    · have := Nat.mul_le_mul_left W h2
      omega
    · have h4 : n ≡ u [MOD q₀] := by
        unfold Nat.ModEq
        rw [Nat.mod_eq_of_lt hu]
        exact h3
      exact (Nat.ModEq.mul_left' W h4).add_right c

theorem class_sum (g : ℕ → ℝ) (W q₀ c u A Y : ℕ) (hW : 0 < W) (hu : u < q₀) :
    ∑ n ∈ Finset.Ioc A Y, (if n % q₀ = u then g (W * n + c) else 0) =
      ∑ m ∈ Finset.Ioc (W * A + c) (W * Y + c),
        (if m % (W * q₀) = (W * u + c) % (W * q₀) then g m else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter, class_image W q₀ c u A Y hW hu,
    Finset.sum_image]
  intro n₁ _ n₂ _ h
  have : W * n₁ = W * n₂ := by simpa using h
  exact Nat.eq_of_mul_eq_mul_left hW this

/-- `ψ` over `(T₀, T₁]` as a difference. -/
theorem psi0_diff (M v T₀ T₁ : ℕ) (h : T₀ ≤ T₁) :
    ∑ m ∈ Finset.Ioc T₀ T₁, (if m % M = v then vM m else 0) =
      psi0 M v (T₁ : ℝ) - psi0 M v (T₀ : ℝ) := by
  unfold psi0
  rw [Nat.floor_natCast, Nat.floor_natCast,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le T₀) h]
  ring

/-- `Λ - Λ_prime` summed over `(T₀, T₁] ⊆ [1, T]` is at most `√T log₂T log T`. -/
theorem ppow_diff_le (s : Finset ℕ) (T : ℕ) (hs : ∀ m ∈ s, 1 ≤ m ∧ m ≤ T) (P : ℕ → Prop)
    [DecidablePred P] :
    ∑ m ∈ s, (if P m then vM m - HL2a.vMp m else 0) ≤
      ((Nat.sqrt T * Nat.log 2 T : ℕ) : ℝ) * Real.log T := by
  classical
  set PP := (Finset.Icc 1 T).filter (fun m => vM m ≠ 0 ∧ ¬ m.Prime) with hPP
  have hdiff : ∀ m, vM m - HL2a.vMp m = if m.Prime then 0 else vM m := by
    intro m; unfold HL2a.vMp; split_ifs <;> ring
  have hle : ∀ m ∈ s, (if P m then vM m - HL2a.vMp m else 0) ≤
      (if m ∈ PP then Real.log T else 0) := by
    intro m hm
    obtain ⟨h1, h2⟩ := hs m hm
    have hlog : vM m ≤ Real.log T :=
      ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h2))
    have hv0 : 0 ≤ vM m := ArithmeticFunction.vonMangoldt_nonneg
    have hlT : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast (le_trans h1 h2))
    rw [hdiff]
    by_cases hmP : m ∈ PP
    · rw [if_pos hmP]; split_ifs <;> linarith
    · rw [if_neg hmP]
      have : ¬ (vM m ≠ 0 ∧ ¬ m.Prime) := fun h =>
        hmP (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, h⟩)
      by_cases hp : m.Prime
      · simp [hp]
      · have hv : vM m = 0 := by by_contra hne; exact this ⟨hne, hp⟩
        simp [hp, hv]
  have hsub : ∑ m ∈ s, (if m ∈ PP then Real.log T else 0) ≤
      ∑ m ∈ PP, Real.log T := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => (Finset.mem_filter.1 hm).2) ?_
    intro m hm _
    have := (Finset.mem_filter.1 hm).1
    rw [Finset.mem_Icc] at this
    exact Real.log_nonneg (by exact_mod_cast (le_trans this.1 this.2))
  have hcard : PP.card ≤ Nat.sqrt T * Nat.log 2 T :=
    Tile.card_ppow_le T (Nat.log 2 T) fun j hj => Nat.le_log_of_pow_le (by norm_num) hj
  calc _ ≤ ∑ m ∈ s, (if m ∈ PP then Real.log T else 0) := sum_le_sum hle
    _ ≤ ∑ m ∈ PP, Real.log T := hsub
    _ = (PP.card : ℝ) * Real.log T := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.sqrt T * Nat.log 2 T : ℕ) : ℝ) * Real.log T := by
        by_cases hT : T = 0
        · subst hT; simp
        · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
            (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hT))

/-! ### The singular factor -/

/-- An affine map `u ↦ m u + c` with `(m, q) = 1` permutes the residues mod `q`. -/
theorem sum_affine (q m : ℕ) (hq : 0 < q) (hm : Nat.Coprime m q) (c : ℤ) (F : ℤ → ℂ)
    (hF : ∀ x, F (x + q) = F x) :
    ∑ u ∈ range q, F ((m : ℤ) * u + c) = ∑ v ∈ range q, F v := by
  have hP : Function.Periodic F (q : ℤ) := hF
  have hmod : ∀ x : ℤ, F x = F (x % q) := by
    intro x
    have := (hP.int_mul (x / q)) (x % q)
    simp only [Int.cast_id] at this
    rw [Int.emod_add_ediv_mul] at this
    exact this
  set g : ℕ → ℕ := fun u => (((m : ℤ) * u + c) % q).toNat with hg
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hg0 : ∀ u, (((m : ℤ) * u + c) % q) = (g u : ℤ) := by
    intro u
    rw [hg]
    exact (Int.toNat_of_nonneg (Int.emod_nonneg _ hqz.ne')).symm
  have hgr : ∀ u, g u < q := by
    intro u
    have h1 := Int.emod_lt_of_pos ((m : ℤ) * u + c) hqz
    rw [hg0] at h1
    exact_mod_cast h1
  have hinj : Set.InjOn g (range q) := by
    intro u₁ hu₁ u₂ hu₂ h
    have hu₁' := mem_range.1 hu₁
    have hu₂' := mem_range.1 hu₂
    have h1 : (((m : ℤ) * u₁ + c) % q) = (((m : ℤ) * u₂ + c) % q) := by
      rw [hg0, hg0]; exact_mod_cast h
    have h2 : (q : ℤ) ∣ ((m : ℤ) * u₂ + c) - ((m : ℤ) * u₁ + c) := Int.ModEq.dvd h1
    have h3 : (q : ℤ) ∣ (m : ℤ) * ((u₂ : ℤ) - u₁) := by
      rw [show (m : ℤ) * ((u₂ : ℤ) - u₁) = ((m : ℤ) * u₂ + c) - ((m : ℤ) * u₁ + c) by ring]
      exact h2
    have hcop : IsCoprime (q : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.2 hm.symm
    have h4 : (q : ℤ) ∣ (u₂ : ℤ) - u₁ := hcop.dvd_of_dvd_mul_left h3
    have h5 : |(u₂ : ℤ) - u₁| < q := by
      rw [abs_lt]; constructor <;> omega
    have h6 := Int.eq_zero_of_abs_lt_dvd h4 h5
    omega
  have himg : (range q).image g = range q := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro v hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hv
      exact mem_range.2 (hgr u)
    · rw [Finset.card_image_of_injOn hinj]
  calc ∑ u ∈ range q, F ((m : ℤ) * u + c) = ∑ u ∈ range q, F (g u : ℤ) := by
        refine sum_congr rfl fun u _ => ?_
        rw [hmod, hg0]
    _ = ∑ v ∈ (range q).image g, F (v : ℤ) := (Finset.sum_image (f := fun v : ℕ => F (v : ℤ)) hinj).symm
    _ = ∑ v ∈ range q, F v := by rw [himg]

theorem gcd_add_mul_self' (x k : ℤ) (q : ℕ) : Int.gcd (x + q * k) q = Int.gcd x q :=
  Int.gcd_add_mul_left_left (q : ℤ) x k

theorem int_gcd_nat (m n : ℕ) : Int.gcd (m : ℤ) (n : ℤ) = Nat.gcd m n :=
  Int.gcd_natCast_natCast m n

/-- `distZ (a/q) ≥ 1/q` for `q ∤ a`. -/
theorem distZ_frac_ge (a q : ℕ) (hq : 0 < q) (ha : ¬ q ∣ a) :
    1 / (q : ℝ) ≤ distZ ((a : ℝ) / q) := by
  unfold distZ
  set j := round ((a : ℝ) / q)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hne : (a : ℤ) - j * q ≠ 0 := by
    intro h
    apply ha
    have : (a : ℤ) = j * q := by linarith
    have h2 : (q : ℤ) ∣ (a : ℤ) := ⟨j, by rw [this]; ring⟩
    exact_mod_cast h2
  have h1 : (1 : ℝ) ≤ |((((a : ℤ) - j * q : ℤ)) : ℝ)| := by
    have : (1 : ℤ) ≤ |(a : ℤ) - j * q| := Int.one_le_abs hne
    exact_mod_cast this
  have h2 : (a : ℝ) / q - j = (((a : ℤ) - j * q : ℤ) : ℝ) / q := by
    push_cast; field_simp
  rw [h2, abs_div, abs_of_pos hqR]
  exact div_le_div_of_nonneg_right h1 hqR.le

/-- `e(x) = 1` forces `‖e x - 1‖ = 0`; for `x = a/p` with `p ∤ a` it is `≠ 1`. -/
theorem e_frac_ne_one (a p : ℕ) (hp : 0 < p) (ha : ¬ p ∣ a) : e (-((a : ℝ) / p)) ≠ 1 := by
  intro h
  have h1 := DigitSums.H4P.HL.C.norm_e_sub_one_ge (-((a : ℝ) / p))
  rw [h, sub_self, norm_zero, R13Major.distZ_neg] at h1
  have h2 := distZ_frac_ge a p hp ha
  have h3 : (0 : ℝ) < 1 / p := by positivity
  linarith

/-- **The singular factor.** For `q₀ > 1`, `(a, q₀) = 1`, `(c, W) = 1`:
`‖(φ(W)/φ(Wq₀)) ∑_{u<q₀, (Wu+c, q₀)=1} e(-ua/q₀)‖ ≤ gB W q₀`. -/
theorem singular_le (W q₀ c a : ℕ) (hW : 0 < W) (hq : 1 < q₀) (hcop : Nat.Coprime a q₀)
    (hcW : Nat.Coprime c W) :
    ‖(((Nat.totient W : ℝ) / (Nat.totient (W * q₀) : ℝ) : ℝ) : ℂ) *
        ∑ u ∈ range q₀, (if Nat.Coprime (W * u + c) q₀ then e (-((u : ℝ) * a / q₀)) else 0)‖ ≤
      R13Major.gB W q₀ := by
  classical
  have hq0 : 0 < q₀ := by omega
  have hqR : (0 : ℝ) < q₀ := by exact_mod_cast hq0
  by_cases hqW : Nat.Coprime q₀ W
  · -- Ramanujan sum
    have hWq : Nat.Coprime W q₀ := hqW.symm
    obtain ⟨Wb, hWb⟩ : ∃ Wb : ℤ, (q₀ : ℤ) ∣ (W : ℤ) * Wb - 1 := by
      refine ⟨Nat.gcdA W q₀, ⟨-Nat.gcdB W q₀, ?_⟩⟩
      have h := Nat.gcd_eq_gcd_ab W q₀
      rw [hWq] at h
      push_cast at h
      linarith
    obtain ⟨kq, hkq⟩ := hWb
    set t : ℤ := -(Wb * a) with ht
    have hgt : Int.gcd t q₀ = 1 := by
      have h1 : IsCoprime Wb (q₀ : ℤ) := ⟨W, -kq, by linear_combination hkq⟩
      have h2 : IsCoprime (a : ℤ) (q₀ : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
      have h3 : IsCoprime t (q₀ : ℤ) := by rw [ht]; exact (h1.mul_left h2).neg_left
      exact Int.isCoprime_iff_gcd_eq_one.1 h3
    -- `F(x) = 1[(x,q₀)=1] e(t (x - c)/q₀)`
    set F : ℤ → ℂ := fun x => if Int.gcd x q₀ = 1 then e (((x - c : ℤ) : ℝ) * t / q₀) else 0
      with hF
    have hFper : ∀ x, F (x + q₀) = F x := by
      intro x
      simp only [hF]
      have hg : Int.gcd (x + q₀) q₀ = Int.gcd x q₀ := by
        have := gcd_add_mul_self' x 1 q₀; rwa [mul_one] at this
      rw [hg]
      split_ifs
      · have : (((x + q₀ - c : ℤ) : ℝ) * t / q₀) = (((x - c : ℤ) : ℝ) * t / q₀) + ((t : ℤ) : ℝ) := by
          push_cast; field_simp; ring
        rw [this, e_add', e_int_mul, mul_one]
      · rfl
    have hFu : ∀ u : ℕ, F ((W : ℤ) * u + c) =
        if Nat.Coprime (W * u + c) q₀ then e (-((u : ℝ) * a / q₀)) else 0 := by
      intro u
      simp only [hF]
      have hg : Int.gcd ((W : ℤ) * u + c) q₀ = Nat.gcd (W * u + c) q₀ := by
        have := int_gcd_nat (W * u + c) q₀; push_cast at this; exact this
      rw [hg]
      by_cases hc : Nat.Coprime (W * u + c) q₀
      · have hc' : Nat.gcd (W * u + c) q₀ = 1 := hc
        rw [if_pos hc', if_pos hc]
        -- `(Wu)·t/q₀ = -u a (W Wb)/q₀ = -ua/q₀ - u a kq`
        have : ((((W : ℤ) * u + c - c : ℤ) : ℝ) * t / q₀) =
            -((u : ℝ) * a / q₀) + ((-(u * a * kq : ℤ) : ℤ) : ℝ) := by
          rw [ht]
          have hk : (W : ℝ) * Wb = 1 + q₀ * kq := by
            have := congrArg (fun z : ℤ => (z : ℝ)) hkq
            push_cast at this; linarith
          push_cast
          field_simp
          linear_combination (-(u : ℝ) * a) * hk
        rw [this, e_add', e_int_mul, mul_one]
      · have hc' : ¬ Nat.gcd (W * u + c) q₀ = 1 := hc
        rw [if_neg hc', if_neg hc]
    have hsum : ∑ u ∈ range q₀, (if Nat.Coprime (W * u + c) q₀ then e (-((u : ℝ) * a / q₀)) else 0)
        = e (-(((c : ℤ) : ℝ) * t / q₀)) *
          ∑ v ∈ (range q₀).filter (fun v => Nat.Coprime v q₀), e ((v : ℝ) * t / q₀) := by
      have hFu' := sum_congr (rfl : range q₀ = range q₀) fun u (_ : u ∈ range q₀) => hFu u
      rw [← hFu', sum_affine q₀ W hq0 hWq (c : ℤ) F hFper, Finset.sum_filter, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      simp only [hF]
      rw [int_gcd_nat v q₀]
      by_cases hc : Nat.Coprime v q₀
      · have hc' : Nat.gcd v q₀ = 1 := hc
        rw [if_pos hc', if_pos hc, ← e_add']
        congr 1; push_cast; ring
      · have hc' : ¬ Nat.gcd v q₀ = 1 := hc
        rw [if_neg hc', if_neg hc, mul_zero]
    rw [hsum, R13Major.ramanujan_coprime q₀ hq0 t hgt, norm_mul, norm_mul, norm_e, one_mul]
    have htot : (Nat.totient (W * q₀) : ℝ) = Nat.totient W * Nat.totient q₀ := by
      rw [Nat.totient_mul hWq]; push_cast; ring
    have hφW : (0 : ℝ) < Nat.totient W := by exact_mod_cast Nat.totient_pos.2 hW
    have hφq : (0 : ℝ) < Nat.totient q₀ := by exact_mod_cast Nat.totient_pos.2 hq0
    unfold R13Major.gB
    rw [if_pos ⟨hqW, hq⟩, Complex.norm_real, Real.norm_eq_abs, htot]
    have hμ : ‖((ArithmeticFunction.moebius q₀ : ℤ) : ℂ)‖ =
        ((ArithmeticFunction.moebius q₀ : ℝ)) ^ 2 := by
      rw [Complex.norm_intCast]
      rcases ArithmeticFunction.moebius_eq_or q₀ with h | h | h <;> rw [h] <;> norm_num
    rw [hμ, abs_of_nonneg (by positivity)]
    apply le_of_eq
    field_simp
  · -- the sum vanishes
    obtain ⟨p, hp, hpq, hpW⟩ := Nat.Prime.not_coprime_iff_dvd.1 hqW
    set S := ∑ u ∈ range q₀, (if Nat.Coprime (W * u + c) q₀ then e (-((u : ℝ) * a / q₀)) else 0)
      with hS
    obtain ⟨t, ht⟩ := hpq
    obtain ⟨Wp, hWp⟩ := hpW
    set G : ℤ → ℂ := fun x => if Int.gcd ((W : ℤ) * x + c) q₀ = 1 then
      e (-((x : ℝ) * a / q₀)) else 0 with hG
    have hGper : ∀ x, G (x + q₀) = G x := by
      intro x
      simp only [hG]
      have hg : Int.gcd ((W : ℤ) * (x + q₀) + c) q₀ = Int.gcd ((W : ℤ) * x + c) q₀ := by
        rw [show (W : ℤ) * (x + q₀) + c = ((W : ℤ) * x + c) + q₀ * W by ring]
        exact gcd_add_mul_self' _ _ _
      rw [hg]
      split_ifs
      · have : -((((x + q₀ : ℤ)) : ℝ) * a / q₀) = -((x : ℝ) * a / q₀) + ((-(a : ℤ) : ℤ) : ℝ) := by
          push_cast; field_simp; ring
        rw [this, e_add', e_int_mul, mul_one]
      · rfl
    have hGu : ∀ u : ℕ, G (1 * u + 0) =
        if Nat.Coprime (W * u + c) q₀ then e (-((u : ℝ) * a / q₀)) else 0 := by
      intro u
      simp only [hG, one_mul, add_zero, Int.cast_natCast]
      have hg : Int.gcd ((W : ℤ) * u + c) q₀ = Nat.gcd (W * u + c) q₀ := by
        have := int_gcd_nat (W * u + c) q₀; push_cast at this; exact this
      rw [hg]
    have hS1 : S = ∑ u ∈ range q₀, G (1 * u + 0) := by
      rw [hS]; exact sum_congr rfl fun u _ => (hGu u).symm
    have hS2 : ∑ u ∈ range q₀, G (1 * u + 0) = ∑ v ∈ range q₀, G v :=
      sum_affine q₀ 1 hq0 (Nat.coprime_one_left q₀) 0 G hGper
    have hS3 : ∑ u ∈ range q₀, G (1 * u + (t : ℤ)) = ∑ v ∈ range q₀, G v :=
      sum_affine q₀ 1 hq0 (Nat.coprime_one_left q₀) t G hGper
    have hshift : ∀ u : ℕ, G (1 * u + (t : ℤ)) = e (-((a : ℝ) / p)) * G (1 * u + 0) := by
      intro u
      simp only [hG, one_mul, add_zero]
      have hg : Int.gcd ((W : ℤ) * (u + t) + c) q₀ = Int.gcd ((W : ℤ) * u + c) q₀ := by
        rw [show (W : ℤ) * (u + t) + c = ((W : ℤ) * u + c) + q₀ * Wp by
          rw [ht, hWp]; push_cast; ring]
        exact gcd_add_mul_self' _ _ _
      rw [hg]
      split_ifs
      · rw [← e_add']
        congr 1
        have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have htR : (t : ℝ) ≠ 0 := by
          have : t ≠ 0 := by rintro rfl; omega
          exact_mod_cast this
        rw [ht]; push_cast; field_simp; ring
      · rw [mul_zero]
    have hpa : ¬ p ∣ a := by
      intro hpa
      have := Nat.dvd_gcd hpa (show p ∣ q₀ from ⟨t, ht⟩)
      rw [hcop] at this
      exact hp.one_lt.ne' (Nat.dvd_one.1 this)
    have hne := e_frac_ne_one a p hp.pos hpa
    have hS0 : S = 0 := by
      have h1 : ∑ v ∈ range q₀, G v = e (-((a : ℝ) / p)) * ∑ v ∈ range q₀, G v := by
        calc ∑ v ∈ range q₀, G v = ∑ u ∈ range q₀, G (1 * u + (t : ℤ)) := hS3.symm
          _ = ∑ u ∈ range q₀, e (-((a : ℝ) / p)) * G (1 * u + 0) :=
              sum_congr rfl fun u _ => hshift u
          _ = e (-((a : ℝ) / p)) * ∑ u ∈ range q₀, G (1 * u + 0) := (mul_sum _ _ _).symm
          _ = e (-((a : ℝ) / p)) * ∑ v ∈ range q₀, G v := by rw [hS2]
      have h2 : (1 - e (-((a : ℝ) / p))) * ∑ v ∈ range q₀, G v = 0 := by
        rw [sub_mul, one_mul, ← h1, sub_self]
      rcases mul_eq_zero.1 h2 with h | h
      · exact absurd (sub_eq_zero.1 h).symm hne
      · rw [hS1, hS2]; exact h
    rw [hS0, mul_zero, norm_zero]
    unfold R13Major.gB
    split_ifs
    · positivity
    · exact le_rfl

end H4P.HL.E.R13.SWArc
