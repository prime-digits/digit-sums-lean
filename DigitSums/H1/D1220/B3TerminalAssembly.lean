import DigitSums.H1.D1220.B3Terminal

/-!
# D1220 / (b3): `Node_Terminal ⇐ Node_TermEndpoint ∧ Node_TermSTail ∧ Node_PerCylinder`

Paper 1 v4.3, l.1858-1878 and l.1997-2000: split the weight at `s_u = S_0`, the combination
`T` into endpoint and interior cylinders; sum eq:per-cylinder with weights `|c_f|` over the
at most `b^{2l}` cells (`Σ_f |c_f| ≤ b^{2l} n^{c_T}` by eq:T-pointwise); `b^{2l} M_z ≤ b^2 N`,
`b^{2l} U_0Q_0 ≤ b^2 N^{1-ε/2}`; `B_F := 16(A + c_T + C_6 + C' + 1)`.
-/

namespace D1220.B3

open SpecB1B5
open scoped BigOperators Classical
open Finset

/-! ## Linearity in the weight and in the test function -/

theorem typeIDisc_alpha_add (G : ℕ → ℂ) (I : Finset ℕ) (U0 : ℕ) (α β : ℕ → ℂ) (q a : ℕ) :
    typeIDisc G I U0 (fun u => α u + β u) q a = typeIDisc G I U0 α q a + typeIDisc G I U0 β q a := by
  unfold typeIDisc
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => by ring

theorem typeISum_alpha_add_le (W : ℕ) (G : ℕ → ℂ) (I : Finset ℕ) (U0 Q0 : ℕ) (α β : ℕ → ℂ) :
    typeISum W G I U0 Q0 (fun u => α u + β u) ≤ typeISum W G I U0 Q0 α + typeISum W G I U0 Q0 β := by
  unfold typeISum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  simp only [typeIDisc_alpha_add]
  exact maxUnitNorm_add_le q _ _

theorem alpha_eq_low_add_high (b : ℕ) (S : ℝ) (α : ℕ → ℂ) :
    α = fun u => alphaLow b S α u + alphaHigh b S α u := by
  funext u; unfold alphaLow alphaHigh; split_ifs <;> simp

theorem norm_alphaLow_le {b : ℕ} {S : ℝ} {α : ℕ → ℂ} {C0 : ℕ} (hα : ∀ u, ‖α u‖ ≤ (tauK C0 u : ℝ))
    (u : ℕ) : ‖alphaLow b S α u‖ ≤ (tauK C0 u : ℝ) := by
  unfold alphaLow; split_ifs
  · exact hα u
  · simp

theorem typeISum_smul_le (W : ℕ) (c : ℂ) (G : ℕ → ℂ) (I : Finset ℕ) (U0 Q0 : ℕ) (α : ℕ → ℂ) :
    typeISum W (fun m => c * G m) I U0 Q0 α ≤ ‖c‖ * typeISum W G I U0 Q0 α := by
  unfold typeISum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  have e : (fun a => typeIDisc (fun m => c * G m) I U0 α q a) = fun a => c * typeIDisc G I U0 α q a := by
    funext a; simp only [typeIDisc_eq_kernel, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [e]
  exact maxUnitNorm_mul_le q c _

/-! ## List bookkeeping for terminal combinations -/

theorem list_sum_map_filter_add {β : Type*} (T : List β) (g : β → ℂ) (P : β → Prop)
    [DecidablePred P] :
    (T.map g).sum = ((T.filter (fun p => decide (P p))).map g).sum +
      ((T.filter (fun p => decide (¬ P p))).map g).sum := by
  induction T with
  | nil => simp
  | cons a T ih =>
    by_cases h : P a
    · simp [h, ih]; ring
    · simp [h, ih]; ring

theorem termEval_split (b n l : ℕ) (T : List (ℂ × TwCyl)) (P : TwCyl → Prop) [DecidablePred P]
    (m : ℕ) :
    termEval b n l T m = termEval b n l (T.filter (fun p => decide (P p.2))) m +
      termEval b n l (T.filter (fun p => decide (¬ P p.2))) m := by
  unfold termEval
  exact list_sum_map_filter_add T _ (fun p => P p.2)

theorem norm_eval_le_one (b n l : ℕ) (f : TwCyl) (m : ℕ) : ‖f.eval b n l m‖ ≤ 1 := by
  unfold TwCyl.eval
  split_ifs
  · rw [List.norm_prod]
    rw [List.map_map]
    refine le_of_eq (List.prod_eq_one fun x hx => ?_)
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact norm_ePhase _
  · simp

theorem eval_eq_zero_of {b n l : ℕ} {f : TwCyl} {m : ℕ}
    (h : ¬ (f.top = m / b ^ (n - l) ∧ f.rz = m % b ^ l)) : f.eval b n l m = 0 := by
  unfold TwCyl.eval
  rw [if_neg]
  rintro ⟨h1, h2, -⟩
  exact h ⟨h1.symm, h2.symm⟩

/-- eq:T-pointwise, pointwise form: `|T(m)| ≤ Σ_{f on the cell of m} |c_f|`. -/
theorem norm_termEval_le_cell (b n l : ℕ) (T : List (ℂ × TwCyl)) (m : ℕ) :
    ‖termEval b n l T m‖ ≤
      ((T.filter (fun p => decide (p.2.top = m / b ^ (n - l) ∧ p.2.rz = m % b ^ l))).map
        (fun p => ‖p.1‖)).sum := by
  unfold termEval
  induction T with
  | nil => simp
  | cons a T ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases h : a.2.top = m / b ^ (n - l) ∧ a.2.rz = m % b ^ l
    · rw [if_pos (by simpa using h)]
      simp only [List.map_cons, List.sum_cons]
      refine (norm_add_le _ _).trans (add_le_add ?_ ih)
      rw [norm_mul]
      calc ‖a.1‖ * ‖a.2.eval b n l m‖ ≤ ‖a.1‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_eval_le_one _ _ _ _ _) (norm_nonneg _)
        _ = ‖a.1‖ := mul_one _
    · rw [if_neg (by simpa using h), eval_eq_zero_of h, mul_zero, zero_add]
      exact ih

theorem termEval_pointwise {b r n l : ℕ} {K cT : ℝ} {T : List (ℂ × TwCyl)}
    (hT : TermWF b r n l K cT T) (m : ℕ) : ‖termEval b n l T m‖ ≤ (n : ℝ) ^ cT :=
  (norm_termEval_le_cell b n l T m).trans (hT.2 _ _)

theorem list_sum_eq_sum_keys {β ι : Type*} [DecidableEq ι] (T : List β) (g : β → ℝ) (key : β → ι)
    (K : Finset ι) (hK : ∀ p ∈ T, key p ∈ K) :
    (T.map g).sum = ∑ k ∈ K, ((T.filter (fun p => decide (key p = k))).map g).sum := by
  induction T with
  | nil => simp
  | cons a T ih =>
    have ha := hK a (by simp)
    have ih' := ih fun p hp => hK p (by simp [hp])
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    rw [ih']
    have e : ∀ k ∈ K, (((if decide (key a = k) = true then a :: T.filter (fun p => decide (key p = k))
        else T.filter (fun p => decide (key p = k))).map g).sum) =
        (if key a = k then g a else 0) + ((T.filter (fun p => decide (key p = k))).map g).sum := by
      intro k _
      by_cases h : key a = k
      · simp [h]
      · simp [h]
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp [ha]

/-- `Σ_f |c_f| ≤ b^{2l} n^{c_T}` (eq:T-pointwise summed over the `b^{2l}` cells). -/
theorem termMass_le {b r n l : ℕ} {K cT : ℝ} {T : List (ℂ × TwCyl)} (hT : TermWF b r n l K cT T) :
    (T.map (fun p => ‖p.1‖)).sum ≤ ((b ^ l : ℕ) : ℝ) * ((b ^ l : ℕ) : ℝ) * (n : ℝ) ^ cT := by
  rw [list_sum_eq_sum_keys T _ (fun p => (p.2.top, p.2.rz)) (range (b ^ l) ×ˢ range (b ^ l))
    (fun p hp => by
      have := (hT.1 p hp)
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨this.1, this.2.1⟩)]
  calc _ ≤ ∑ _k ∈ range (b ^ l) ×ˢ range (b ^ l), (n : ℝ) ^ cT := by
        refine Finset.sum_le_sum fun k _ => ?_
        have := hT.2 k.1 k.2
        convert this using 3
    _ = _ := by rw [Finset.sum_const, Finset.card_product, Finset.card_range]; push_cast; ring

/-- `typeISum(Σ_f c_f f) ≤ Σ_f |c_f| typeISum(f)`. -/
theorem typeISum_termEval_le (W b n l : ℕ) (T : List (ℂ × TwCyl)) (I : Finset ℕ) (U0 Q0 : ℕ)
    (α : ℕ → ℂ) :
    typeISum W (termEval b n l T) I U0 Q0 α ≤
      (T.map (fun p => ‖p.1‖ * typeISum W (p.2.eval b n l) I U0 Q0 α)).sum := by
  have h := typeISum_list_le W T (fun p m => p.1 * p.2.eval b n l m) I U0 Q0 α
  unfold termEval
  refine h.trans (List.sum_le_sum fun p _ => typeISum_smul_le W p.1 _ I U0 Q0 α)

/-! ## Asymptotics -/

theorem poly_mul_exp_sqrt_le (K A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ K * Real.exp (-Real.sqrt n / 16) ≤ C * (n : ℝ) ^ (-A) := by
  set k := ⌈2 * (K + A)⌉₊ with hk
  refine ⟨16 ^ k * k.factorial, by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set x := Real.sqrt n with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx1 : 1 ≤ x := by rw [hx]; exact Real.one_le_sqrt.mpr hn1
  have h1 : (n : ℝ) ^ (K + A) ≤ x ^ k := by
    have e : x ^ k = (n : ℝ) ^ ((k : ℝ) / 2) := by
      rw [hx, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; ring_nf
    rw [e]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    have := Nat.le_ceil (2 * (K + A)); rw [← hk] at this; linarith
  have h2 := Real.pow_div_factorial_le_exp (x := x / 16) (by positivity) k
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h3 : x ^ k * Real.exp (-x / 16) ≤ 16 ^ k * k.factorial := by
    rw [div_le_iff₀ hfac, div_pow] at h2
    have he : Real.exp (-x / 16) = (Real.exp (x / 16))⁻¹ := by rw [← Real.exp_neg]; ring_nf
    rw [he, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have : (16 : ℝ) ^ k > 0 := by positivity
    rw [div_le_iff₀ this] at h2
    nlinarith [Real.exp_pos (x / 16)]
  have e2 : (n : ℝ) ^ K = (n : ℝ) ^ (K + A) * (n : ℝ) ^ (-A) := by
    rw [← Real.rpow_add hn0]; ring_nf
  rw [e2]
  have hA0 : 0 ≤ (n : ℝ) ^ (-A) := by positivity
  calc (n : ℝ) ^ (K + A) * (n : ℝ) ^ (-A) * Real.exp (-x / 16)
      = ((n : ℝ) ^ (K + A) * Real.exp (-x / 16)) * (n : ℝ) ^ (-A) := by ring
    _ ≤ (x ^ k * Real.exp (-x / 16)) * (n : ℝ) ^ (-A) := by gcongr
    _ ≤ _ := by gcongr

theorem poly_mul_bpow_exp_sqrt_le (b : ℕ) (hb : 2 ≤ b) (K A ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ K * ((b : ℝ) ^ (-(ε / 2 * n)) * Real.exp (3 * Real.sqrt n)) ≤ C * (n : ℝ) ^ (-A) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  have hlog : 0 < Real.log b := Real.log_pos hb1
  set a := ε * Real.log b / 4 with ha
  have ha0 : 0 < a := by positivity
  obtain ⟨C', hC', h⟩ := poly_mul_bpow_le' b hb K (ε / 4) A (by positivity)
  refine ⟨Real.exp (9 / (4 * a)) * C', by positivity, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set x := Real.sqrt n with hx
  have hxx : x * x = n := Real.mul_self_sqrt hn0
  have hsq : 3 * x ≤ a * n + 9 / (4 * a) := by
    have : 0 ≤ (a * x - 3 / 2) ^ 2 / a := by positivity
    rw [← hxx]
    have e : (a * x - 3 / 2) ^ 2 / a = a * (x * x) - 3 * x + 9 / (4 * a) := by
      field_simp; ring
    linarith
  have hexp : Real.exp (3 * x) ≤ Real.exp (9 / (4 * a)) * (b : ℝ) ^ (ε / 4 * n) := by
    rw [Real.rpow_def_of_pos hb0, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : Real.log b * (ε / 4 * n) = a * n := by rw [ha]; ring
    linarith
  have hsplit : (b : ℝ) ^ (-(ε / 2 * n)) * (b : ℝ) ^ (ε / 4 * n) = (b : ℝ) ^ (-(ε / 4 * n)) := by
    rw [← Real.rpow_add hb0]; ring_nf
  have hK0 : 0 ≤ (n : ℝ) ^ K := by positivity
  have hb2 : 0 ≤ (b : ℝ) ^ (-(ε / 2 * n)) := by positivity
  calc (n : ℝ) ^ K * ((b : ℝ) ^ (-(ε / 2 * n)) * Real.exp (3 * x))
      ≤ (n : ℝ) ^ K * ((b : ℝ) ^ (-(ε / 2 * n)) *
          (Real.exp (9 / (4 * a)) * (b : ℝ) ^ (ε / 4 * n))) := by gcongr
    _ = Real.exp (9 / (4 * a)) * ((n : ℝ) ^ K * (b : ℝ) ^ (-(ε / 4 * n))) := by
        rw [← hsplit]; ring
    _ ≤ Real.exp (9 / (4 * a)) * (C' * (n : ℝ) ^ (-A)) :=
        mul_le_mul_of_nonneg_left (h n hn) (Real.exp_pos _).le
    _ = _ := by ring

/-! ## The assembly -/

theorem S0F_inv_le (BF : ℝ) (hBF : 0 < BF) (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ S0F BF n ∧ S0F BF n ^ (-(1 : ℝ) / 2) ≤ 2 * (n : ℝ) ^ (-(BF / 16)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hx : (1 : ℝ) ≤ (n : ℝ) ^ BF := Real.one_le_rpow hn1 hBF.le
  have hM1 : (1 : ℝ) ≤ MF BF n := by
    unfold MF; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
      intro h; rw [Nat.floor_eq_zero] at h; linarith)
  have hM2 : (n : ℝ) ^ BF / 2 ≤ MF BF n := by
    unfold MF
    have := Nat.lt_floor_add_one ((n : ℝ) ^ BF)
    have h3 : (1 : ℝ) ≤ (⌊(n : ℝ) ^ BF⌋₊ : ℝ) := by exact_mod_cast (show 1 ≤ ⌊(n : ℝ) ^ BF⌋₊ from
      Nat.one_le_iff_ne_zero.mpr (by intro h; rw [Nat.floor_eq_zero] at h; linarith))
    linarith
  have hM0 : 0 < MF BF n := by linarith
  refine ⟨Real.one_le_rpow hM1 (by norm_num), ?_⟩
  unfold S0F
  rw [← Real.rpow_mul hM0.le]
  have e : (1 : ℝ) / 8 * (-(1 : ℝ) / 2) = -(1 / 16) := by norm_num
  rw [e]
  calc MF BF n ^ (-(1 / 16 : ℝ)) ≤ ((n : ℝ) ^ BF / 2) ^ (-(1 / 16 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hM2 (by norm_num)
    _ = (n : ℝ) ^ (-(BF / 16)) * 2 ^ (1 / 16 : ℝ) := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hn0.le,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, inv_inv]
        ring_nf
    _ ≤ (n : ℝ) ^ (-(BF / 16)) * 2 := by
        gcongr
        calc (2 : ℝ) ^ (1 / 16 : ℝ) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
    _ = _ := by ring


theorem list_filter_sum_le {β : Type*} (T : List β) (g : β → ℝ) (hg : ∀ p, 0 ≤ g p)
    (P : β → Bool) : ((T.filter P).map g).sum ≤ (T.map g).sum := by
  induction T with
  | nil => simp
  | cons a T ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split_ifs
    · simp only [List.map_cons, List.sum_cons]; linarith
    · linarith [hg a]

theorem list_sum_le_mul {β : Type*} (T : List β) (c g : β → ℝ) (X : ℝ) (hc : ∀ p, 0 ≤ c p)
    (h : ∀ p ∈ T, g p ≤ X) : (T.map (fun p => c p * g p)).sum ≤ (T.map c).sum * X := by
  induction T with
  | nil => simp
  | cons a T ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih fun p hp => h p (by simp [hp])
    nlinarith [mul_le_mul_of_nonneg_left h1 (hc a)]

/-- `b^{2l} M_z ≤ b^2 N`. -/
theorem cells_mass_le {b : ℕ} (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 100) (n : ℕ) :
    ((b ^ collar b ε n : ℕ) : ℝ) * ((b ^ collar b ε n : ℕ) : ℝ) *
        ((b ^ (n - 2 * collar b ε n) : ℕ) : ℝ) ≤ (b : ℝ) ^ 2 * ((b ^ n : ℕ) : ℝ) := by
  have h := collar_le hb hε n
  have hl : 2 * collar b ε n ≤ n + 2 := by
    have : (2 * collar b ε n : ℝ) ≤ n + 2 := by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    exact_mod_cast this
  have : b ^ collar b ε n * b ^ collar b ε n * b ^ (n - 2 * collar b ε n) ≤ b ^ 2 * b ^ n := by
    rw [← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact_mod_cast this

/-- **`Node_Terminal` from its named pieces** (l.1858-2000). -/
theorem node_terminal_of_parts (b r C0 : ℕ) (hE : Node_TermEndpoint b r C0)
    (hS : Node_TermSTail b r C0) (hP : Node_PerCylinder b r C0) : Node_Terminal b r C0 := by
  intro hb hr hC0 ε A Kc cT hε hε1 hA
  obtain ⟨CE, hCE, hEb⟩ := hE hb hr hC0 ε A Kc cT hε hε1 hA
  obtain ⟨CS, C', hCS, hSb⟩ := hS hb hr hC0
  obtain ⟨C6, hP'⟩ := hP hb hr hC0 ε Kc hε hε1
  set BF : ℝ := 16 * (|A| + |cT| + |C6| + |C'| + 1) with hBF
  have hBF0 : 0 < BF := by positivity
  obtain ⟨CP, hCP, hPb⟩ := hP' BF hBF0
  obtain ⟨K1, hK1, hK1b⟩ := poly_mul_exp_sqrt_le cT A
  obtain ⟨K2, hK2, hK2b⟩ := poly_mul_bpow_exp_sqrt_le b hb cT A ε hε
  obtain ⟨K3, hK3, hK3b⟩ := poly_mul_bpow_le' b hb (C' + cT) ε A hε
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  refine ⟨CS * (2 + K3) + CE + CP * (b : ℝ) ^ 2 * (2 + K1 + K2), by positivity, ?_⟩
  intro n hn L R hL hLR hR U0 Q0 α hUQ hα T hT
  set l := collar b ε n with hl
  set N : ℝ := ((b ^ n : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnA : 0 ≤ (n : ℝ) ^ (-A) := by positivity
  set W := radNat (b * r)
  set I := Finset.Ico L R
  set S0 := S0F BF n
  obtain ⟨hS01, hS0inv⟩ := S0F_inv_le BF hBF0 n hn
  by_cases h0 : U0 = 0 ∨ Q0 = 0
  · rw [typeISum_eq_zero_of _ _ _ U0 Q0 α h0]; positivity
  push Not at h0
  have hN1 : (1 : ℝ) ≤ N := by simp only [hN]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hNle : N ^ (1 - ε) ≤ N := by
    calc N ^ (1 - ε) ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N := Real.rpow_one _
  have hU1 : (1 : ℝ) ≤ U0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0.1
  have hQ1 : (1 : ℝ) ≤ Q0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0.2
  have hUN : U0 ≤ b ^ n := by
    have : (U0 : ℝ) ≤ N := by nlinarith
    exact_mod_cast (show (U0 : ℝ) ≤ ((b ^ n : ℕ) : ℝ) from this)
  have hQN : Q0 ≤ b ^ n := by
    have : (Q0 : ℝ) ≤ N := by nlinarith
    exact_mod_cast (show (Q0 : ℝ) ≤ ((b ^ n : ℕ) : ℝ) from this)
  have hUQ' : (U0 : ℝ) * Q0 ≤ N * (b : ℝ) ^ (-(ε * n)) := by
    refine hUQ.trans (le_of_eq ?_)
    simp only [hN, Nat.cast_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le, ← Real.rpow_add hb0]
    ring_nf
  -- (1) split the weight
  have hsplit := typeISum_alpha_add_le W (termEval b n l T) I U0 Q0 (alphaLow b S0 α)
    (alphaHigh b S0 α)
  rw [← alpha_eq_low_add_high] at hsplit
  -- (2) the tail `s_u > S_0`
  have hhigh : typeISum W (termEval b n l T) I U0 Q0 (alphaHigh b S0 α) ≤
      CS * (2 + K3) * N * (n : ℝ) ^ (-A) := by
    have h := hSb n hn S0 ((n : ℝ) ^ cT) hS01 (by positivity) (termEval b n l T)
      (fun m _ _ => termEval_pointwise hT m) L R hL hLR hR U0 Q0 α hUN hQN hα
    refine h.trans ?_
    have e1 : (n : ℝ) ^ C' * (n : ℝ) ^ cT = (n : ℝ) ^ (C' + cT) := (Real.rpow_add hn0 _ _).symm
    have e2 : (n : ℝ) ^ (C' + cT) * (n : ℝ) ^ (-(BF / 16)) ≤ (n : ℝ) ^ (-A) := by
      rw [← Real.rpow_add hn0]
      apply Real.rpow_le_rpow_of_exponent_le hn1
      have := le_abs_self A; have := le_abs_self cT; have := le_abs_self C'
      have := abs_nonneg C6; rw [hBF]; linarith
    have e3 : (n : ℝ) ^ (C' + cT) * ((U0 : ℝ) * Q0) ≤ K3 * N * (n : ℝ) ^ (-A) := by
      calc (n : ℝ) ^ (C' + cT) * ((U0 : ℝ) * Q0) ≤ (n : ℝ) ^ (C' + cT) * (N * (b : ℝ) ^ (-(ε * n))) :=
            mul_le_mul_of_nonneg_left hUQ' (by positivity)
        _ = N * ((n : ℝ) ^ (C' + cT) * (b : ℝ) ^ (-(ε * n))) := by ring
        _ ≤ N * (K3 * (n : ℝ) ^ (-A)) := mul_le_mul_of_nonneg_left (hK3b n hn) hN0
        _ = _ := by ring
    have hpos : 0 ≤ (n : ℝ) ^ (C' + cT) := by positivity
    calc CS * (n : ℝ) ^ C' * (n : ℝ) ^ cT * (N * S0 ^ (-(1 : ℝ) / 2) + (U0 : ℝ) * Q0)
        = CS * (N * ((n : ℝ) ^ (C' + cT) * S0 ^ (-(1 : ℝ) / 2)) +
            (n : ℝ) ^ (C' + cT) * ((U0 : ℝ) * Q0)) := by rw [← e1]; ring
      _ ≤ CS * (N * ((n : ℝ) ^ (C' + cT) * (2 * (n : ℝ) ^ (-(BF / 16)))) +
            K3 * N * (n : ℝ) ^ (-A)) := by gcongr
      _ ≤ CS * (N * (2 * (n : ℝ) ^ (-A)) + K3 * N * (n : ℝ) ^ (-A)) := by
          have key : (n : ℝ) ^ (C' + cT) * (2 * (n : ℝ) ^ (-(BF / 16))) ≤ 2 * (n : ℝ) ^ (-A) := by
            rw [show (n : ℝ) ^ (C' + cT) * (2 * (n : ℝ) ^ (-(BF / 16))) =
              2 * ((n : ℝ) ^ (C' + cT) * (n : ℝ) ^ (-(BF / 16))) by ring]
            linarith
          have := mul_le_mul_of_nonneg_left key hN0
          nlinarith [hCS]
      _ = _ := by ring
  -- (3) the weight `s_u ≤ S_0`: endpoint and interior cylinders
  have hαL := norm_alphaLow_le (b := b) (S := S0) hα
  set Tint := T.filter (fun p => decide (p.2.Interior b n l L R))
  set Tend := T.filter (fun p => decide (¬ p.2.Interior b n l L R))
  have hlowsplit : typeISum W (termEval b n l T) I U0 Q0 (alphaLow b S0 α) ≤
      typeISum W (termEval b n l Tint) I U0 Q0 (alphaLow b S0 α) +
        typeISum W (termEval b n l Tend) I U0 Q0 (alphaLow b S0 α) := by
    rw [typeISum_congr W I U0 Q0 _ fun m _ => termEval_split b n l T
      (fun f => f.Interior b n l L R) m]
    exact typeISum_add_le W _ _ I U0 Q0 _
  have hend := hEb n hn L R hL hLR hR U0 Q0 (alphaLow b S0 α) hUQ hαL T hT
  set Mz : ℝ := ((b ^ (n - 2 * l) : ℕ) : ℝ) with hMz
  set PB : ℝ := CP * ((Mz + (U0 : ℝ) * Q0) * (n : ℝ) ^ (C6 - BF / 16) +
      Mz * Real.exp (-Real.sqrt n / 16) + (U0 : ℝ) * Q0 * Real.exp (3 * Real.sqrt n)) with hPB
  have hint : typeISum W (termEval b n l Tint) I U0 Q0 (alphaLow b S0 α) ≤
      (T.map (fun p => ‖p.1‖)).sum * PB := by
    refine (typeISum_termEval_le W b n l Tint I U0 Q0 _).trans ?_
    refine (list_sum_le_mul Tint (fun p => ‖p.1‖) _ PB (fun p => norm_nonneg _) fun p hp => ?_).trans ?_
    · rw [List.mem_filter] at hp
      exact hPb n hn L R hL hLR hR U0 Q0 α hUQ hα p.2 (hT.1 p hp.1) (by simpa using hp.2)
    · have hPB0 : 0 ≤ PB := by positivity
      exact mul_le_mul_of_nonneg_right (list_filter_sum_le T _ (fun p => norm_nonneg _) _) hPB0
  have hmass := termMass_le hT
  set B2 : ℝ := ((b ^ l : ℕ) : ℝ) * ((b ^ l : ℕ) : ℝ) with hB2
  have hB20 : 0 ≤ B2 := by positivity
  have hBM : B2 * Mz ≤ (b : ℝ) ^ 2 * N := cells_mass_le hb hε hε1 n
  have hBU : B2 * ((U0 : ℝ) * Q0) ≤ (b : ℝ) ^ 2 * N * (b : ℝ) ^ (-(ε / 2 * n)) := by
    have h := cells_level hb hε n l le_rfl
    rw [Real.rpow_two] at h
    calc B2 * ((U0 : ℝ) * Q0) ≤ B2 * N ^ (1 - ε) := mul_le_mul_of_nonneg_left hUQ hB20
      _ ≤ _ := h
  have hbe : (b : ℝ) ^ (-(ε / 2 * n)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hb1.le (by nlinarith [hn1])
  have hpw : (n : ℝ) ^ cT * (n : ℝ) ^ (C6 - BF / 16) ≤ (n : ℝ) ^ (-A) := by
    rw [← Real.rpow_add hn0]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    have := le_abs_self A; have := le_abs_self cT; have := le_abs_self C6
    have := abs_nonneg C'; rw [hBF]; linarith
  have hk1 := hK1b n hn
  have hk2 := hK2b n hn
  set p1 := (n : ℝ) ^ cT
  set e1 := Real.exp (-Real.sqrt n / 16)
  set e2 := Real.exp (3 * Real.sqrt n)
  set q := (n : ℝ) ^ (C6 - BF / 16)
  set ν := (n : ℝ) ^ (-A)
  set be := (b : ℝ) ^ (-(ε / 2 * n))
  have hp10 : 0 ≤ p1 := by positivity
  have he1 : 0 ≤ e1 := by positivity
  have he2 : 0 ≤ e2 := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hbe0 : 0 ≤ be := by positivity
  have hUQ0 : (0 : ℝ) ≤ (U0 : ℝ) * Q0 := by positivity
  have hMz0 : 0 ≤ Mz := by positivity
  have hb2 : (0 : ℝ) ≤ (b : ℝ) ^ 2 := by positivity
  have hterm : B2 * p1 * PB ≤ CP * (b : ℝ) ^ 2 * (2 + K1 + K2) * N * ν := by
    have t1 : p1 * q * (B2 * Mz + B2 * ((U0 : ℝ) * Q0)) ≤ ν * (2 * ((b : ℝ) ^ 2 * N)) := by
      have : B2 * Mz + B2 * ((U0 : ℝ) * Q0) ≤ 2 * ((b : ℝ) ^ 2 * N) := by
        have : (b : ℝ) ^ 2 * N * be ≤ (b : ℝ) ^ 2 * N := by
          calc (b : ℝ) ^ 2 * N * be ≤ (b : ℝ) ^ 2 * N * 1 :=
                mul_le_mul_of_nonneg_left hbe (by positivity)
            _ = _ := mul_one _
        linarith
      exact mul_le_mul hpw this (by positivity) (by positivity)
    have t2 : p1 * e1 * (B2 * Mz) ≤ K1 * ν * ((b : ℝ) ^ 2 * N) :=
      mul_le_mul hk1 hBM (by positivity) (by positivity)
    have t3 : p1 * e2 * (B2 * ((U0 : ℝ) * Q0)) ≤ K2 * ν * ((b : ℝ) ^ 2 * N) := by
      calc p1 * e2 * (B2 * ((U0 : ℝ) * Q0)) ≤ p1 * e2 * ((b : ℝ) ^ 2 * N * be) :=
            mul_le_mul_of_nonneg_left hBU (by positivity)
        _ = p1 * (be * e2) * ((b : ℝ) ^ 2 * N) := by ring
        _ ≤ K2 * ν * ((b : ℝ) ^ 2 * N) := mul_le_mul_of_nonneg_right hk2 (by positivity)
    have e : B2 * p1 * PB = CP * (p1 * q * (B2 * Mz + B2 * ((U0 : ℝ) * Q0)) +
        p1 * e1 * (B2 * Mz) + p1 * e2 * (B2 * ((U0 : ℝ) * Q0))) := by rw [hPB]; ring
    rw [e]
    have := add_le_add (add_le_add t1 t2) t3
    calc CP * (p1 * q * (B2 * Mz + B2 * ((U0 : ℝ) * Q0)) + p1 * e1 * (B2 * Mz) +
          p1 * e2 * (B2 * ((U0 : ℝ) * Q0)))
        ≤ CP * (ν * (2 * ((b : ℝ) ^ 2 * N)) + K1 * ν * ((b : ℝ) ^ 2 * N) +
            K2 * ν * ((b : ℝ) ^ 2 * N)) := mul_le_mul_of_nonneg_left this hCP.le
      _ = _ := by ring
  have hPB0 : 0 ≤ PB := by positivity
  have hint' : typeISum W (termEval b n l Tint) I U0 Q0 (alphaLow b S0 α) ≤
      CP * (b : ℝ) ^ 2 * (2 + K1 + K2) * N * ν :=
    hint.trans ((mul_le_mul_of_nonneg_right hmass hPB0).trans hterm)
  calc typeISum W (termEval b n l T) I U0 Q0 α
      ≤ _ := hsplit
    _ ≤ (CP * (b : ℝ) ^ 2 * (2 + K1 + K2) * N * ν + CE * N * ν) + CS * (2 + K3) * N * ν :=
        add_le_add (hlowsplit.trans (add_le_add hint' hend)) hhigh
    _ = _ := by ring

end D1220.B3
