import DigitSums.D5SmallFreqTP

/-!
# D3 Lemma `lem:products` and Proposition `prop:moments` (single index)

Paper: `papers/D3-pascal/primes_in_pascals_triangle.tex`, Section 3.1 (`lem:products`) and
Section 3.3 (`prop:moments`), for a weighted family with a single index `n` (weights `ω ≥ 0` on
`u + v = n`, seminorm `|F(n)|`); for such a family the functions `𝓡` of the paper are numbers.

* `lemma_products`: for a product `G` of `d ≥ 1` digit factors `g_j(u_i)`, `μ ≤ j < λ`,
  `|ω_n[G] - Σ_n E_n G| ≤ 2d (a*)^d Σ_n/(H+1) + 2d (a*)^d B`.
* `prop_moments`: with `Ξ = γ₁ Y(u₁) + γ₂ Y(u₂)`, `|γ_i| ≤ η`, and (M1)–(M3),
  `|ω_n[e(Ξ)] - Σ_n E_n e(Ξ(V,V'))| ≤ (4L^{-3} + 12K²Z^{2K}2^{-μ/4}) Σ_n + 12K²Z^{2K}B`.

One step differs from the paper: Stage 3 (the moment of order `2K` in the model) bounds
`E Y(V)^{2K}` by the exponential moment `Y^{2K} ≤ (2K)! t^{-2K} (e^{tY} + e^{-tY})`,
`E e^{tY} = cosh(t/2)^ℓ ≤ e^{t²ℓ/8}`, `t² = 8K/ℓ` (in place of Hoeffding's tail bound), which
gives `(2π)^{2K}/(2K)! · E Ξ'^{2K} ≤ 2 (2π²eℓη²/K)^K ≤ 2e^{-K} ≤ 2L^{-3}` under (M1) — the same
conclusion as the paper's Stage 3 (its intermediate inequality (eq:modelmoment) is not proved).
-/

namespace DigitSums.D5SmallFreq

open Finset Real DigitSums

/-! ## Digit factors on pairs -/

/-- The variable a factor acts on: `u₁` (`false`) or `u₂` (`true`). -/
def sel (t : Bool × ℕ) (u v : ℕ) : ℕ := if t.1 then v else u

noncomputable def gF (t : Bool × ℕ) (u v : ℕ) : ℝ := gR t.2 (sel t u v)
noncomputable def GF (H : ℕ) (a : ℤ → ℂ) (t : Bool × ℕ) (u v : ℕ) : ℂ := Gj H a t.2 (sel t u v)
noncomputable def βF (H : ℕ) (b : ℤ → ℂ) (t : Bool × ℕ) (u v : ℕ) : ℝ := βj H b t.2 (sel t u v)

/-- A product of digit factors. -/
noncomputable def gP (xs : List (Bool × ℕ)) (u v : ℕ) : ℂ := (xs.map fun t => (gF t u v : ℂ)).prod
noncomputable def GP (H : ℕ) (a : ℤ → ℂ) (xs : List (Bool × ℕ)) (u v : ℕ) : ℂ :=
  (xs.map fun t => GF H a t u v).prod
noncomputable def BP (H : ℕ) (b : ℤ → ℂ) (xs : List (Bool × ℕ)) (u v : ℕ) : ℝ :=
  (xs.map fun t => 1 / 2 + βF H b t u v).prod

/-- The majorant `E_d` of `|G - G°|`. -/
noncomputable def EP (H : ℕ) (b : ℤ → ℂ) : List (Bool × ℕ) → ℕ → ℕ → ℝ
  | [], _, _ => 0
  | t :: xs, u, v => βF H b t u v * BP H b xs u v + (1 / 2 + βF H b t u v) * EP H b xs u v

variable {H : ℕ} {a b : ℤ → ℂ}

theorem βF_nonneg (hV : VData H a b) (t : Bool × ℕ) (u v : ℕ) : 0 ≤ βF H b t u v :=
  βj_nonneg hV _ _

theorem βF_le_one (hV : VData H a b) (t : Bool × ℕ) (u v : ℕ) : βF H b t u v ≤ 1 :=
  βj_le_one hV _ _

theorem ofReal_list_prod {α : Type*} (f : α → ℝ) :
    ∀ xs : List α, (((xs.map f).prod : ℝ) : ℂ) = (xs.map (fun t => (f t : ℂ))).prod
  | [] => by simp
  | t :: xs => by simp [ofReal_list_prod f xs]

theorem BP_nonneg (hV : VData H a b) (xs : List (Bool × ℕ)) (u v : ℕ) : 0 ≤ BP H b xs u v := by
  unfold BP
  induction xs with
  | nil => simp
  | cons t xs ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_nonneg (by linarith [βF_nonneg hV t u v]) ih

theorem BP_le (hV : VData H a b) (xs : List (Bool × ℕ)) (u v : ℕ) :
    BP H b xs u v ≤ (3 / 2) ^ xs.length := by
  induction xs with
  | nil => simp [BP]
  | cons t xs ih =>
    have h0 := BP_nonneg hV xs u v
    have hb := βj_le_one hV t.2 (sel t u v)
    have hb0 := βj_nonneg hV t.2 (sel t u v)
    unfold BP at ih h0 ⊢
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    change (1 / 2 + βj H b t.2 (sel t u v)) * _ ≤ _
    rw [mul_comm ((3 / 2 : ℝ) ^ xs.length)]
    exact mul_le_mul (by linarith) ih h0 (by norm_num)

theorem norm_gP_le (hV : VData H a b) (xs : List (Bool × ℕ)) (u v : ℕ) :
    ‖gP xs u v‖ ≤ BP H b xs u v := by
  induction xs with
  | nil => simp [gP, BP]
  | cons t xs ih =>
    unfold gP BP at *
    simp only [List.map_cons, List.prod_cons, norm_mul]
    have h1 : ‖(gF t u v : ℂ)‖ = 1 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_gR _ _
    rw [h1]
    have := βF_nonneg hV t u v
    exact mul_le_mul (by linarith) ih (norm_nonneg _) (by linarith)

theorem EP_nonneg (hV : VData H a b) : ∀ (xs : List (Bool × ℕ)) (u v : ℕ), 0 ≤ EP H b xs u v
  | [], _, _ => le_refl _
  | t :: xs, u, v => by
      have := βj_nonneg hV t.2 (sel t u v)
      have h1 := BP_nonneg hV xs u v
      have h2 := EP_nonneg hV xs u v
      simp only [EP]
      exact add_nonneg (mul_nonneg this h1) (mul_nonneg (by change 0 ≤ 1 / 2 + βj H b t.2 _; linarith) h2)

theorem norm_gP_sub_GP (hV : VData H a b) : ∀ (xs : List (Bool × ℕ)) (u v : ℕ),
    ‖gP xs u v - GP H a xs u v‖ ≤ EP H b xs u v
  | [], _, _ => by simp [gP, GP, EP]
  | t :: xs, u, v => by
      have ih := norm_gP_sub_GP hV xs u v
      have hg := norm_gP_le hV xs u v
      have h1 := gR_sub_Gj hV t.2 (sel t u v)
      have h2 := norm_Gj_le hV t.2 (sel t u v)
      have hb := βj_nonneg hV t.2 (sel t u v)
      have hb' : βF H b t u v = βj H b t.2 (sel t u v) := rfl
      simp only [gP, GP, EP, List.map_cons, List.prod_cons] at ih hg ⊢
      rw [hb']
      rw [show (gF t u v : ℂ) * (xs.map fun t => (gF t u v : ℂ)).prod -
          GF H a t u v * (xs.map fun t => GF H a t u v).prod =
          ((gF t u v : ℂ) - GF H a t u v) * (xs.map fun t => (gF t u v : ℂ)).prod +
          GF H a t u v * ((xs.map fun t => (gF t u v : ℂ)).prod -
            (xs.map fun t => GF H a t u v).prod) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul h1 hg (norm_nonneg _) hb)
        (mul_le_mul h2 ih (norm_nonneg _) (by linarith))

/-- Expectation of `E_d`: `E_n E_d(V, V') ≤ d (3/2)^d / (H+1)`. -/
theorem EnR_EP_le (hV : VData H a b) {lam n : ℕ} :
    ∀ xs : List (Bool × ℕ), (∀ t ∈ xs, t.2 + 1 ≤ lam ∧ H < 2 ^ (t.2 + 1)) →
      EnR lam n (EP H b xs) ≤ xs.length * (3 / 2) ^ xs.length / ((H : ℝ) + 1)
  | [], _ => by simp [EP, EnR]
  | t :: xs, hxs => by
      have ih := EnR_EP_le hV (n := n) xs fun t' ht' => hxs t' (List.mem_cons_of_mem _ ht')
      have ht := hxs t List.mem_cons_self
      have hβ : EnR lam n (βF H b t) = 1 / ((H : ℝ) + 1) := by
        unfold βF sel
        cases t.1
        · simp only [Bool.false_eq_true, if_false]; exact EnR_βj hV ht.1 ht.2
        · simp only [if_true]; rw [EnR_snd]; exact EnR_βj hV ht.1 ht.2
      have hpt : ∀ u v, EP H b (t :: xs) u v ≤
          (3 / 2) ^ xs.length * βF H b t u v + 3 / 2 * EP H b xs u v := by
        intro u v
        simp only [EP]
        have := BP_le hV xs u v
        have hb := βj_nonneg hV t.2 (sel t u v)
        have hb1 := βj_le_one hV t.2 (sel t u v)
        have he := EP_nonneg hV xs u v
        change βj H b t.2 _ * _ + (1 / 2 + βj H b t.2 _) * _ ≤ _ * βj H b t.2 _ + _
        nlinarith
      calc EnR lam n (EP H b (t :: xs))
          ≤ EnR lam n (fun u v => (3 / 2) ^ xs.length * βF H b t u v + 3 / 2 * EP H b xs u v) :=
            EnR_mono hpt
        _ = (3 / 2) ^ xs.length * EnR lam n (βF H b t) + 3 / 2 * EnR lam n (EP H b xs) := by
            rw [EnR_add, EnR_smul, EnR_smul]
        _ ≤ (3 / 2) ^ xs.length * (1 / ((H : ℝ) + 1)) +
              3 / 2 * (xs.length * (3 / 2) ^ xs.length / ((H : ℝ) + 1)) := by
            rw [hβ]; gcongr
        _ ≤ _ := by
            simp only [List.length_cons]
            push_cast
            have hp : (0 : ℝ) ≤ (3 / 2) ^ xs.length := by positivity
            have hH : (0 : ℝ) < (H : ℝ) + 1 := by positivity
            have e : (3 / 2 : ℝ) ^ xs.length * (1 / ((H : ℝ) + 1)) +
                3 / 2 * (xs.length * (3 / 2) ^ xs.length / ((H : ℝ) + 1)) =
                ((3 / 2) ^ xs.length * (1 + 3 / 2 * xs.length)) / ((H : ℝ) + 1) := by
              field_simp
            rw [e, pow_succ]
            apply div_le_div_of_nonneg_right _ hH.le
            nlinarith

/-! ## Trigonometric expansions of the products -/

theorem hasTP_listProd {lam : ℕ} {α : Type*} (r : ℕ) (F : α → ℕ → ℕ → ℂ) (M : α → ℝ) :
    ∀ xs : List α, (∀ t ∈ xs, HasTP lam r (F t) (M t)) →
      HasTP lam (xs.length * r) (fun u v => (xs.map (fun t => F t u v)).prod) (xs.map M).prod
  | [], _ => by simpa using HasTP.const lam 0 1
  | t :: xs, h => by
      have := (h t List.mem_cons_self).mul
        (hasTP_listProd r F M xs fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      exact this.mono (by ring_nf; omega) le_rfl

/-- The numerator bound of one digit factor, `μ ≤ j < λ`. -/
theorem numer_le {lam μ j H : ℕ} (hj : μ ≤ j) :
    H * 2 ^ (lam - (j + 1)) ≤ H * 2 ^ (lam - μ - 1) :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem hasTP_GF (hH : 1 ≤ H) (hV : VData H a b) {lam μ : ℕ} (t : Bool × ℕ)
    (ht : μ ≤ t.2 ∧ t.2 + 1 ≤ lam) :
    HasTP lam (H * 2 ^ (lam - μ - 1)) (GF H a t) (2 / π * (1 + Real.log H)) := by
  have := hasTP_digit (lam := lam) (j := t.2) (H := H) ht.2 t.1
    (fun h => if h = 0 then (0 : ℂ) else -a h)
  refine (this.mono (numer_le ht.1) (sum_norm_a_le hH hV)).congr fun u v => ?_
  simp only [GF, Gj, sel]

theorem hasTP_βF (hV : VData H a b) {lam μ : ℕ} (t : Bool × ℕ) (ht : μ ≤ t.2 ∧ t.2 + 1 ≤ lam) :
    HasTP lam (H * 2 ^ (lam - μ - 1)) (fun u v => (βF H b t u v : ℂ)) 1 := by
  have := hasTP_digit (lam := lam) (j := t.2) (H := H) ht.2 t.1 b
  refine (this.mono (numer_le ht.1) (sum_norm_b_le hV)).congr fun u v => ?_
  simp only [βF, sel, βj_cast hV]

theorem hasTP_BP (hV : VData H a b) {lam μ : ℕ} (xs : List (Bool × ℕ))
    (hxs : ∀ t ∈ xs, μ ≤ t.2 ∧ t.2 + 1 ≤ lam) :
    HasTP lam (xs.length * (H * 2 ^ (lam - μ - 1))) (fun u v => (BP H b xs u v : ℂ))
      ((3 / 2) ^ xs.length) := by
  have h := hasTP_listProd (lam := lam) (H * 2 ^ (lam - μ - 1))
    (fun t u v => (1 / 2 : ℂ) + (βF H b t u v : ℂ)) (fun _ => 3 / 2) xs (fun t ht => by
      have := (HasTP.const lam (H * 2 ^ (lam - μ - 1)) (1 / 2 : ℂ)).add (hasTP_βF hV t (hxs t ht))
      exact this.mono le_rfl (by norm_num))
  simp only [List.map_const', List.prod_replicate] at h
  refine h.congr fun u v => ?_
  unfold BP
  rw [ofReal_list_prod]
  congr 1
  apply List.map_congr_left
  intro t _
  push_cast; rfl

theorem hasTP_EP (hV : VData H a b) {lam μ : ℕ} :
    ∀ xs : List (Bool × ℕ), (∀ t ∈ xs, μ ≤ t.2 ∧ t.2 + 1 ≤ lam) →
      HasTP lam (xs.length * (H * 2 ^ (lam - μ - 1))) (fun u v => (EP H b xs u v : ℂ))
        (xs.length * (3 / 2) ^ xs.length)
  | [], _ => by simpa [EP] using HasTP.zero lam 0
  | t :: xs, hxs => by
      have ht := hxs t List.mem_cons_self
      have hrest : ∀ t' ∈ xs, μ ≤ t'.2 ∧ t'.2 + 1 ≤ lam := fun t' h => hxs t' (List.mem_cons_of_mem _ h)
      have h1 := (hasTP_βF hV t ht).mul (hasTP_BP hV xs hrest)
      have h2 := (((HasTP.const lam (H * 2 ^ (lam - μ - 1)) (1 / 2 : ℂ)).add
        (hasTP_βF hV t ht)).mul (hasTP_EP hV xs hrest))
      have h3 := h1.add (h2.mono le_rfl le_rfl)
      simp only [List.length_cons]
      refine (h3.mono (by ring_nf; omega) ?_).congr fun u v => ?_
      · have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
        rw [hn, pow_succ]; push_cast
        have : (0 : ℝ) ≤ (3 / 2) ^ xs.length := by positivity
        nlinarith
      · simp only [EP]; push_cast; ring

/-! ## Lemma `lem:products` -/

/-- `ω_n[f]` for real `f`. -/
noncomputable def OmR (ω : ℕ → ℝ) (n : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ u ∈ Icc 1 (n - 1), ω u * f u (n - u)

theorem Om_ofReal (ω : ℕ → ℝ) (n : ℕ) (f : ℕ → ℕ → ℝ) :
    Om ω n (fun u v => (f u v : ℂ)) = (OmR ω n f : ℂ) := by
  unfold Om OmR; push_cast; rfl

theorem norm_Om_le {ω : ℕ → ℝ} (hω : ∀ u, 0 ≤ ω u) (n : ℕ) (F : ℕ → ℕ → ℂ) :
    ‖Om ω n F‖ ≤ OmR ω n (fun u v => ‖F u v‖) := by
  unfold Om OmR
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun u _ => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hω u)]

theorem OmR_mono {ω : ℕ → ℝ} (hω : ∀ u, 0 ≤ ω u) (n : ℕ) {f g : ℕ → ℕ → ℝ}
    (h : ∀ u v, f u v ≤ g u v) : OmR ω n f ≤ OmR ω n g :=
  sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h _ _) (hω u)

theorem Sig_nonneg {ω : ℕ → ℝ} (hω : ∀ u, 0 ≤ ω u) (n : ℕ) : 0 ≤ Sig ω n :=
  sum_nonneg fun u _ => hω u

/-- For a real `f`, `ω_n[f] ≤ Σ_n E_n f + |Δ(f)|`. -/
theorem OmR_le (lam : ℕ) (ω : ℕ → ℝ) (n : ℕ) (f : ℕ → ℕ → ℝ) :
    OmR ω n f ≤ Sig ω n * EnR lam n f + ‖Dl lam ω n (fun u v => (f u v : ℂ))‖ := by
  have h : Dl lam ω n (fun u v => (f u v : ℂ)) = ((OmR ω n f - Sig ω n * EnR lam n f : ℝ) : ℂ) := by
    unfold Dl; rw [Om_ofReal, En_ofReal]; push_cast; ring
  rw [h, Complex.norm_real, Real.norm_eq_abs]
  linarith [le_abs_self (OmR ω n f - Sig ω n * EnR lam n f)]

/-- `a* = (2/π)(1 + ln H)`. -/
noncomputable def astar (H : ℕ) : ℝ := 2 / π * (1 + Real.log H)

/-- **Lemma `lem:products`** (D3 §3.1), for the family with a single index `n`: for a product
`G` of `d ≥ 1` digit factors `g_j(u_i)` with `μ ≤ j < λ`, if `a* ≥ 3/2` and `1 ≤ H ≤ 2^μ` and the
family has the transfer property with constant `B` for numerators up to `R ≥ d H 2^{λ-μ-1}`
(frequencies `≤ d H 2^{-μ-1}`), then `|ω_n[G] - Σ_n E_n G| ≤ 2d (a*)^d Σ_n/(H+1) + 2d (a*)^d B`.
For a single index the paper's function `𝓡_G` is the number `2d(a*)^d B`. -/
theorem lemma_products {lam μ R n : ℕ} {ω : ℕ → ℝ} {B : ℝ} (hω : ∀ u, 0 ≤ ω u)
    (hT : Transfer lam R n ω B) (hH : 1 ≤ H) (hHμ : H ≤ 2 ^ μ) (ha : 3 / 2 ≤ astar H)
    (xs : List (Bool × ℕ)) (hxs : ∀ t ∈ xs, μ ≤ t.2 ∧ t.2 + 1 ≤ lam) (hd : 1 ≤ xs.length)
    (hR : xs.length * (H * 2 ^ (lam - μ - 1)) ≤ R) :
    ‖Dl lam ω n (gP xs)‖ ≤ 2 * xs.length * astar H ^ xs.length * (Sig ω n / ((H : ℝ) + 1)) +
      2 * xs.length * astar H ^ xs.length * B := by
  obtain ⟨a, b, hV⟩ := exists_VData hH
  set d := xs.length with hd'
  have hB := hT.B_nonneg
  have hS := Sig_nonneg hω n
  have hxs' : ∀ t ∈ xs, t.2 + 1 ≤ lam ∧ H < 2 ^ (t.2 + 1) := by
    intro t ht
    refine ⟨(hxs t ht).2, lt_of_le_of_lt hHμ ?_⟩
    exact Nat.pow_lt_pow_right (by norm_num) (by have := (hxs t ht).1; omega)
  -- the trigonometric polynomial `G°`
  have hG : HasTP lam R (GP H a xs) (astar H ^ d) := by
    have := hasTP_listProd (lam := lam) (H * 2 ^ (lam - μ - 1)) (GF H a) (fun _ => astar H) xs
      (fun t ht => hasTP_GF hH hV t (hxs t ht))
    simp only [List.map_const', List.prod_replicate] at this
    exact (this.mono hR le_rfl).congr fun u v => rfl
  have hE : HasTP lam R (fun u v => (EP H b xs u v : ℂ)) (d * (3 / 2) ^ d) :=
    (hasTP_EP hV xs hxs).mono hR le_rfl
  have hEn := EnR_EP_le hV (n := n) xs hxs'
  have h1 := hT _ _ hG
  have h2 := hT _ _ hE
  -- split `G = G° + (G - G°)`
  have hsplit : Dl lam ω n (gP xs) = Dl lam ω n (GP H a xs) +
      Dl lam ω n (fun u v => gP xs u v - GP H a xs u v) := by
    rw [← Dl_add]; congr 1; funext u v; ring
  have h3 : ‖Dl lam ω n (fun u v => gP xs u v - GP H a xs u v)‖ ≤
      2 * Sig ω n * EnR lam n (EP H b xs) + ‖Dl lam ω n (fun u v => (EP H b xs u v : ℂ))‖ := by
    unfold Dl
    refine (norm_sub_le _ _).trans ?_
    have hA : ‖Om ω n (fun u v => gP xs u v - GP H a xs u v)‖ ≤ OmR ω n (EP H b xs) :=
      (norm_Om_le hω n _).trans (OmR_mono hω n fun u v => norm_gP_sub_GP hV xs u v)
    have hA' := OmR_le lam ω n (EP H b xs)
    have hC : ‖(Sig ω n : ℂ) * En lam n (fun u v => gP xs u v - GP H a xs u v)‖ ≤
        Sig ω n * EnR lam n (EP H b xs) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hS]
      exact mul_le_mul_of_nonneg_left ((norm_En_le _ _ _).trans
        (EnR_mono fun u v => norm_gP_sub_GP hV xs u v)) hS
    unfold Dl at hA'
    linarith
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpow : (3 / 2 : ℝ) ^ d ≤ astar H ^ d := pow_le_pow_left₀ (by norm_num) ha d
  have hapos : 0 ≤ astar H ^ d := by positivity
  have hH1 : (0 : ℝ) < (H : ℝ) + 1 := by positivity
  rw [hsplit]
  calc ‖Dl lam ω n (GP H a xs) + Dl lam ω n (fun u v => gP xs u v - GP H a xs u v)‖
      ≤ B * astar H ^ d + (2 * Sig ω n * (d * (3 / 2) ^ d / ((H : ℝ) + 1)) +
          B * (d * (3 / 2) ^ d)) := by
        refine (norm_add_le _ _).trans (add_le_add h1 (h3.trans (add_le_add ?_ h2)))
        exact mul_le_mul_of_nonneg_left hEn (by positivity)
    _ ≤ _ := by
        have e1 : 2 * Sig ω n * (d * (3 / 2) ^ d / ((H : ℝ) + 1)) =
            2 * d * (3 / 2) ^ d * (Sig ω n / ((H : ℝ) + 1)) := by ring
        rw [e1]
        have hq : 0 ≤ Sig ω n / ((H : ℝ) + 1) := by positivity
        have k1 : 2 * d * (3 / 2 : ℝ) ^ d * (Sig ω n / ((H : ℝ) + 1)) ≤
            2 * d * astar H ^ d * (Sig ω n / ((H : ℝ) + 1)) := by gcongr
        have k2 : B * astar H ^ d + B * (d * (3 / 2) ^ d) ≤ 2 * d * astar H ^ d * B := by
          have : astar H ^ d + d * (3 / 2) ^ d ≤ 2 * d * astar H ^ d := by nlinarith
          nlinarith
        linarith

/-! ## Proposition `prop:moments` -/

/-- `Y(u) = Σ_{j ∈ I} g_j(u)`, `I = [μ, λ)`. -/
noncomputable def Yf (μ lam u : ℕ) : ℝ := ∑ j ∈ Ico μ lam, gR j u

/-- `Ξ(u₁, u₂) = γ₁ Y(u₁) + γ₂ Y(u₂)`. -/
noncomputable def Xi (μ lam : ℕ) (γ₁ γ₂ : ℝ) (u v : ℕ) : ℝ := γ₁ * Yf μ lam u + γ₂ * Yf μ lam v

/-- The `2ℓ` digit factors. -/
def Tset (μ lam : ℕ) : Finset (Bool × ℕ) := (univ : Finset Bool) ×ˢ Ico μ lam

noncomputable def coef (γ₁ γ₂ : ℝ) (t : Bool × ℕ) : ℝ := if t.1 then γ₂ else γ₁

/-- `Z = 4π ℓ η a*`. -/
noncomputable def Zp (H lam μ : ℕ) (η : ℝ) : ℝ := 4 * π * (lam - μ : ℕ) * η * astar H

theorem Xi_eq (μ lam : ℕ) (γ₁ γ₂ : ℝ) (u v : ℕ) :
    Xi μ lam γ₁ γ₂ u v = ∑ t ∈ Tset μ lam, coef γ₁ γ₂ t * gF t u v := by
  unfold Xi Tset Yf
  rw [sum_product, Fintype.sum_bool]
  simp only [coef, gF, sel, if_true, Bool.false_eq_true, if_false, mul_sum]
  ring

theorem card_Tset (μ lam : ℕ) : (Tset μ lam).card = 2 * (lam - μ) := by
  simp [Tset, card_product]

/-- **Stage 2** of `prop:moments`: `|Δ(Ξ^k)| ≤ (2ℓη)^k · 2k (a*)^k (Σ_n/(H+1) + B)`. -/
theorem stage2 {lam μ R n k : ℕ} {ω : ℕ → ℝ} {B η γ₁ γ₂ : ℝ} (hω : ∀ u, 0 ≤ ω u)
    (hT : Transfer lam R n ω B) (hH : 1 ≤ H) (hHμ : H ≤ 2 ^ μ) (ha : 3 / 2 ≤ astar H)
    (hk : 1 ≤ k) (hR : k * (H * 2 ^ (lam - μ - 1)) ≤ R) (h1 : |γ₁| ≤ η) (h2 : |γ₂| ≤ η) :
    ‖Dl lam ω n (fun u v => ((Xi μ lam γ₁ γ₂ u v : ℝ) : ℂ) ^ k)‖ ≤
      (2 * (lam - μ : ℕ) * η) ^ k *
        (2 * k * astar H ^ k * (Sig ω n / ((H : ℝ) + 1)) + 2 * k * astar H ^ k * B) := by
  set P := Fintype.piFinset (fun _ : Fin k => Tset μ lam) with hP
  have hexp : ∀ u v, ((Xi μ lam γ₁ γ₂ u v : ℝ) : ℂ) ^ k =
      ∑ x ∈ P, ((∏ i, coef γ₁ γ₂ (x i) : ℝ) : ℂ) * gP (List.ofFn x) u v := by
    intro u v
    rw [Xi_eq, ← Fin.prod_const, Complex.ofReal_sum]
    rw [prod_univ_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [gP, List.map_ofFn, List.prod_ofFn]
    push_cast
    rw [← prod_mul_distrib]
    rfl
  have hfun : (fun u v => ((Xi μ lam γ₁ γ₂ u v : ℝ) : ℂ) ^ k) =
      fun u v => ∑ x ∈ P, ((∏ i, coef γ₁ γ₂ (x i) : ℝ) : ℂ) * gP (List.ofFn x) u v := by
    funext u v; exact hexp u v
  have hη : 0 ≤ η := (abs_nonneg _).trans h1
  rw [hfun, Dl_sum]
  simp_rw [Dl_smul]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ x ∈ P, ‖((∏ i, coef γ₁ γ₂ (x i) : ℝ) : ℂ) * Dl lam ω n (gP (List.ofFn x))‖ ≤
      η ^ k * (2 * k * astar H ^ k * (Sig ω n / ((H : ℝ) + 1)) + 2 * k * astar H ^ k * B) := by
    intro x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_prod]
    have hc : ∏ i, |coef γ₁ γ₂ (x i)| ≤ η ^ k := by
      calc ∏ i, |coef γ₁ γ₂ (x i)| ≤ ∏ _i : Fin k, η := by
            gcongr with i
            unfold coef; split_ifs <;> assumption
        _ = η ^ k := by simp
    have hxs : ∀ t ∈ List.ofFn x, μ ≤ t.2 ∧ t.2 + 1 ≤ lam := by
      intro t ht
      rw [List.mem_ofFn] at ht
      obtain ⟨i, rfl⟩ := ht
      have := Fintype.mem_piFinset.1 hx i
      simp only [Tset, mem_product, mem_univ, mem_Ico, true_and] at this
      omega
    have hl := lemma_products hω hT hH hHμ ha (List.ofFn x) hxs (by simp; omega)
      (by simpa using hR)
    rw [List.length_ofFn] at hl
    exact mul_le_mul hc hl (norm_nonneg _) (by positivity)
  refine (sum_le_sum hterm).trans (le_of_eq ?_)
  rw [sum_const, hP, Fintype.card_piFinset_const, card_Tset, nsmul_eq_mul, mul_pow]
  push_cast
  ring

/-- `E_n e^{s Y(V)} = cosh(s/2)^ℓ`. -/
theorem EnR_exp_Y (μ lam n : ℕ) (hml : μ ≤ lam) (s : ℝ) :
    EnR lam n (fun v _ => Real.exp (s * Yf μ lam v)) = Real.cosh (s / 2) ^ (lam - μ) := by
  unfold EnR Yf
  have hf : ∀ v, Real.exp (s * ∑ j ∈ Ico μ lam, gR j v) =
      ∏ j ∈ Ico μ lam, (fun (_ : ℕ) (b : ℕ) => Real.exp (s * ((b : ℝ) - 1 / 2))) j (bit v j) := by
    intro v; rw [mul_sum, Real.exp_sum]; rfl
  simp_rw [hf]
  have hb := sum_prod_bits (fun (_ : ℕ) (b : ℕ) => Real.exp (s * ((b : ℝ) - 1 / 2))) lam (Ico μ lam)
    (fun j hj => by simp at hj ⊢; omega)
  simp only [prod_const, Nat.card_Ico, Nat.cast_zero, Nat.cast_one] at hb
  rw [hb]
  have hc : Real.exp (s * (0 - 1 / 2)) + Real.exp (s * (1 - 1 / 2)) = 2 * Real.cosh (s / 2) := by
    rw [Real.cosh_eq]; ring_nf
  rw [hc, mul_pow]
  have e : (2 : ℝ) ^ (lam - (lam - μ)) * 2 ^ (lam - μ) = 2 ^ lam := by
    rw [← pow_add]; congr 1; omega
  rw [show (1 : ℝ) / 2 ^ lam * (2 ^ (lam - (lam - μ)) * (2 ^ (lam - μ) * Real.cosh (s / 2) ^ (lam - μ)))
    = 1 / 2 ^ lam * (2 ^ (lam - (lam - μ)) * 2 ^ (lam - μ)) * Real.cosh (s / 2) ^ (lam - μ) by ring, e]
  field_simp

/-- **Stage 3** of `prop:moments` (proved by the exponential moment, see the module docstring):
`(2π)^{2K}/(2K)! · E_n Ξ(V,V')^{2K} ≤ 2 (2π² e ℓ η² / K)^K`. -/
theorem stage3 {lam μ n K : ℕ} {η γ₁ γ₂ : ℝ} (hml : μ < lam) (hK : 1 ≤ K) (h1 : |γ₁| ≤ η)
    (h2 : |γ₂| ≤ η) :
    (2 * π) ^ (2 * K) / (2 * K).factorial * EnR lam n (fun u v => Xi μ lam γ₁ γ₂ u v ^ (2 * K)) ≤
      2 * (2 * π ^ 2 * Real.exp 1 * (lam - μ : ℕ) * η ^ 2 / K) ^ K := by
  set ℓ : ℝ := ((lam - μ : ℕ) : ℝ) with hℓ
  have hℓ0 : 0 < ℓ := by rw [hℓ]; exact_mod_cast (by omega : 0 < lam - μ)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set t : ℝ := Real.sqrt (8 * K / ℓ) with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht2 : t ^ 2 = 8 * K / ℓ := Real.sq_sqrt (by positivity)
  have hη : 0 ≤ η := (abs_nonneg _).trans h1
  set Y : ℕ → ℝ := fun v => Yf μ lam v with hY
  -- the moment of `Y(V)`
  have hEY : EnR lam n (fun v _ => Y v ^ (2 * K)) ≤
      (2 * K).factorial / t ^ (2 * K) * (2 * Real.exp (t ^ 2 / 8) ^ (lam - μ)) := by
    calc EnR lam n (fun v _ => Y v ^ (2 * K))
        ≤ EnR lam n (fun v _ => (2 * K).factorial / t ^ (2 * K) *
            (Real.exp (t * Y v) + Real.exp (-t * Y v))) :=
          EnR_mono fun v _ => by rw [neg_mul]; exact pow_le_exp_add (Y v) t ht0 K
      _ = (2 * K).factorial / t ^ (2 * K) * (EnR lam n (fun v _ => Real.exp (t * Y v)) +
            EnR lam n (fun v _ => Real.exp (-t * Y v))) := by rw [EnR_smul, EnR_add]
      _ = (2 * K).factorial / t ^ (2 * K) * (2 * Real.cosh (t / 2) ^ (lam - μ)) := by
          rw [hY, EnR_exp_Y μ lam n hml.le, EnR_exp_Y μ lam n hml.le, show -t / 2 = -(t / 2) by ring,
            Real.cosh_neg]; ring
      _ ≤ _ := by
          gcongr
          refine (Real.cosh_le_exp_half_sq _).trans (le_of_eq ?_)
          congr 1; ring
  -- pointwise
  have hpt : ∀ u v, Xi μ lam γ₁ γ₂ u v ^ (2 * K) ≤
      η ^ (2 * K) * 2 ^ (2 * K - 1) * (Y u ^ (2 * K) + Y v ^ (2 * K)) := by
    intro u v
    have habs : |Xi μ lam γ₁ γ₂ u v| ≤ η * (|Y u| + |Y v|) := by
      unfold Xi
      calc |γ₁ * Yf μ lam u + γ₂ * Yf μ lam v| ≤ |γ₁| * |Y u| + |γ₂| * |Y v| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ η * |Y u| + η * |Y v| := by gcongr
        _ = _ := by ring
    have e1 : Xi μ lam γ₁ γ₂ u v ^ (2 * K) = |Xi μ lam γ₁ γ₂ u v| ^ (2 * K) := by
      rw [pow_mul, pow_mul, sq_abs]
    have e2 : ∀ y : ℝ, y ^ (2 * K) = |y| ^ (2 * K) := fun y => by rw [pow_mul, pow_mul, sq_abs]
    rw [e1, e2 (Y u), e2 (Y v)]
    calc |Xi μ lam γ₁ γ₂ u v| ^ (2 * K) ≤ (η * (|Y u| + |Y v|)) ^ (2 * K) :=
          pow_le_pow_left₀ (abs_nonneg _) habs _
      _ = η ^ (2 * K) * (|Y u| + |Y v|) ^ (2 * K) := mul_pow _ _ _
      _ ≤ η ^ (2 * K) * (2 ^ (2 * K - 1) * (|Y u| ^ (2 * K) + |Y v| ^ (2 * K))) :=
          mul_le_mul_of_nonneg_left (add_pow_le (abs_nonneg _) (abs_nonneg _) _) (by positivity)
      _ = _ := by ring
  have hE : EnR lam n (fun u v => Xi μ lam γ₁ γ₂ u v ^ (2 * K)) ≤
      η ^ (2 * K) * 2 ^ (2 * K - 1) * (2 * EnR lam n (fun v _ => Y v ^ (2 * K))) := by
    calc EnR lam n (fun u v => Xi μ lam γ₁ γ₂ u v ^ (2 * K))
        ≤ EnR lam n (fun u v => η ^ (2 * K) * 2 ^ (2 * K - 1) * (Y u ^ (2 * K) + Y v ^ (2 * K))) :=
          EnR_mono hpt
      _ = _ := by
          rw [EnR_smul, EnR_add, EnR_snd lam n (fun w => Y w ^ (2 * K))]; ring
  have hfac : (0 : ℝ) < (2 * K).factorial := by exact_mod_cast Nat.factorial_pos _
  have h2K : (2 : ℝ) ^ (2 * K - 1) * 2 = 2 ^ (2 * K) := by
    rw [← pow_succ]; congr 1; omega
  have hexpK : Real.exp (t ^ 2 / 8) ^ (lam - μ) = Real.exp 1 ^ K := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    congr 1
    rw [ht2, ← hℓ]
    field_simp
  have htK : t ^ (2 * K) = (8 * K / ℓ) ^ K := by rw [pow_mul, ht2]
  have h4 : (2 : ℝ) ^ (2 * K - 1) * 2 = 4 ^ K := by
    rw [← pow_succ, show 2 * K - 1 + 1 = 2 * K by omega, pow_mul]; norm_num
  have key : (2 * π) ^ (2 * K) / (2 * K).factorial * (η ^ (2 * K) * 2 ^ (2 * K - 1) *
      (2 * ((2 * K).factorial / t ^ (2 * K) * (2 * Real.exp (t ^ 2 / 8) ^ (lam - μ))))) =
      2 * (2 * π ^ 2 * Real.exp 1 * (lam - μ : ℕ) * η ^ 2 / K) ^ K := by
    rw [hexpK, htK, pow_mul, pow_mul η]
    have h4' : (2 : ℝ) ^ (2 * K - 1) = 4 ^ K / 2 := by rw [← h4]; ring
    rw [h4']
    have hfac' : ((2 * K).factorial : ℝ) ≠ 0 := hfac.ne'
    have hD : (8 * K / ℓ : ℝ) ^ K ≠ 0 := by positivity
    have e5 : ((2 * π) ^ 2 * η ^ 2 * 4 * Real.exp 1 / (8 * K / ℓ)) ^ K =
        ((2 * π) ^ 2) ^ K * (η ^ 2) ^ K * 4 ^ K * Real.exp 1 ^ K / (8 * K / ℓ) ^ K := by
      rw [div_pow, mul_pow, mul_pow, mul_pow]
    have e6 : (2 * π) ^ 2 * η ^ 2 * 4 * Real.exp 1 / (8 * K / ℓ) =
        2 * π ^ 2 * Real.exp 1 * (lam - μ : ℕ) * η ^ 2 / K := by
      rw [← hℓ]; field_simp; ring
    rw [← e6, e5]
    field_simp
  rw [← key]
  gcongr
  exact hE.trans (by gcongr)

/-- (M1) turns Stage 3 into `2L^{-3}`. -/
theorem stage3_M1 {ℓ η : ℝ} {K L : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hℓ : 0 ≤ ℓ)
    (hM1 : 4 * π ^ 2 * Real.exp 1 ^ 2 * ℓ * η ^ 2 ≤ K) (hM1' : 3 * Real.log L ≤ K) :
    2 * (2 * π ^ 2 * Real.exp 1 * ℓ * η ^ 2 / K) ^ K ≤ 2 / (L : ℝ) ^ 3 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have he := Real.exp_pos 1
  have he2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num); linarith
  set q := 2 * π ^ 2 * Real.exp 1 * ℓ * η ^ 2 / K with hq
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq1 : q ≤ Real.exp (-1) := by
    rw [hq, div_le_iff₀ hK0, Real.exp_neg]
    have : 2 * π ^ 2 * Real.exp 1 * ℓ * η ^ 2 * (2 * Real.exp 1) =
        4 * π ^ 2 * Real.exp 1 ^ 2 * ℓ * η ^ 2 := by ring
    have h3 : (Real.exp 1)⁻¹ * K * (2 * Real.exp 1) = 2 * K := by field_simp
    nlinarith
  have hqK : q ^ K ≤ Real.exp (-1) ^ K := pow_le_pow_left₀ hq0 hq1 K
  rw [← Real.exp_natCast_mul] at hqK
  have hexp : Real.exp (K * (-1)) ≤ 1 / (L : ℝ) ^ 3 := by
    rw [show (1 : ℝ) / (L : ℝ) ^ 3 = Real.exp (-(3 * Real.log L)) by
      rw [Real.exp_neg, show 3 * Real.log L = Real.log ((L : ℝ) ^ 3) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]; ring]
    exact Real.exp_le_exp.2 (by linarith)
  have : 2 / (L : ℝ) ^ 3 = 2 * (1 / (L : ℝ) ^ 3) := by ring
  rw [this]
  linarith

/-- **Proposition `prop:moments`** (D3 §3.3), for the family with a single index `n`: if the
family (weights `ω ≥ 0`) has the transfer property with constant `B` for the numerators
`R = K H 2^{λ-μ}` (frequencies `|ϑ_i| ≤ K H 2^{-μ}`), `μ < λ`, `ℓ = λ - μ`, and (M1)
`K ≥ 4π²e²ℓη²`, `K ≥ 3 ln L`, (M2) `Z ≥ 1`, `a* ≥ 3/2`, (M3) `H + 1 > 2^{μ/4}`, `H ≤ 2^μ` hold,
then for `|γ₁|, |γ₂| ≤ η`:
`|ω_n[e(Ξ)] - Σ_n E_n e(Ξ(V,V'))| ≤ (4L^{-3} + 12K²Z^{2K}2^{-μ/4}) Σ_n + 12K²Z^{2K}B`.
(`K ≥ 1` and `L ≥ 1` are assumed; they follow from (M1) for `L ≥ 2`.) -/
theorem prop_moments {lam μ n K L : ℕ} {ω : ℕ → ℝ} {B η γ₁ γ₂ : ℝ} (hω : ∀ u, 0 ≤ ω u)
    (hT : Transfer lam (K * H * 2 ^ (lam - μ)) n ω B) (hml : μ < lam) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hM1 : 4 * π ^ 2 * Real.exp 1 ^ 2 * (lam - μ : ℕ) * η ^ 2 ≤ K ∧ 3 * Real.log L ≤ K)
    (hM2 : 1 ≤ Zp H lam μ η ∧ 3 / 2 ≤ astar H)
    (hM3 : (2 : ℝ) ^ ((μ : ℝ) / 4) < H + 1 ∧ H ≤ 2 ^ μ)
    (h1 : |γ₁| ≤ η) (h2 : |γ₂| ≤ η) :
    ‖Dl lam ω n (fun u v => ee (Xi μ lam γ₁ γ₂ u v))‖ ≤
      (4 / (L : ℝ) ^ 3 + 12 * K ^ 2 * Zp H lam μ η ^ (2 * K) * (2 : ℝ) ^ (-(μ : ℝ) / 4)) *
        Sig ω n + 12 * K ^ 2 * Zp H lam μ η ^ (2 * K) * B := by
  have hH : 1 ≤ H := by
    rcases Nat.eq_zero_or_pos H with h0 | h0
    · exfalso
      have h32 := hM2.2
      rw [h0, astar] at h32
      simp at h32
      have hpi := Real.pi_gt_three
      rw [le_div_iff₀ Real.pi_pos] at h32
      nlinarith
    · exact h0
  set Z := Zp H lam μ η with hZ
  set A := Sig ω n / ((H : ℝ) + 1) + B with hA
  have hB := hT.B_nonneg
  have hS := Sig_nonneg hω n
  have hA0 : 0 ≤ A := by positivity
  have hη : 0 ≤ η := (abs_nonneg _).trans h1
  have hZ1 := hM2.1
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hRk : ∀ k, k ≤ 2 * K → k * (H * 2 ^ (lam - μ - 1)) ≤ K * H * 2 ^ (lam - μ) := by
    intro k hk
    have e : 2 ^ (lam - μ) = 2 * 2 ^ (lam - μ - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e]
    calc k * (H * 2 ^ (lam - μ - 1)) ≤ 2 * K * (H * 2 ^ (lam - μ - 1)) := Nat.mul_le_mul_right _ hk
      _ = K * H * (2 * 2 ^ (lam - μ - 1)) := by ring
  have hZdef : 2 * π * (2 * (lam - μ : ℕ) * η) * astar H = Z := by rw [hZ, Zp]; ring
  -- Stage 2 for every `k ≤ 2K`
  have hst2 : ∀ k, 1 ≤ k → k ≤ 2 * K →
      (2 * π) ^ k / k.factorial * ‖Dl lam ω n (fun u v => ((Xi μ lam γ₁ γ₂ u v : ℝ) : ℂ) ^ k)‖ ≤
        2 * k * Z ^ k / k.factorial * A := by
    intro k hk1 hk2
    have := stage2 hω hT hH hM3.2 hM2.2 hk1 (hRk k hk2) h1 h2
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos _
    calc (2 * π) ^ k / k.factorial * ‖Dl lam ω n (fun u v => ((Xi μ lam γ₁ γ₂ u v : ℝ) : ℂ) ^ k)‖
        ≤ (2 * π) ^ k / k.factorial * ((2 * (lam - μ : ℕ) * η) ^ k *
            (2 * k * astar H ^ k * (Sig ω n / ((H : ℝ) + 1)) + 2 * k * astar H ^ k * B)) := by
          gcongr
      _ = 2 * k * (2 * π * (2 * (lam - μ : ℕ) * η) * astar H) ^ k / k.factorial * A := by
          rw [hA]; simp only [mul_pow]; ring
      _ = _ := by rw [hZdef]
  -- the Taylor decomposition
  set cc : ℕ → ℂ := fun k => (2 * π * Complex.I) ^ k / (k.factorial : ℂ) with hcc
  have hccn : ∀ k, ‖cc k‖ = (2 * π) ^ k / k.factorial := by
    intro k
    rw [hcc]; dsimp only
    rw [norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast]
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  set X := Xi μ lam γ₁ γ₂ with hX
  set ρ : ℕ → ℕ → ℂ := fun u v => taylorRem (2 * K) (2 * π * X u v) with hρ
  have hdec : (fun u v => ee (X u v)) = fun u v =>
      ∑ k ∈ range (2 * K), cc k * ((X u v : ℝ) : ℂ) ^ k + ρ u v := by
    funext u v
    rw [hρ]; dsimp only
    unfold taylorRem ee
    have e1 : ∀ k ∈ range (2 * K), cc k * ((X u v : ℝ) : ℂ) ^ k =
        (Complex.I * ((2 * π * X u v : ℝ) : ℂ)) ^ k / (k.factorial : ℂ) := by
      intro k _
      rw [hcc]; dsimp only; push_cast; ring
    rw [sum_congr rfl e1]
    push_cast
    ring_nf
  rw [hdec, Dl_add, Dl_sum]
  simp_rw [Dl_smul]
  -- Stage 2 summed
  have hS2 : ‖∑ k ∈ range (2 * K), cc k * Dl lam ω n (fun u v => ((X u v : ℝ) : ℂ) ^ k)‖ ≤
      8 * K ^ 2 * Z ^ (2 * K) * A := by
    refine (norm_sum_le _ _).trans ?_
    have hb : ∀ k ∈ range (2 * K), ‖cc k * Dl lam ω n (fun u v => ((X u v : ℝ) : ℂ) ^ k)‖ ≤
        4 * K * Z ^ (2 * K) * A := by
      intro k hk
      rw [mem_range] at hk
      rw [norm_mul, hccn]
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp only [pow_zero]
        rw [Dl_const, norm_zero, mul_zero]
        positivity
      · refine (hst2 k hk1 hk.le).trans ?_
        have hf : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
        have hZk : Z ^ k ≤ Z ^ (2 * K) := pow_le_pow_right₀ hZ1 hk.le
        have hkK : (2 * k : ℝ) ≤ 4 * K := by
          have : (k : ℝ) ≤ 2 * K := by exact_mod_cast hk.le
          linarith
        have hZ0 : 0 ≤ Z ^ k := by positivity
        calc 2 * (k : ℝ) * Z ^ k / k.factorial * A ≤ 2 * k * Z ^ k * A := by
              gcongr
              exact div_le_self (by positivity) hf
          _ ≤ 4 * K * Z ^ (2 * K) * A := by gcongr
    refine (sum_le_sum hb).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  -- the remainder
  set c2 : ℝ := (2 * π) ^ (2 * K) / (2 * K).factorial with hc2
  have hc20 : 0 ≤ c2 := by positivity
  have hρpt : ∀ u v, ‖ρ u v‖ ≤ c2 * X u v ^ (2 * K) := by
    intro u v
    rw [hρ]; dsimp only
    refine (taylor_cexp _ _).trans (le_of_eq ?_)
    rw [hc2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), mul_pow, pow_mul |X u v|,
      sq_abs, ← pow_mul]
    ring
  have hst3 : c2 * EnR lam n (fun u v => X u v ^ (2 * K)) ≤ 2 / (L : ℝ) ^ 3 :=
    (stage3 hml hK h1 h2).trans (stage3_M1 hK hL (by positivity) hM1.1 hM1.2)
  have hst2K := hst2 (2 * K) (by omega) le_rfl
  have hD2K : Dl lam ω n (fun u v => ((X u v ^ (2 * K) : ℝ) : ℂ)) =
      Dl lam ω n (fun u v => ((X u v : ℝ) : ℂ) ^ (2 * K)) := by
    congr 1; funext u v; push_cast; rfl
  have hR1 : ‖Dl lam ω n ρ‖ ≤ c2 * (Sig ω n * EnR lam n (fun u v => X u v ^ (2 * K)) +
      ‖Dl lam ω n (fun u v => ((X u v ^ (2 * K) : ℝ) : ℂ))‖) +
      Sig ω n * (c2 * EnR lam n (fun u v => X u v ^ (2 * K))) := by
    unfold Dl
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_Om_le hω n ρ).trans ?_
      have := OmR_le lam ω n (fun u v => X u v ^ (2 * K))
      unfold Dl at this
      calc OmR ω n (fun u v => ‖ρ u v‖) ≤ OmR ω n (fun u v => c2 * X u v ^ (2 * K)) :=
            OmR_mono hω n hρpt
        _ = c2 * OmR ω n (fun u v => X u v ^ (2 * K)) := by
            unfold OmR; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this hc20
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hS]
      refine mul_le_mul_of_nonneg_left ((norm_En_le _ _ _).trans ?_) hS
      exact (EnR_mono hρpt).trans (le_of_eq (EnR_smul _ _ _ _))
  have hH1 : (0 : ℝ) < (H : ℝ) + 1 := by positivity
  have hHq : 1 / ((H : ℝ) + 1) ≤ (2 : ℝ) ^ (-(μ : ℝ) / 4) := by
    rw [neg_div, Real.rpow_neg (by norm_num), ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hM3.1.le
  have hfin : c2 * ‖Dl lam ω n (fun u v => ((X u v : ℝ) : ℂ) ^ (2 * K))‖ ≤ 4 * K * Z ^ (2 * K) * A := by
    refine hst2K.trans ?_
    have hf : (1 : ℝ) ≤ (2 * K).factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
    push_cast
    calc 2 * (2 * (K : ℝ)) * Z ^ (2 * K) / ((2 * K).factorial : ℝ) * A ≤
        2 * (2 * (K : ℝ)) * Z ^ (2 * K) * A := by
          gcongr; exact div_le_self (by positivity) hf
      _ = _ := by ring
  rw [hD2K] at hR1
  calc ‖∑ k ∈ range (2 * K), cc k * Dl lam ω n (fun u v => ((X u v : ℝ) : ℂ) ^ k) + Dl lam ω n ρ‖
      ≤ 8 * K ^ 2 * Z ^ (2 * K) * A + (c2 * (Sig ω n * EnR lam n (fun u v => X u v ^ (2 * K))) +
          c2 * ‖Dl lam ω n (fun u v => ((X u v : ℝ) : ℂ) ^ (2 * K))‖ +
          Sig ω n * (c2 * EnR lam n (fun u v => X u v ^ (2 * K)))) := by
        refine (norm_add_le _ _).trans (add_le_add hS2 (hR1.trans (le_of_eq (by ring))))
    _ ≤ 8 * K ^ 2 * Z ^ (2 * K) * A + (Sig ω n * (2 / (L : ℝ) ^ 3) + 4 * K * Z ^ (2 * K) * A +
          Sig ω n * (2 / (L : ℝ) ^ 3)) := by
        have e : c2 * (Sig ω n * EnR lam n (fun u v => X u v ^ (2 * K))) =
            Sig ω n * (c2 * EnR lam n (fun u v => X u v ^ (2 * K))) := by ring
        rw [e]
        gcongr
    _ ≤ _ := by
        have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
        have hKK : (8 * K ^ 2 + 4 * K : ℝ) ≤ 12 * K ^ 2 := by nlinarith
        have hZ2 : 0 ≤ Z ^ (2 * K) := by positivity
        have hAle : A ≤ (2 : ℝ) ^ (-(μ : ℝ) / 4) * Sig ω n + B := by
          rw [hA]
          have : Sig ω n / ((H : ℝ) + 1) = 1 / ((H : ℝ) + 1) * Sig ω n := by ring
          rw [this]
          gcongr
        have h12 : (8 * K ^ 2 + 4 * K : ℝ) * Z ^ (2 * K) * A ≤
            12 * K ^ 2 * Z ^ (2 * K) * ((2 : ℝ) ^ (-(μ : ℝ) / 4) * Sig ω n + B) := by
          gcongr
        have e1 : (8 * K ^ 2 + 4 * K : ℝ) * Z ^ (2 * K) * A =
            8 * K ^ 2 * Z ^ (2 * K) * A + 4 * K * Z ^ (2 * K) * A := by ring
        have e2 : 12 * K ^ 2 * Z ^ (2 * K) * ((2 : ℝ) ^ (-(μ : ℝ) / 4) * Sig ω n + B) =
            12 * K ^ 2 * Z ^ (2 * K) * (2 : ℝ) ^ (-(μ : ℝ) / 4) * Sig ω n +
              12 * K ^ 2 * Z ^ (2 * K) * B := by ring
        have e3 : (4 / (L : ℝ) ^ 3 + 12 * K ^ 2 * Z ^ (2 * K) * (2 : ℝ) ^ (-(μ : ℝ) / 4)) *
            Sig ω n = Sig ω n * (2 / (L : ℝ) ^ 3) + Sig ω n * (2 / (L : ℝ) ^ 3) +
              12 * K ^ 2 * Z ^ (2 * K) * (2 : ℝ) ^ (-(μ : ℝ) / 4) * Sig ω n := by ring
        rw [e3]
        linarith

end DigitSums.D5SmallFreq

#print axioms DigitSums.D5SmallFreq.lemma_products
#print axioms DigitSums.D5SmallFreq.prop_moments
