import DigitSums.H1.D1220.B2IINodes
import DigitSums.H1.D1220.EBSpec

/-!
# D1220.B2 — Proposition A.1 and its use in the terminal bullet of (b2)

Paper 1 v4.3, Appendix A, Proposition A.1 = `prop:base-endblock-char-signed` (l.2565–2575),
and its use in the proof of `thm:level-signed`, terminal cylinders, l.2061–2065:

> Next, `P(ν^♭_II f) = P(νf) − P(ν^♯ f) − P(ν^♭_sm f) − P(ν^♭_I f)` (`1 < q^* ≤ Q_1`).
> With `q = q^* r`, `|P(G)(q,a)| ≤ φ(q)^{-1} Σ_{q^*} Σ^*_{χ^*} |Σ_{(m,r)=1} G χ^*|`, so
> Proposition A.1 with `(m,r) = 1` (Appendix A) bounds `P(νf)`.

This file
* states A.1 faithfully (`Spec_SignedEndblockChar`), reusing the twisted end-block cylinders
  `EndBlock.TwCyl`, `EB.IsTwEndBlock`, `EB.Mf`, `EB.Dn`, `EB.RadMultiple`, `EB.primSum` of
  `EBSpec` (the unsigned prop:base-endblock-char is `EB.Spec_BaseEndblockChar`);
* states the variant for non-unit cylinders that the (b2) proof actually uses
  (`Spec_SignedEndblockCharNU`, see the note below) and proves NU ⇒ A.1;
* defines the paper's split `Δ = P_{1<q^*≤Q_1} + P_{>Q_1}` (`Plow`, `Phigh`);
* **proves** the step l.2063–2065: A.1 (NU form) bounds the `P_{1<q^*≤Q_1}` part of `νf`
  summed over moduli with bounded weights (`plow_nu_of_A1`).

**Note on the statement of A.1 (reported).** A.1 is stated "in the setting of
Proposition `prop:base-endblock`", i.e. for unit cylinders (units digit prime to `b`, l.1357).
In the (b2) proof it is applied (l.2063–2065) to the terminal cylinders of every top cell whose
bottom block is not deep, where `t_b = g_0 = gcd(r_z, b^∞)` may exceed `1` (l.2053–2054):
these are non-unit cylinders.  l.1359 says A.1 "treats them directly", and the proof of A.1
(l.2595–2600, "If `f` is deep ... `g_0 = gcd(m, b^∞)`") handles them, but the displayed
statement does not include them.  `Spec_SignedEndblockCharNU` is the statement that is used.

**Not yet done (next step).** `Node_IITerminal` (B2IINodes) is not yet derived from the pieces
here.  Per l.2050–2081 it splits, per cylinder `f` on a top cell, into: deep cells
(`p^{l v_p(b)} | r_z`, Shiu, `O(N n^{O(k+k')} 2^{-κn})`); the high-divisor truncation
`τ_{2C₀}(q) > n^{B₀}` (Step 1 of prop:term-full, Brun–Titchmarsh); `P_{>Q_1}(ν^♭_II f)` by
Steps 3–4 of prop:term-full for each `t` (signed Subcases A/B); and
`P_{1<q^*≤Q_1}(ν^♭_II f) = P(νf) − P(ν^♯ f) − P(ν^♭_sm f) − P(ν^♭_I f)`, where `P(νf)` is
`plow_nu_of_A1` below, `P(ν^♯ f), P(ν^♭_sm f)` are trivial via the Möbius identity of Step 1,
and `P(ν^♭_I f)` uses Gauss sums and Step 2 of prop:term-full.  Note that `B2Assembly.pieceFn`
is evaluated on `[1, N)` while `Plow` sums over `range N`; `m = 0` is harmless (`χ^*(0) = 0`).
-/

namespace D1220.B2

open SpecB1B5 ArithmeticFunction
open scoped BigOperators Classical
open Finset
open DigitSums.H1.EndBlock

/-! ## 1. Proposition A.1 -/

/-- `ν(m) f(m) 1_{(m,r)=1}`, the weight of Proposition A.1. -/
noncomputable def NuF (s : SW) (b r : ℕ) (C : TwCyl) (m : ℕ) : ℂ :=
  if Nat.Coprime m r then (s.real m : ℂ) * C.g b m else 0

/-- Left side of Proposition A.1:
`Σ_{1<q*≤exp(n/160000),(q*,W0)=1} φ(q*)⁻¹ Σ^*_{χ* mod q*} |Σ_{m<N,(m,r)=1} ν(m) f(m) χ*(m)|`. -/
noncomputable def charLHSsigned (s : SW) (b n W0 r : ℕ) (C : TwCyl) : ℝ :=
  ∑ d ∈ (Icc 2 (D1220.EB.Dn n)).filter (fun d => Nat.Coprime d W0),
    ((d.totient : ℝ))⁻¹ * D1220.EB.primSum (NuF s b r C) (b ^ n) d

/-- **Proposition A.1** (`prop:base-endblock-char-signed`, Paper 1 v4.3 l.2565–2575): in the
setting of prop:base-endblock (`EB.Spec_BaseEndblock`: `b ≥ 2`, `κ_* = κ_*(b)`, `(r_0,b) = 1`,
`W_0` a fixed multiple of `rad(b r_0)`, twisted end-block cylinders of width `κ ≤ κ_*` and
denominator `r_0`), for `ν ∈ {μ, λ}`, every `A > 0` and uniformly in `1 ≤ r ≤ N`, the left side
is `≪_{b,r_0,W_0,A} M_f n^{-A}`.  ("With an effective constant" is not formalised.) -/
def Spec_SignedEndblockChar : Prop :=
  ∀ s : SW, ∀ b : ℕ, 2 ≤ b → ∃ κs : ℝ, 0 < κs ∧
    ∀ r0 W0 : ℕ, 1 ≤ r0 → Nat.Coprime r0 b → D1220.EB.RadMultiple b r0 W0 →
    ∀ A : ℝ, 0 < A → ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ κ : ℝ, κ ≤ κs → ∀ C : TwCyl,
      D1220.EB.IsTwEndBlock b n κ r0 C → ∀ r : ℕ, 1 ≤ r → r ≤ b ^ n →
        charLHSsigned s b n W0 r C ≤ K * D1220.EB.Mf b n C * (n : ℝ) ^ (-A)

/-- Twisted end-block cylinders with an arbitrary prescribed units digit (unit or non-unit,
l.1359): the fields of `EB.IsTwEndBlock` with `(dv 0, b) = 1` dropped. -/
structure IsTwEndBlockNU (b n : ℕ) (κ : ℝ) (r0 : ℕ) (C : TwCyl) : Prop where
  Zsub : C.Z ⊆ range n
  collar_sub : D1220.EB.collar2 n ⌈κ * n⌉₊ ⊆ C.Z
  interior : ((C.Z \ D1220.EB.collar2 n ⌈κ * n⌉₊).card : ℝ) ≤ (n : ℝ) ^ (0.4 : ℝ)
  units : 0 ∈ C.Z
  runs : (C.T : ℝ) ≤ (n : ℝ) ^ (0.4 : ℝ)
  disj : C.Disj
  free : ∀ t, ∀ k < C.len t, C.st t + k ∉ C.Z
  r0eq : C.r0 = r0

theorem IsTwEndBlock.toNU {b n : ℕ} {κ : ℝ} {r0 : ℕ} {C : TwCyl}
    (h : D1220.EB.IsTwEndBlock b n κ r0 C) : IsTwEndBlockNU b n κ r0 C :=
  ⟨h.Zsub, h.collar_sub, h.interior, h.units.1, h.runs, h.disj, h.free, h.r0eq⟩

/-- **Proposition A.1 for unit and non-unit cylinders**, the form used at l.2063–2065
(see the note in the module docstring). -/
def Spec_SignedEndblockCharNU : Prop :=
  ∀ s : SW, ∀ b : ℕ, 2 ≤ b → ∃ κs : ℝ, 0 < κs ∧
    ∀ r0 W0 : ℕ, 1 ≤ r0 → Nat.Coprime r0 b → D1220.EB.RadMultiple b r0 W0 →
    ∀ A : ℝ, 0 < A → ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ κ : ℝ, κ ≤ κs → ∀ C : TwCyl,
      IsTwEndBlockNU b n κ r0 C → ∀ r : ℕ, 1 ≤ r → r ≤ b ^ n →
        charLHSsigned s b n W0 r C ≤ K * D1220.EB.Mf b n C * (n : ℝ) ^ (-A)

theorem spec_signedEndblockChar_of_NU (h : Spec_SignedEndblockCharNU) :
    Spec_SignedEndblockChar := by
  intro s b hb
  obtain ⟨κs, hκs, H⟩ := h s b hb
  refine ⟨κs, hκs, fun r0 W0 hr0 hcop hrad A hA => ?_⟩
  obtain ⟨K, hK⟩ := H r0 W0 hr0 hcop hrad A hA
  exact ⟨K, fun n hn κ hκ C hC r hr hrN => hK n hn κ hκ C (IsTwEndBlock.toNU hC) r hr hrN⟩

/-! ## 2. The split `Δ = P_{1<q^*≤Q_1} + P_{>Q_1}` (Step 1 of prop:term-full) -/

/-- `P_{1<q^*≤Q_1}(G)(q,a) = φ(q)⁻¹ Σ_{1<q^*|q, q^*≤Q_1} Σ^*_{χ^* mod q^*} \bar χ^*(a)
Σ_{m<N,(m,q)=1} G(m) χ^*(m)` (l.1707–1708, "keeping `(m,q)=1`"). -/
noncomputable def Plow (G : ℕ → ℂ) (N Q1 q a : ℕ) : ℂ :=
  ((q.totient : ℂ))⁻¹ * ∑ d ∈ q.divisors.filter (fun d => 1 < d ∧ d ≤ Q1),
    ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (fun ψ => ψ.IsPrimitive),
      (starRingEnd ℂ) (ψ (a : ZMod d)) *
        ∑ m ∈ (range N).filter (fun m => Nat.Coprime m q), G m * ψ (m : ZMod d)

/-- `P_{>Q_1} := Δ − P_{1<q^*≤Q_1}` (the paper's definition, l.1710:
"inside `P_{>Q_1} = Δ_f − P_{1<q^*≤Q_1}`"). -/
noncomputable def Phigh (G : ℕ → ℂ) (N Q1 q a : ℕ) : ℂ :=
  D1220.EB.Delta G N q a - Plow G N Q1 q a

theorem delta_eq_plow_add_phigh (G : ℕ → ℂ) (N Q1 q a : ℕ) :
    D1220.EB.Delta G N q a = Plow G N Q1 q a + Phigh G N Q1 q a := by
  unfold Phigh; ring

/-! ## 3. The step l.2063–2065: A.1 bounds `P(νf)` -/

/-- A character mod `d` kills `m` with `(m,d) > 1`, so `(m, d r) = 1` may be replaced by
`(m, r) = 1` in a character sum mod `d`. -/
theorem charSum_coprime_mul (g : ℕ → ℂ) (N d r : ℕ) (ψ : DirichletCharacter ℂ d) :
    ∑ m ∈ (range N).filter (fun m => Nat.Coprime m (d * r)), g m * ψ (m : ZMod d) =
      D1220.EB.charSum (fun m => if Nat.Coprime m r then g m else 0) N ψ := by
  unfold D1220.EB.charSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hd : Nat.Coprime m d
  · by_cases hr : Nat.Coprime m r
    · rw [if_pos (Nat.Coprime.mul_right hd hr)]; simp [hr]
    · have : ¬ Nat.Coprime m (d * r) := fun h => hr (Nat.Coprime.coprime_mul_left_right h)
      rw [if_neg this]; simp [hr]
  · have h0 : ψ (m : ZMod d) = 0 :=
      MulChar.map_nonunit ψ (by rw [ZMod.isUnit_iff_coprime]; exact hd)
    simp [h0]

/-- `‖P_{1<q^*≤Q_1}(G)(q,a)‖ ≤ Σ_{1<q^*|q, q^*≤Q_1} φ(q^*)⁻¹ φ(q/q^*)⁻¹
Σ^*_{χ^*} |Σ_{(m,q/q^*)=1} G χ^*|` (l.2063–2064 with `φ(q^* r) ≥ φ(q^*) φ(r)`). -/
theorem norm_plow_le (G : ℕ → ℂ) (N Q1 q a : ℕ) :
    ‖Plow G N Q1 q a‖ ≤ ∑ d ∈ q.divisors.filter (fun d => 1 < d ∧ d ≤ Q1),
      ((d.totient : ℝ))⁻¹ * ((q / d).totient : ℝ)⁻¹ *
        D1220.EB.primSum (fun m => if Nat.Coprime m (q / d) then G m else 0) N d := by
  unfold Plow
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  have hdq : d ∣ q := Nat.dvd_of_mem_divisors (Finset.mem_filter.1 hd).1
  have hq0 : q ≠ 0 := (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).2
  have hqd : q = d * (q / d) := (Nat.mul_div_cancel' hdq).symm
  -- the inner character sums
  have hinner : ‖∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (fun ψ => ψ.IsPrimitive),
      (starRingEnd ℂ) (ψ (a : ZMod d)) *
        ∑ m ∈ (range N).filter (fun m => Nat.Coprime m q), G m * ψ (m : ZMod d)‖ ≤
      D1220.EB.primSum (fun m => if Nat.Coprime m (q / d) then G m else 0) N d := by
    unfold D1220.EB.primSum
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ψ _ => ?_)
    rw [norm_mul, RCLike.norm_conj]
    have h1 : ‖ψ (a : ZMod d)‖ ≤ 1 := DirichletCharacter.norm_le_one ψ _
    have h2 : ∑ m ∈ (range N).filter (fun m => Nat.Coprime m q), G m * ψ (m : ZMod d) =
        D1220.EB.charSum (fun m => if Nat.Coprime m (q / d) then G m else 0) N ψ := by
      rw [← charSum_coprime_mul]
      conv_lhs => rw [hqd]
    rw [h2]
    calc ‖ψ (a : ZMod d)‖ * ‖D1220.EB.charSum _ N ψ‖ ≤ 1 * ‖D1220.EB.charSum _ N ψ‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = _ := one_mul _
  -- `φ(q)⁻¹ ≤ φ(d)⁻¹ φ(q/d)⁻¹`
  have htot : ((q.totient : ℝ))⁻¹ ≤ ((d.totient : ℝ))⁻¹ * ((q / d).totient : ℝ)⁻¹ := by
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdq (Nat.pos_of_ne_zero hq0)
    have hqd0 : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hdq) hd0
    have t1 : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 hd0
    have t2 : 0 < ((q / d).totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 hqd0
    have hsm : (d.totient : ℝ) * ((q / d).totient : ℝ) ≤ (q.totient : ℝ) := by
      have := Nat.totient_super_multiplicative d (q / d)
      rw [← hqd] at this
      exact_mod_cast this
    rw [← mul_inv]
    exact inv_anti₀ (by positivity) hsm
  rw [norm_inv, Complex.norm_natCast]
  have hP0 : 0 ≤ D1220.EB.primSum (fun m => if Nat.Coprime m (q / d) then G m else 0) N d :=
    D1220.EB.primSum_nonneg _ _ _
  calc ((q.totient : ℝ))⁻¹ * ‖_‖ ≤ ((q.totient : ℝ))⁻¹ *
        D1220.EB.primSum (fun m => if Nat.Coprime m (q / d) then G m else 0) N d :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ ≤ ((d.totient : ℝ))⁻¹ * ((q / d).totient : ℝ)⁻¹ *
        D1220.EB.primSum (fun m => if Nat.Coprime m (q / d) then G m else 0) N d :=
        mul_le_mul_of_nonneg_right htot hP0

theorem charLHSsigned_nonneg (s : SW) (b n W0 r : ℕ) (C : TwCyl) :
    0 ≤ charLHSsigned s b n W0 r C :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (D1220.EB.primSum_nonneg _ _ _)

/-- **The step l.2063–2065, proved: Proposition A.1 bounds `P_{1<q^*≤Q_1}(νf)`.** For a
(unit or non-unit) twisted end-block cylinder `f`, moduli `q ≤ Q_max ≤ N` prime to `W`
(`W` a multiple of `rad(b r_0)`), `Q_1 ≤ exp(n/160000)`, arbitrary residues `a_q` and
weights `|c_q| ≤ X`:
`Σ_q |c_q| |P_{1<q^*≤Q_1}(νf)(q,a_q)| ≤ X (Σ_{r≤Q_max} φ(r)^{-1}) K M_f n^{-A}`,
the factor `Σ_r φ(r)⁻¹ ≪ n` being the cost of writing `q = q^* r`. -/
theorem plow_nu_of_A1 (hA1 : Spec_SignedEndblockCharNU) (s : SW) (b : ℕ) (hb : 2 ≤ b) :
    ∃ κs : ℝ, 0 < κs ∧
    ∀ r0 W : ℕ, 1 ≤ r0 → Nat.Coprime r0 b → D1220.EB.RadMultiple b r0 W →
    ∀ A : ℝ, 0 < A → ∃ K : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ κ : ℝ, κ ≤ κs → ∀ C : TwCyl,
      IsTwEndBlockNU b n κ r0 C →
      ∀ (Qmax Q1 : ℕ), Qmax ≤ b ^ n → Q1 ≤ D1220.EB.Dn n →
      ∀ (c : ℕ → ℂ) (X : ℝ), 0 ≤ X → (∀ q, ‖c q‖ ≤ X) → ∀ aq : ℕ → ℕ,
        ∑ q ∈ (Icc 1 Qmax).filter (fun q => Nat.Coprime q W),
            ‖c q‖ * ‖Plow (fun m => (s.real m : ℂ) * C.g b m) (b ^ n) Q1 q (aq q)‖
          ≤ X * (∑ r ∈ Icc 1 Qmax, ((r.totient : ℝ))⁻¹) *
              (K * D1220.EB.Mf b n C * (n : ℝ) ^ (-A)) := by
  obtain ⟨κs, hκs, H⟩ := hA1 s b hb
  refine ⟨κs, hκs, fun r0 W hr0 hcop hrad A hA => ?_⟩
  obtain ⟨K, hK⟩ := H r0 W hr0 hcop hrad A hA
  refine ⟨K, fun n hn κ hκ C hC Qmax Q1 hQmax hQ1 c X hX hc aq => ?_⟩
  set S := (Icc 1 Qmax).filter (fun q => Nat.Coprime q W)
  set Dq : ℕ → Finset ℕ := fun q => q.divisors.filter (fun d => 1 < d ∧ d ≤ Q1)
  set T := (Icc 2 (D1220.EB.Dn n)).filter (fun d => Nat.Coprime d W)
  set F : ℕ → ℕ → ℝ := fun d r =>
    ((d.totient : ℝ))⁻¹ * ((r.totient : ℝ))⁻¹ * D1220.EB.primSum (NuF s b r C) (b ^ n) d
  have hF0 : ∀ d r, 0 ≤ F d r := fun d r =>
    mul_nonneg (by positivity) (D1220.EB.primSum_nonneg _ _ _)
  -- pointwise bound
  have h1 : ∀ q ∈ S, ‖c q‖ * ‖Plow (fun m => (s.real m : ℂ) * C.g b m) (b ^ n) Q1 q (aq q)‖ ≤
      X * ∑ d ∈ Dq q, F d (q / d) := by
    intro q _
    refine mul_le_mul (hc q) ?_ (norm_nonneg _) hX
    refine (norm_plow_le _ _ _ _ _).trans (le_of_eq ?_)
    rfl
  -- reindexing `q = d r`
  have h2 : ∑ q ∈ S, ∑ d ∈ Dq q, F d (q / d) ≤ ∑ r ∈ Icc 1 Qmax, ∑ d ∈ T, F d r := by
    rw [Finset.sum_sigma']
    have e : ∑ r ∈ Icc 1 Qmax, ∑ d ∈ T, F d r = ∑ y ∈ T ×ˢ Icc 1 Qmax, F y.1 y.2 :=
      (Finset.sum_product_right' T (Icc 1 Qmax) F).symm
    rw [e]
    have hinj : ∀ x ∈ S.sigma Dq, ∀ y ∈ S.sigma Dq,
        (fun x : (_ : ℕ) × ℕ => ((x.2, x.1 / x.2) : ℕ × ℕ)) x =
          (fun x : (_ : ℕ) × ℕ => ((x.2, x.1 / x.2) : ℕ × ℕ)) y → x = y := by
      rintro ⟨q, d⟩ hx ⟨q', d'⟩ hy hxy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h2, h1⟩ := hxy
      subst h2
      have hdq : d ∣ q := Nat.dvd_of_mem_divisors (Finset.mem_filter.1 (Finset.mem_sigma.1 hx).2).1
      have hdq' : d ∣ q' :=
        Nat.dvd_of_mem_divisors (Finset.mem_filter.1 (Finset.mem_sigma.1 hy).2).1
      have : q = q' := by
        rw [← Nat.mul_div_cancel' hdq, ← Nat.mul_div_cancel' hdq', h1]
      subst this; rfl
    rw [← Finset.sum_image (f := fun y : ℕ × ℕ => F y.1 y.2) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hF0 _ _)
    intro y hy
    obtain ⟨⟨q, d⟩, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨hqS, hdD⟩ := Finset.mem_sigma.1 hx
    have hdD' := Finset.mem_filter.1 hdD
    obtain ⟨hdiv, hd1, hdQ1⟩ : d ∈ q.divisors ∧ 1 < d ∧ d ≤ Q1 := hdD'
    obtain ⟨hqI, hqW⟩ := Finset.mem_filter.1 hqS
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hdiv
    have hq0 : q ≠ 0 := (Nat.mem_divisors.1 hdiv).2
    rw [Finset.mem_Icc] at hqI
    rw [Finset.mem_product]
    refine ⟨?_, ?_⟩
    · show d ∈ (Icc 2 (D1220.EB.Dn n)).filter (fun d => Nat.Coprime d W)
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hdQ1.trans hQ1⟩, Nat.Coprime.coprime_dvd_left hdq hqW⟩
    · show q / d ∈ Icc 1 Qmax
      rw [Finset.mem_Icc]
      exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdq) (by omega),
        (Nat.div_le_self q d).trans hqI.2⟩
  -- each `r`: Proposition A.1
  have h3 : ∀ r ∈ Icc 1 Qmax, ∑ d ∈ T, F d r ≤
      ((r.totient : ℝ))⁻¹ * (K * D1220.EB.Mf b n C * (n : ℝ) ^ (-A)) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have e : ∑ d ∈ T, F d r = ((r.totient : ℝ))⁻¹ * charLHSsigned s b n W r C := by
      unfold charLHSsigned
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [F]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (hK n hn κ hκ C hC r hr.1 (hr.2.trans hQmax)) (by positivity)
  calc ∑ q ∈ S, ‖c q‖ * ‖Plow (fun m => (s.real m : ℂ) * C.g b m) (b ^ n) Q1 q (aq q)‖
      ≤ ∑ q ∈ S, X * ∑ d ∈ Dq q, F d (q / d) := Finset.sum_le_sum h1
    _ = X * ∑ q ∈ S, ∑ d ∈ Dq q, F d (q / d) := by rw [Finset.mul_sum]
    _ ≤ X * ∑ r ∈ Icc 1 Qmax, ∑ d ∈ T, F d r := mul_le_mul_of_nonneg_left h2 hX
    _ ≤ X * ∑ r ∈ Icc 1 Qmax, ((r.totient : ℝ))⁻¹ * (K * D1220.EB.Mf b n C * (n : ℝ) ^ (-A)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum h3) hX
    _ = X * (∑ r ∈ Icc 1 Qmax, ((r.totient : ℝ))⁻¹) *
          (K * D1220.EB.Mf b n C * (n : ℝ) ^ (-A)) := by rw [← Finset.sum_mul]; ring

end D1220.B2
