import DigitSums.H1.D1220.Q12912.PeelIterate

open DigitSums.H1.EndBlock DigitSums.H1.StructDecomp
namespace Q12409
open Finset

/-! ## Q13080: iterating the composite peel stage (squarefree `r ≤ b`, degree 3)

Stage `p ∣ r`, `r = p q`, `gcd(p,q)=1` (automatic for squarefree `r`).  With a Bezout relation
`w + e = 1`, `p ∣ w`, `q ∣ e`, the phase splits as `e(Q/r) = e(wQ/r) e(eQ/r)`; the second factor is
a Schmidt phase (the peel stage applied to `eQ`, whose remainder `e C'` vanishes mod `q`), and the
first has cubic part `w · (cubic part of Q)`.  So no cubic-mod-`q` bookkeeping is needed: after a
stage the data is again an integer cubic at modulus `r`, with cubic coefficients multiplied by `w`.
After all prime factors are peeled the cubic coefficients are divisible by `r`. -/

/-- Integer cubic data on `ℤ^n`. -/
structure CubData (n : ℕ) where
  A3 : Fin n → Fin n → Fin n → ℤ
  A2 : Fin n → Fin n → ℤ
  A1 : Fin n → ℤ
  A0 : ℤ

def CubData.eval {n : ℕ} (B : CubData n) (z : Fin n → ℤ) : ℤ := cubQ B.A3 B.A2 B.A1 B.A0 z

/-- The digit-box sum `∑_{x ∈ [0,b)^n} e(Q(x)/r)`. -/
noncomputable def boxSum (r b n : ℕ) [NeZero r] (B : CubData n) : ℂ :=
  ∑ x : Fin n → Fin b, (ZMod.stdAddChar ((B.eval (dv x) : ℤ) : ZMod r) : ℂ)

section QuadClosure
variable {n : ℕ}

lemma IsQuadZ.add' {f g : (Fin n → ℤ) → ℤ} (hf : IsQuadZ f) (hg : IsQuadZ g) :
    IsQuadZ (fun z => f z + g z) := by
  obtain ⟨c0, a, B, hf⟩ := hf
  obtain ⟨d0, b, M, hg⟩ := hg
  refine ⟨c0 + d0, fun i => a i + b i, fun i j => B i j + M i j, fun z => ?_⟩
  dsimp only
  rw [hf z, hg z]
  simp only [add_mul, Finset.sum_add_distrib]
  ring

lemma IsQuadZ.smul' (c : ℤ) {f : (Fin n → ℤ) → ℤ} (hf : IsQuadZ f) :
    IsQuadZ (fun z => c * f z) := by
  obtain ⟨c0, a, B, hf⟩ := hf
  refine ⟨c * c0, fun i => c * a i, fun i j => c * B i j, fun z => ?_⟩
  dsimp only
  rw [hf z]
  simp only [mul_add, Finset.mul_sum, mul_assoc]

lemma IsQuadZ.sum' {R : ℕ} {f : Fin R → (Fin n → ℤ) → ℤ} (h : ∀ j, IsQuadZ (f j)) :
    IsQuadZ (fun z => ∑ j, f j z) := by
  classical
  have key : ∀ s : Finset (Fin R), IsQuadZ (fun z => ∑ j ∈ s, f j z) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun _ => 0, fun _ _ => 0, fun z => by simp⟩
    | @insert a s ha ih =>
      have := IsQuadZ.add' (h a) ih
      simpa only [Finset.sum_insert ha] using this
  exact key Finset.univ

lemma IsLinZ.toQuad {f : (Fin n → ℤ) → ℤ} (hf : IsLinZ f) : IsQuadZ f := by
  obtain ⟨c0, a, h⟩ := hf
  exact ⟨c0, a, fun _ _ => 0, fun z => by rw [h z]; simp⟩

/-- `w * cubQ + L` (`L` an integer quadratic) is again an integer cubic, with cubic
coefficients multiplied by `w`. -/
lemma exists_cubData_smul_add_quad (w : ℤ) (B : CubData n) {L : (Fin n → ℤ) → ℤ}
    (hL : IsQuadZ L) :
    ∃ B' : CubData n, (∀ i j k, B'.A3 i j k = w * B.A3 i j k) ∧
      ∀ z, B'.eval z = w * B.eval z + L z := by
  obtain ⟨c0, a, M, h⟩ := hL
  refine ⟨⟨fun i j k => w * B.A3 i j k, fun i j => w * B.A2 i j + M i j,
    fun i => w * B.A1 i + a i, w * B.A0 + c0⟩, fun i j k => rfl, fun z => ?_⟩
  simp only [CubData.eval]
  rw [h z]
  simp only [cubQ, mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have e1 : ∀ i j k, w * (B.A3 i j k * z i * z j * z k) = w * B.A3 i j k * z i * z j * z k :=
    fun _ _ _ => by ring
  have e2 : ∀ i j, w * (B.A2 i j * z i * z j) = w * B.A2 i j * z i * z j := fun _ _ => by ring
  have e3 : ∀ i, w * (B.A1 i * z i) = w * B.A1 i * z i := fun _ => by ring
  simp only [e1, e2, e3]
  ring

end QuadClosure

/-- Existence of the three stage parameters of `digit_cubic_peel_stage` for every `δ > 0`. -/
lemma stage_params_exist {p q b : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q) (hrb : p * q ≤ b) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ R₁ R₂ a : ℕ,
      ((1 - ((p * q : ℕ) : ℝ) * (1 / (b : ℝ)) ^ 4) +
        ((p * q : ℕ) : ℝ) * (1 / (b : ℝ)) ^ 4 * (1 - (1 / (b : ℝ)) ^ 4)) ^ (R₁ + 1) ≤ δ ^ 4 / 2 ∧
      (1 - (1 / (b : ℝ)) ^ 2) ^ (R₂ + 1) ≤ δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2 ∧
      ((p : ℝ) ^ a)⁻¹ ≤ δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2 * ((p : ℝ) ^ R₂)⁻¹ := by
  have hb2 : (2 : ℝ) ≤ b := by
    have : 2 ≤ b := le_trans (le_trans hp (Nat.le_mul_of_pos_right p hq)) hrb
    exact_mod_cast this
  have hb0 : (0 : ℝ) < b := by linarith
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hm : (((p * q : ℕ)) : ℝ) ≤ b := by exact_mod_cast hrb
  have hm1 : (1 : ℝ) ≤ ((p * q : ℕ) : ℝ) := by
    have : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast this
  set ib : ℝ := 1 / (b : ℝ) with hib
  have hib0 : 0 < ib := by positivity
  have hib1 : ib ≤ 1 / 2 := by
    rw [hib]; exact one_div_le_one_div_of_le (by norm_num) hb2
  have hib4 : ib ^ 4 ≤ 1 / 16 := by
    calc ib ^ 4 ≤ (1 / 2) ^ 4 := pow_le_pow_left₀ hib0.le hib1 4
      _ = 1 / 16 := by norm_num
  set m : ℝ := ((p * q : ℕ) : ℝ) with hmdef
  -- base 1
  have hmib : m * ib ^ 4 ≤ 1 / 2 := by
    -- m ≤ b and ib = 1/b gives m * ib^4 ≤ ib^3 ≤ 1/8
    have h1 : m * ib ^ 4 ≤ (b : ℝ) * ib ^ 4 := mul_le_mul_of_nonneg_right hm (by positivity)
    have h2 : (b : ℝ) * ib ^ 4 = ib ^ 3 := by
      rw [hib]; field_simp
    have h3 : ib ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ hib0.le hib1 3
    nlinarith
  have hbase1_lt : (1 - m * ib ^ 4) + m * ib ^ 4 * (1 - ib ^ 4) < 1 := by
    have : 0 < m * ib ^ 4 * ib ^ 4 := by positivity
    nlinarith
  have hbase1_ge : 0 ≤ (1 - m * ib ^ 4) + m * ib ^ 4 * (1 - ib ^ 4) := by
    have : 0 ≤ m * ib ^ 4 * (1 - ib ^ 4) := by
      apply mul_nonneg (by positivity); linarith
    linarith
  have hpos1 : 0 < δ ^ 4 / 2 := by positivity
  obtain ⟨N1, hN1⟩ := exists_pow_lt_of_lt_one hpos1 hbase1_lt
  have hR1 : ((1 - m * ib ^ 4) + m * ib ^ 4 * (1 - ib ^ 4)) ^ (N1 + 1) ≤ δ ^ 4 / 2 := by
    calc _ ≤ ((1 - m * ib ^ 4) + m * ib ^ 4 * (1 - ib ^ 4)) ^ N1 :=
          pow_le_pow_of_le_one hbase1_ge hbase1_lt.le (Nat.le_succ N1)
      _ ≤ _ := hN1.le
  have hbase2_lt : 1 - ib ^ 2 < 1 := by have : 0 < ib ^ 2 := by positivity
                                        linarith
  have hbase2_ge : 0 ≤ 1 - ib ^ 2 := by
    have : ib ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hib0.le hib1 2
    nlinarith
  have hpos2 : 0 < δ ^ 4 / 2 * ((p : ℝ) ^ N1)⁻¹ / 2 := by positivity
  obtain ⟨N2, hN2⟩ := exists_pow_lt_of_lt_one hpos2 hbase2_lt
  have hR2 : (1 - ib ^ 2) ^ (N2 + 1) ≤ δ ^ 4 / 2 * ((p : ℝ) ^ N1)⁻¹ / 2 := by
    calc _ ≤ (1 - ib ^ 2) ^ N2 := pow_le_pow_of_le_one hbase2_ge hbase2_lt.le (Nat.le_succ N2)
      _ ≤ _ := hN2.le
  have hpos3 : 0 < δ ^ 4 / 2 * ((p : ℝ) ^ N1)⁻¹ / 2 * ((p : ℝ) ^ N2)⁻¹ := by positivity
  have hpinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  obtain ⟨N3, hN3⟩ := exists_pow_lt_of_lt_one hpos3 hpinv
  refine ⟨N1, N2, N3, hR1, hR2, ?_⟩
  rw [← inv_pow]
  exact hN3.le


/-- **One CRT peel stage for integer cubic data** (`r = p q`, `p` prime, `gcd(p,q)=1`, `r ≤ b`).
Digit bias `δ` of `e(Q/r)` gives an integer `w` with `p ∣ w`, `w ≡ 1 (mod q)`, and a family of
integer cubics `B' u` (cubic coefficients `w ·` those of `Q`) with
`e(Q(x)/r) = ∑_u c(u) e(B'_u(x)/r)` on every digit vector, `∑ ‖c‖ = r^R`, `R ≤ 9(a+1)`. -/
theorem stage_crt {p q n b : ℕ} [Fact p.Prime] [NeZero q] (hr : p * q ≠ 0)
    (hpq : Nat.Coprime p q) (hrb : p * q ≤ b) (B : CubData n) (δ : ℝ) (hδ : 0 ≤ δ)
    (hbias : δ * (b : ℝ) ^ n ≤
      ‖∑ x : Fin n → Fin b, ee (((B.eval (dv x) : ℤ) : ℝ) / ((p * q : ℕ) : ℝ))‖)
    (R₁ R₂ a : ℕ)
    (hR₁ : ((1 - ((p * q : ℕ) : ℝ) * (1 / (b : ℝ)) ^ 4) +
      ((p * q : ℕ) : ℝ) * (1 / (b : ℝ)) ^ 4 * (1 - (1 / (b : ℝ)) ^ 4)) ^ (R₁ + 1) ≤ δ ^ 4 / 2)
    (hR₂ : (1 - (1 / (b : ℝ)) ^ 2) ^ (R₂ + 1) ≤ δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2)
    (ha : ((p : ℝ) ^ a)⁻¹ ≤ δ ^ 4 / 2 * ((p : ℝ) ^ R₁)⁻¹ / 2 * ((p : ℝ) ^ R₂)⁻¹) :
    ∃ (w : ℤ) (R : ℕ) (B' : ((Fin R → ZMod (p * q)) × (Fin R → ZMod (p * q))) → CubData n),
      R ≤ 9 * (a + 1) ∧ (p : ℤ) ∣ w ∧ (∀ u i j k, (B' u).A3 i j k = w * B.A3 i j k) ∧
      ∀ x : Fin n → Fin b,
        (ZMod.stdAddChar ((B.eval (dv x) : ℤ) : ZMod (p * q)) : ℂ) =
          ∑ u : (Fin R → ZMod (p * q)) × (Fin R → ZMod (p * q)),
            ((((p * q : ℕ) : ℂ) ^ R)⁻¹ * ∏ j, (ZMod.stdAddChar (-(u.1 j * u.2 j)) : ℂ)) *
              (ZMod.stdAddChar (((B' u).eval (dv x) : ℤ) : ZMod (p * q)) : ℂ) := by
  haveI : NeZero (p * q) := ⟨hr⟩
  obtain ⟨R, F0, AA, BB, C', hR, hF0, hAA, hBB, hid, -⟩ :=
    digit_cubic_peel_stage hr hrb B.A3 B.A2 B.A1 B.A0 δ hδ hbias R₁ R₂ a hR₁ hR₂ ha
  have hcop : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hpq
  obtain ⟨u0, v0, huv⟩ := hcop
  -- w = u0 * p, e = v0 * q, w + e = 1
  let Lst : (Fin R → ZMod (p * q)) × (Fin R → ZMod (p * q)) → (Fin n → ℤ) → ℤ := fun st z =>
    (v0 * q) * F0 z + ∑ j, (((st.1 j).val : ℤ) * ((v0 * q) * AA j z) + ((st.2 j).val : ℤ) * BB j z)
  have hLq : ∀ st, IsQuadZ (Lst st) := by
    intro st
    have h1 : IsQuadZ (fun z => (v0 * q) * F0 z) := IsQuadZ.smul' _ hF0
    have h2 : ∀ j, IsQuadZ (fun z => ((st.1 j).val : ℤ) * ((v0 * q) * AA j z) +
        ((st.2 j).val : ℤ) * BB j z) := fun j =>
      IsQuadZ.add' (IsQuadZ.smul' _ (IsQuadZ.smul' _ (hAA j).toQuad)) (IsQuadZ.smul' _ (hBB j))
    exact IsQuadZ.add' h1 (IsQuadZ.sum' h2)
  choose B' hB'A3 hB'eval using fun st =>
    exists_cubData_smul_add_quad (u0 * p) B (hLq st)
  refine ⟨u0 * p, R, B', hR, Dvd.intro_left _ rfl, hB'A3, fun x => ?_⟩
  have hid' : B.eval (dv x) = F0 (dv x) + ∑ j, AA j (dv x) * BB j (dv x) + (p : ℤ) * C' (dv x) :=
    hid (dv x)
  have hsplit : ((B.eval (dv x) : ℤ) : ZMod (p * q)) =
      (((u0 * p) * B.eval (dv x) : ℤ) : ZMod (p * q)) +
        (((v0 * q) * B.eval (dv x) : ℤ) : ZMod (p * q)) := by
    rw [← Int.cast_add, ← add_mul, huv, one_mul]
  have key := peel_stage (X := Fin n → Fin b) (m := p * q) (p := p) (q := q) (R := R) rfl
    (fun x => (v0 * q) * B.eval (dv x)) (fun x => (v0 * q) * F0 (dv x))
    (fun x => (v0 * q) * C' (dv x)) (fun j x => (v0 * q) * AA j (dv x))
    (fun j x => BB j (dv x)) (fun x => by
      rw [show B.eval (dv x) = F0 (dv x) + ∑ j, AA j (dv x) * BB j (dv x) + (p : ℤ) * C' (dv x)
        from hid (dv x)]
      rw [mul_add, mul_add, Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun j _ => by ring : ∀ j ∈ Finset.univ,
        (v0 * (q : ℤ)) * (AA j (dv x) * BB j (dv x)) = (v0 * q * AA j (dv x)) * BB j (dv x))]
      ring) x
  have hrem : ((((v0 * q) * C' (dv x) : ℤ)) : ZMod q) = 0 := by
    push_cast
    simp
  simp only [hrem, AddChar.map_zero_eq_one, one_mul] at key
  rw [hsplit, AddChar.map_add_eq_mul, key, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hL : (((B' (s, t)).eval (dv x) : ℤ) : ZMod (p * q)) =
      (((u0 * p) * B.eval (dv x) : ℤ) : ZMod (p * q)) +
        ((((v0 * q) * F0 (dv x) : ℤ) : ZMod (p * q)) +
        ∑ j, (s j * ((((v0 * q) * AA j (dv x) : ℤ)) : ZMod (p * q)) +
          t j * ((BB j (dv x) : ℤ) : ZMod (p * q)))) := by
    rw [hB'eval (s, t) (dv x)]
    simp only [Lst]
    push_cast
    simp
  rw [hL]
  simp only [AddChar.map_add_eq_mul]
  ring


lemma norm_stdAddChar' {m : ℕ} [NeZero m] (j : ZMod m) : ‖(ZMod.stdAddChar j : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

/-- The coefficients of a Schmidt phase expansion have total mass `m^R`. -/
lemma coef_mass {m R : ℕ} [NeZero m] :
    ∑ u : (Fin R → ZMod m) × (Fin R → ZMod m),
      ‖(((m : ℂ) ^ R)⁻¹ * ∏ j, (ZMod.stdAddChar (-(u.1 j * u.2 j)) : ℂ))‖ = (m : ℝ) ^ R := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have h1 : ∀ u : (Fin R → ZMod m) × (Fin R → ZMod m),
      ‖(((m : ℂ) ^ R)⁻¹ * ∏ j, (ZMod.stdAddChar (-(u.1 j * u.2 j)) : ℂ))‖ = ((m : ℝ) ^ R)⁻¹ := by
    intro u
    rw [norm_mul, norm_inv, norm_pow, norm_prod]
    simp
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Fintype.card_prod]
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  field_simp

theorem iterate_peel (r b : ℕ) [NeZero r] (hsq : Squarefree r) (hrb : r ≤ b) :
    ∀ (ps : List ℕ), (∀ p ∈ ps, p.Prime ∧ p ∣ r) → ps.Nodup → ∀ ε : ℝ, 0 < ε →
    ∃ M : ℝ, ∀ (n : ℕ) (B : CubData n), ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ)
      (D : ι → CubData n) (f : ι → ℤ),
      (∀ i, ∀ p ∈ ps, (p : ℤ) ∣ f i) ∧
      (∀ i u v w, (D i).A3 u v w = f i * B.A3 u v w) ∧ ∑ i, ‖c i‖ ≤ M ∧
      ‖boxSum r b n B - ∑ i, c i * boxSum r b n (D i)‖ ≤ ε * (b : ℝ) ^ n := by
  intro ps
  induction ps with
  | nil =>
    intro _ _ ε hε
    refine ⟨1, fun n B => ⟨Unit, inferInstance, fun _ => 1, fun _ => B, fun _ => 1, ?_, ?_, ?_, ?_⟩⟩
    · simp
    · simp
    · simp
    · simp; positivity
  | cons p tl ih =>
    intro hps hnd ε hε
    obtain ⟨hp, q, hq⟩ := hps p List.mem_cons_self
    subst hq
    haveI : Fact p.Prime := ⟨hp⟩
    have hpq : Nat.Coprime p q := (Nat.squarefree_mul_iff.mp hsq).1
    have hr0 : p * q ≠ 0 := NeZero.ne _
    haveI : NeZero q := ⟨fun h => hr0 (by simp [h])⟩
    have ih' := ih (fun p' hp' => hps p' (List.mem_cons_of_mem _ hp')) (List.nodup_cons.mp hnd).2
    have hδ : 0 < ε / 2 := by positivity
    obtain ⟨R₁, R₂, a, h1, h2, h3⟩ :=
      stage_params_exist hp.two_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) hrb hδ
    set M0 : ℝ := ((p * q : ℕ) : ℝ) ^ (9 * (a + 1)) with hM0
    have hr1 : (1 : ℝ) ≤ ((p * q : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr0
    have hM0pos : 1 ≤ M0 := one_le_pow₀ hr1
    obtain ⟨Mt, hMt⟩ := ih' (ε / (2 * M0)) (by positivity)
    have hMt0 : 0 ≤ Mt := by
      obtain ⟨ι, hι, c, D, f, -, -, hm, -⟩ := hMt 0 ⟨fun _ _ _ => 0, fun _ _ => 0, fun _ => 0, 0⟩
      exact le_trans (Finset.sum_nonneg fun i _ => norm_nonneg _) hm
    refine ⟨M0 * Mt, fun n B => ?_⟩
    by_cases hb : (ε / 2) * (b : ℝ) ^ n ≤ ‖boxSum (p * q) b n B‖
    · have hbias : (ε / 2) * (b : ℝ) ^ n ≤
          ‖∑ x : Fin n → Fin b, ee (((B.eval (dv x) : ℤ) : ℝ) / ((p * q : ℕ) : ℝ))‖ := by
        have : ∑ x : Fin n → Fin b, ee (((B.eval (dv x) : ℤ) : ℝ) / ((p * q : ℕ) : ℝ)) =
            boxSum (p * q) b n B := by
          unfold boxSum
          exact Finset.sum_congr rfl fun x _ => ee_intCast_div (p * q) _
        rw [this]; exact hb
      obtain ⟨w, R, B', hR, hw, hA3, hid⟩ :=
        stage_crt hr0 hpq hrb B (ε / 2) hδ.le hbias R₁ R₂ a h1 h2 h3
      choose ι' hι c' D' f' hf' hD'A3 hmass herr using fun u => hMt n (B' u)
      haveI : ∀ u, Fintype (ι' u) := hι
      have hmass' : ∀ u, ∑ i, ‖c' u i‖ ≤ Mt := fun u => by convert hmass u
      have herr' : ∀ u, ‖boxSum (p * q) b n (B' u) - ∑ i, c' u i * boxSum (p * q) b n (D' u i)‖ ≤
          ε / (2 * M0) * (b : ℝ) ^ n := fun u => by convert herr u
      let c : ((Fin R → ZMod (p * q)) × (Fin R → ZMod (p * q))) → ℂ := fun u =>
        (((p * q : ℕ) : ℂ) ^ R)⁻¹ * ∏ j, (ZMod.stdAddChar (-(u.1 j * u.2 j)) : ℂ)
      have hcm : ∑ u, ‖c u‖ = ((p * q : ℕ) : ℝ) ^ R := coef_mass
      have hcM : ((p * q : ℕ) : ℝ) ^ R ≤ M0 := pow_le_pow_right₀ hr1 hR
      have hsum : boxSum (p * q) b n B = ∑ u, c u * boxSum (p * q) b n (B' u) := by
        unfold boxSum
        rw [Finset.sum_congr rfl (fun x _ => hid x), Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
      refine ⟨(Σ u, ι' u), inferInstance, fun v => c v.1 * c' v.1 v.2, fun v => D' v.1 v.2,
        fun v => f' v.1 v.2 * w, ?_, ?_, ?_, ?_⟩
      · intro v p' hp'
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact dvd_mul_of_dvd_right hw _
        · exact dvd_mul_of_dvd_left (hf' v.1 v.2 p' hp') _
      · intro v u1 u2 u3
        rw [hD'A3, hA3, mul_assoc]
      · rw [Fintype.sum_sigma]
        calc ∑ u, ∑ i, ‖c u * c' u i‖
            = ∑ u, ‖c u‖ * ∑ i, ‖c' u i‖ := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => norm_mul _ _
          _ ≤ ∑ u, ‖c u‖ * Mt :=
              Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hmass' u) (norm_nonneg _)
          _ = (∑ u, ‖c u‖) * Mt := by rw [Finset.sum_mul]
          _ ≤ M0 * Mt := by rw [hcm]; exact mul_le_mul_of_nonneg_right hcM hMt0
      · rw [Fintype.sum_sigma]
        have e1 : boxSum (p * q) b n B - ∑ u, ∑ i, c u * c' u i * boxSum (p * q) b n (D' u i) =
            ∑ u, c u * (boxSum (p * q) b n (B' u) - ∑ i, c' u i * boxSum (p * q) b n (D' u i)) := by
          rw [hsum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [mul_sub, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
        calc ‖boxSum (p * q) b n B - ∑ u, ∑ i, c u * c' u i * boxSum (p * q) b n (D' u i)‖
            = ‖∑ u, c u * (boxSum (p * q) b n (B' u) -
                ∑ i, c' u i * boxSum (p * q) b n (D' u i))‖ := by rw [e1]
          _ ≤ ∑ u, ‖c u‖ * (ε / (2 * M0) * (b : ℝ) ^ n) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (herr' u) (norm_nonneg _)
          _ = ((p * q : ℕ) : ℝ) ^ R * (ε / (2 * M0) * (b : ℝ) ^ n) := by
              rw [← Finset.sum_mul, hcm]
          _ ≤ M0 * (ε / (2 * M0) * (b : ℝ) ^ n) := by
              apply mul_le_mul_of_nonneg_right hcM; positivity
          _ = ε / 2 * (b : ℝ) ^ n := by field_simp
          _ ≤ ε * (b : ℝ) ^ n := by
              apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · refine ⟨Empty, inferInstance, fun e => e.elim, fun e => e.elim, fun e => e.elim,
        ?_, ?_, ?_, ?_⟩
      · intro e; exact e.elim
      · intro e; exact e.elim
      · simp; positivity
      · simp
        have := lt_of_not_ge hb
        have hb0 : (0 : ℝ) ≤ (b : ℝ) ^ n := by positivity
        nlinarith


/-- Cubic coefficients divisible by `r` do not change the phase mod `r`. -/
lemma boxSum_A3_reduce (r b n : ℕ) [NeZero r] (D : CubData n)
    (h : ∀ i j k, (r : ℤ) ∣ D.A3 i j k) :
    boxSum r b n D = boxSum r b n { D with A3 := fun _ _ _ => 0 } := by
  unfold boxSum
  refine Finset.sum_congr rfl fun x _ => ?_
  have this : ∀ i j k, ((D.A3 i j k : ℤ) : ZMod r) = 0 := fun i j k =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr (h i j k)
  have hz : ((D.eval (dv x) : ℤ) : ZMod r) =
      ((({ D with A3 := fun _ _ _ => 0 } : CubData n).eval (dv x) : ℤ) : ZMod r) := by
    simp only [CubData.eval, cubQ]
    push_cast
    simp [this]
  rw [hz]

/-- **Degree 3 to degree 2 at the level of digit-box sums (squarefree `r ≤ b`).** For every
`ε > 0` there is a constant `M = M(r, b, ε)`, independent of `n`, such that for every integer cubic
`B` on `ℤ^n` the box sum `∑_{x ∈ [0,b)^n} e(B(x)/r)` is within `ε b^n` of a combination of box sums
of integer **quadratics** (cubic part `0`) with total coefficient mass `≤ M`. -/
theorem cubic_box_sum_to_quadratic (r b : ℕ) [NeZero r] (hsq : Squarefree r) (hrb : r ≤ b)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, ∀ (n : ℕ) (B : CubData n), ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ)
      (D : ι → CubData n), (∀ i u v w, (D i).A3 u v w = 0) ∧ ∑ i, ‖c i‖ ≤ M ∧
      ‖boxSum r b n B - ∑ i, c i * boxSum r b n (D i)‖ ≤ ε * (b : ℝ) ^ n := by
  have hr0 : r ≠ 0 := NeZero.ne r
  have hnd : r.primeFactorsList.Nodup := (Nat.squarefree_iff_nodup_primeFactorsList hr0).mp hsq
  obtain ⟨M, hM⟩ := iterate_peel r b hsq hrb r.primeFactorsList
    (fun p hp => (Nat.mem_primeFactorsList hr0).mp hp) hnd ε hε
  refine ⟨M, fun n B => ?_⟩
  obtain ⟨ι, hι, c, D, f, hf, hA3, hmass, herr⟩ := hM n B
  have hrf : ∀ i, (r : ℤ) ∣ f i := by
    intro i
    rw [Int.natCast_dvd]
    have := Finset.prod_primes_dvd (s := r.primeFactors) (f i).natAbs
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
      (fun p hp => by
        rw [← Int.natCast_dvd]
        exact hf i p ((Nat.mem_primeFactorsList hr0).mpr
          ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩))
    rwa [Nat.prod_primeFactors_of_squarefree hsq] at this
  refine ⟨ι, hι, c, fun i => { D i with A3 := fun _ _ _ => 0 }, fun i u v w => rfl, hmass, ?_⟩
  have : ∀ i, boxSum r b n (D i) = boxSum r b n { D i with A3 := fun _ _ _ => 0 } := fun i =>
    boxSum_A3_reduce r b n (D i) fun u v w => by rw [hA3]; exact Dvd.dvd.mul_right (hrf i) _
  simp only [← this]
  exact herr

end Q12409

#print axioms Q12409.stage_crt
#print axioms Q12409.iterate_peel
#print axioms Q12409.cubic_box_sum_to_quadratic
