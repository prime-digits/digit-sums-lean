import Mathlib

/-!
# Type I foundations: Walsh signs have small cyclic Gowers norms (lem:walsh)

P1.tex l.383, `lem:walsh`: for a Walsh sign of weight `w` on a binary word of
length `m`, its cyclic `U^s` norm on `ℤ/2^mℤ` is at most `C_s e^{-c_s w}`.
-/

open Finset BigOperators

namespace DigitSums.H1.TypeI

/-! ### Independence of functions of disjoint coordinate blocks -/

section Indep

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Mixing two configurations: `W`-coordinates from `z`, the others from `z'`. -/
def mixW (W : Finset ι) (z z' : ι → κ) : ι → κ := fun i => if i ∈ W then z i else z' i

lemma sum_mul_sum_of_indep (W : Finset ι) (f g : (ι → κ) → ℝ)
    (hf : ∀ z z', (∀ i ∈ W, z i = z' i) → f z = f z')
    (hg : ∀ z z', (∀ i ∉ W, z i = z' i) → g z = g z') :
    (∑ z, f z) * (∑ z, g z) = (Fintype.card (ι → κ) : ℝ) * ∑ z, f z * g z := by
  rw [Finset.sum_mul_sum]
  -- the map `(z, z') ↦ (mix z z', mix z' z)` is an involution of pairs
  let Φ : (ι → κ) × (ι → κ) → (ι → κ) × (ι → κ) :=
    fun p => (mixW W p.1 p.2, mixW W p.2 p.1)
  have hΦ : Function.Involutive Φ := by
    intro p
    ext i <;> simp only [Φ, mixW] <;> split_ifs <;> rfl
  have h1 : ∀ p : (ι → κ) × (ι → κ), f p.1 * g p.2 = f (Φ p).1 * g (Φ p).1 := by
    intro p
    congr 1
    · apply hf; intro i hi; simp [Φ, mixW, hi]
    · apply hg; intro i hi; simp [Φ, mixW, hi]
  calc ∑ z, ∑ z', f z * g z' = ∑ p : (ι → κ) × (ι → κ), f p.1 * g p.2 :=
        (Fintype.sum_prod_type' _).symm
    _ = ∑ p : (ι → κ) × (ι → κ), f (Φ p).1 * g (Φ p).1 := Finset.sum_congr rfl (fun p _ => h1 p)
    _ = ∑ p : (ι → κ) × (ι → κ), f p.1 * g p.1 :=
        Equiv.sum_comp (hΦ.toPerm Φ) (fun p : (ι → κ) × (ι → κ) => f p.1 * g p.1)
    _ = ∑ z : ι → κ, ∑ _z' : ι → κ, f z * g z :=
        Fintype.sum_prod_type' (fun (z _z' : ι → κ) => f z * g z)
    _ = _ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Product formula for coordinatewise products. -/
lemma sum_prod_coord (φ : ι → κ → ℝ) :
    ∑ z : ι → κ, ∏ i, φ i (z i) = ∏ i, ∑ c, φ i c :=
  (Fintype.prod_sum φ).symm

end Indep

/-! ### Binary words -/

/-- The number with binary digits `d`. -/
def num {m : ℕ} (d : Fin m → Fin 2) : ℕ := ∑ i, (d i : ℕ) * 2 ^ (i : ℕ)

lemma num_eq {m : ℕ} (d : Fin m → Fin 2) : num d = (finFunctionFinEquiv d : ℕ) := by
  rw [finFunctionFinEquiv_apply]; rfl

lemma num_lt {m : ℕ} (d : Fin m → Fin 2) : num d < 2 ^ m := by
  rw [num_eq]; exact (finFunctionFinEquiv d).isLt

lemma digit_eq {m : ℕ} (d : Fin m → Fin 2) (i : Fin m) : (d i : ℕ) = num d / 2 ^ (i : ℕ) % 2 := by
  have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv d) i
  rw [Equiv.symm_apply_apply] at this
  rw [this, num_eq]

lemma testBit_num {m : ℕ} (d : Fin m → Fin 2) (i : Fin m) :
    (num d).testBit i = decide (d i = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, ← digit_eq]
  congr 1
  apply propext
  constructor
  · intro h; exact Fin.ext (by simpa using h)
  · intro h; rw [h]; rfl

lemma testBit_num_ge {m : ℕ} (d : Fin m → Fin 2) {i : ℕ} (hi : m ≤ i) :
    (num d).testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (num_lt d) (Nat.pow_le_pow_right (by norm_num) hi))

/-- Binary words of length `m` are the cyclic group `ℤ/2^mℤ`. -/
def wordEquiv (m : ℕ) : (Fin m → Fin 2) ≃ ZMod (2 ^ m) where
  toFun d := (num d : ZMod (2 ^ m))
  invFun a := finFunctionFinEquiv.symm ⟨a.val, ZMod.val_lt a⟩
  left_inv d := by
    apply finFunctionFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    ext
    simp only
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (num_lt d), num_eq]
  right_inv a := by
    change ((num (finFunctionFinEquiv.symm ⟨a.val, ZMod.val_lt a⟩) : ℕ) : ZMod (2 ^ m)) = a
    rw [num_eq, Equiv.apply_symm_apply]
    exact ZMod.natCast_zmod_val a

lemma wordEquiv_apply {m : ℕ} (d : Fin m → Fin 2) : wordEquiv m d = (num d : ZMod (2 ^ m)) := rfl


/-! ### Cyclic Gowers norms and Walsh signs -/

/-- Complex conjugation applied `k` times. -/
def cjPow (k : ℕ) (z : ℂ) : ℂ := if Even k then z else (starRingEnd ℂ) z

/-- The cyclic Gowers `U^s` average of `F` on a finite abelian group `G`:
`𝔼_{x,h} ∏_{ω ∈ {0,1}^s} C^{|ω|} F(x + ω·h)`. -/
noncomputable def gowersAvg {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) (F : G → ℂ) : ℂ :=
  𝔼 x : G, 𝔼 h : Fin s → G, ∏ ω : Fin s → Bool,
    cjPow (univ.filter (fun ℓ => ω ℓ = true)).card (F (x + ∑ ℓ, if ω ℓ then h ℓ else 0))

/-- The cyclic Gowers `U^s` norm: the `2^{-s}` power of the (nonnegative real) Gowers
average (P1.tex l.358--365, one word). -/
noncomputable def gowersU {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) (F : G → ℂ) : ℝ :=
  ‖gowersAvg s F‖ ^ ((1 : ℝ) / 2 ^ s)

/-- The Walsh sign `(-1)^{Σ_{i∈S} x_i}` on a binary word `x ∈ ℤ/2^mℤ` (`x_i` its binary digits). -/
def walshSign (m : ℕ) (S : Finset ℕ) (x : ZMod (2 ^ m)) : ℂ :=
  ∏ i ∈ S, if x.val.testBit i then -1 else 1

/-- Real sign of a bit. -/
def sg (b : Bool) : ℝ := if b then -1 else 1

lemma sg_xor (u v : Bool) : sg (xor u v) = sg u * sg v := by
  cases u <;> cases v <;> simp [sg]

lemma sg_sq (u : Bool) : sg u * sg u = 1 := by cases u <;> simp [sg]

lemma abs_sg (u : Bool) : |sg u| = 1 := by cases u <;> simp [sg]

section Config

variable {m s : ℕ}

/-- The word `x` of a bit configuration. -/
def xNum (z : Fin m → Fin (s + 1) → Fin 2) : ℕ := num (fun i => z i 0)

/-- The step `h_ℓ` of a bit configuration. -/
def hNum (z : Fin m → Fin (s + 1) → Fin 2) (ℓ : Fin s) : ℕ := num (fun i => z i ℓ.succ)

/-- The vertex `x + ω·h` as an integer (before reduction modulo `2^m`). -/
def Nv (z : Fin m → Fin (s + 1) → Fin 2) (ω : Fin s → Bool) : ℕ :=
  xNum z + ∑ ℓ, if ω ℓ then hNum z ℓ else 0

/-- The Gowers integrand of a Walsh sign in bit coordinates. -/
noncomputable def Jr (S : Finset ℕ) (z : Fin m → Fin (s + 1) → Fin 2) : ℝ :=
  ∏ ω : Fin s → Bool, ∏ i ∈ S, sg ((Nv z ω).testBit i)

lemma abs_Jr (S : Finset ℕ) (z : Fin m → Fin (s + 1) → Fin 2) : |Jr S z| = 1 := by
  unfold Jr
  rw [Finset.abs_prod]
  refine Finset.prod_eq_one (fun ω _ => ?_)
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one (fun i _ => abs_sg _)

/-- The coordinate change from bits to `(x, h)`. -/
def cfgEquiv (m s : ℕ) :
    (Fin m → Fin (s + 1) → Fin 2) ≃ ZMod (2 ^ m) × (Fin s → ZMod (2 ^ m)) :=
  (Equiv.piComm _).trans ((Equiv.piCongrRight fun _ => wordEquiv m).trans
    (Fin.consEquiv (fun _ => ZMod (2 ^ m))).symm)

lemma cfgEquiv_apply (z : Fin m → Fin (s + 1) → Fin 2) :
    cfgEquiv m s z = ((xNum z : ZMod (2 ^ m)), fun ℓ => (hNum z ℓ : ZMod (2 ^ m))) := rfl

lemma gowersAvg_walsh (S : Finset ℕ) (hS : S ⊆ range m) :
    gowersAvg s (walshSign m S) = ((𝔼 z : Fin m → Fin (s + 1) → Fin 2, Jr S z : ℝ) : ℂ) := by
  unfold gowersAvg
  rw [← Finset.expect_product', Finset.univ_product_univ]
  rw [Fintype.expect_equiv (cfgEquiv m s).symm
    (fun p : ZMod (2 ^ m) × (Fin s → ZMod (2 ^ m)) => ∏ ω : Fin s → Bool,
      cjPow (univ.filter (fun ℓ => ω ℓ = true)).card
        (walshSign m S (p.1 + ∑ ℓ, if ω ℓ then p.2 ℓ else 0)))
    (fun z => ((Jr S z : ℝ) : ℂ))]
  · push_cast; rfl
  intro p
  obtain ⟨z, rfl⟩ := (cfgEquiv m s).surjective p
  rw [Equiv.symm_apply_apply, cfgEquiv_apply]
  unfold Jr
  push_cast
  refine Finset.prod_congr rfl (fun ω _ => ?_)
  have hval : ((xNum z : ZMod (2 ^ m)) + ∑ ℓ, if ω ℓ then (hNum z ℓ : ZMod (2 ^ m)) else 0)
      = ((Nv z ω : ℕ) : ZMod (2 ^ m)) := by
    unfold Nv; push_cast; rfl
  rw [hval]
  have hw : walshSign m S ((Nv z ω : ℕ) : ZMod (2 ^ m)) =
      ((∏ i ∈ S, sg ((Nv z ω).testBit i) : ℝ) : ℂ) := by
    unfold walshSign
    push_cast
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have him : i < m := Finset.mem_range.mp (hS hi)
    rw [ZMod.val_natCast, Nat.testBit_mod_two_pow]
    simp only [him, decide_true, Bool.true_and, sg]
    split_ifs <;> simp
  rw [hw]
  unfold cjPow
  split_ifs
  · push_cast; rfl
  · rw [Complex.conj_ofReal]; push_cast; rfl

end Config

/-! ### Bit arithmetic of one window -/

lemma bits_window (Q q u r a c i : ℕ) (hq : q ≤ 1) (hu : u < 2 ^ c) (hr : r < 2 ^ a) :
    (2 ^ a * (2 ^ (c + 2) * Q + (2 ^ c * (q + 1) + u)) + r).testBit i =
      xor ((2 ^ a * (2 ^ (c + 2) * Q + (2 ^ c * q + u)) + r).testBit i)
        (decide (i = a + c ∨ (q = 1 ∧ i = a + c + 1))) := by
  have hc2 : 2 ^ (c + 2) = 4 * 2 ^ c := by rw [pow_add]; ring
  have h1 : 2 ^ c * (q + 1) + u < 2 ^ (c + 2) := by
    rw [hc2]; have : 2 ^ c * (q + 1) ≤ 2 ^ c * 2 := Nat.mul_le_mul_left _ (by omega)
    omega
  have h0 : 2 ^ c * q + u < 2 ^ (c + 2) := by
    rw [hc2]; have : 2 ^ c * q ≤ 2 ^ c * 1 := Nat.mul_le_mul_left _ hq
    omega
  rw [Nat.testBit_two_pow_mul_add _ hr, Nat.testBit_two_pow_mul_add _ hr]
  by_cases hia : i < a
  · simp only [hia, ite_true]
    have : ¬ (i = a + c ∨ (q = 1 ∧ i = a + c + 1)) := by omega
    simp [this]
  simp only [hia, ite_false]
  rw [Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h0]
  by_cases hib : i - a < c + 2
  · simp only [hib, ite_true]
    rw [Nat.testBit_two_pow_mul_add _ hu, Nat.testBit_two_pow_mul_add _ hu]
    by_cases hic : i - a < c
    · simp only [hic, ite_true]
      have : ¬ (i = a + c ∨ (q = 1 ∧ i = a + c + 1)) := by omega
      simp [this]
    · simp only [hic, ite_false]
      have hj : i - a - c = 0 ∨ i - a - c = 1 := by omega
      have hq' : q = 0 ∨ q = 1 := by omega
      rcases hj with hj | hj <;> rcases hq' with rfl | rfl <;> rw [hj]
      · have : i = a + c := by omega
        simp [this]
      · have : i = a + c := by omega
        simp [this]
      · have : ¬ (i = a + c ∨ (0 = 1 ∧ i = a + c + 1)) := by omega
        rw [decide_eq_false this]
        decide
      · have : i = a + c ∨ (1 = 1 ∧ i = a + c + 1) := Or.inr ⟨rfl, by omega⟩
        rw [decide_eq_true this]
        decide
  · simp only [hib, ite_false]
    have : ¬ (i = a + c ∨ (q = 1 ∧ i = a + c + 1)) := by omega
    simp [this]

/-- Adding `2^{a+c}` to `N` whose window `[a, a+c+2)` holds a value `V < 2^{c+1}` flips
bit `a+c`, and flips bit `a+c+1` exactly when `V ≥ 2^c`. -/
lemma flip_bits (N a c i : ℕ) (hV : N / 2 ^ a % 2 ^ (c + 2) < 2 ^ (c + 1)) :
    (N + 2 ^ (a + c)).testBit i = xor (N.testBit i)
      (decide (i = a + c ∨ (2 ^ c ≤ N / 2 ^ a % 2 ^ (c + 2) ∧ i = a + c + 1))) := by
  set V := N / 2 ^ a % 2 ^ (c + 2) with hVdef
  have hc1 : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [pow_succ]; ring
  have hq : V / 2 ^ c ≤ 1 := by
    have : V / 2 ^ c < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by omega)
    omega
  have hq1 : (V / 2 ^ c = 1) ↔ 2 ^ c ≤ V := by
    constructor
    · intro h; have := Nat.div_mul_le_self V (2 ^ c); rw [h] at this; omega
    · intro h; have : 1 ≤ V / 2 ^ c := (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)
      omega
  have hN : N = 2 ^ a * (2 ^ (c + 2) * (N / 2 ^ a / 2 ^ (c + 2)) +
      (2 ^ c * (V / 2 ^ c) + V % 2 ^ c)) + N % 2 ^ a := by
    rw [Nat.div_add_mod V, hVdef, Nat.div_add_mod, Nat.div_add_mod]
  have hN' : N + 2 ^ (a + c) = 2 ^ a * (2 ^ (c + 2) * (N / 2 ^ a / 2 ^ (c + 2)) +
      (2 ^ c * (V / 2 ^ c + 1) + V % 2 ^ c)) + N % 2 ^ a := by
    conv_lhs => rw [hN]
    rw [pow_add]; ring
  rw [hN', bits_window _ _ _ _ _ _ _ hq (Nat.mod_lt _ (by positivity))
    (Nat.mod_lt _ (by positivity)), ← hN]
  simp only [hq1]


lemma window_arith {K s car G C : ℕ} (hKs : K ≤ s) (hcar : car ≤ K) (hsg : s < G)
    (hgc : s * G + G ≤ C) :
    (C - s * G) + K * G + car < 2 * C ∧ (C ≤ (C - s * G) + K * G + car ↔ K = s) := by
  have h1 : K * G ≤ s * G := Nat.mul_le_mul_right _ hKs
  have h2 : K < s → K * G + G ≤ s * G := fun h => by
    have := Nat.mul_le_mul_right G (show K + 1 ≤ s by omega)
    rw [add_mul, one_mul] at this; exact this
  have h3 : K = s → K * G = s * G := fun h => by rw [h]
  generalize K * G = KG at *
  generalize s * G = SG at *
  refine ⟨by omega, ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hne
    have := h2 (by omega)
    omega
  · have := h3 h
    omega

/-- Window arithmetic at one vertex of the cube: with the base `2^c - s 2^g` in the window of
`x` and the step `2^g` in the window of every `h_ℓ`, the window of `x + ω·h` lies below
`2^{c+1}` and reaches `2^c` exactly at the full vertex (no carry leaves the window). -/
lemma vertex_window {s : ℕ} (a c g : ℕ) (hsg : s < 2 ^ g) (hgc : s * 2 ^ g + 2 ^ g ≤ 2 ^ c)
    (x : ℕ) (hs : Fin s → ℕ) (hx : x / 2 ^ a % 2 ^ (c + 2) = 2 ^ c - s * 2 ^ g)
    (hh : ∀ ℓ, hs ℓ / 2 ^ a % 2 ^ (c + 2) = 2 ^ g) (ω : Fin s → Bool) :
    (x + ∑ ℓ, if ω ℓ then hs ℓ else 0) / 2 ^ a % 2 ^ (c + 2) < 2 ^ (c + 1) ∧
    (2 ^ c ≤ (x + ∑ ℓ, if ω ℓ then hs ℓ else 0) / 2 ^ a % 2 ^ (c + 2) ↔ ∀ ℓ, ω ℓ = true) := by
  set A := univ.filter (fun ℓ => ω ℓ = true) with hA
  have hsum : (∑ ℓ, if ω ℓ then hs ℓ else 0) = ∑ ℓ ∈ A, hs ℓ := by
    rw [hA, Finset.sum_filter]
  have hdec : ∀ y : ℕ, y = 2 ^ a * (2 ^ (c + 2) * (y / 2 ^ a / 2 ^ (c + 2)) +
      y / 2 ^ a % 2 ^ (c + 2)) + y % 2 ^ a := by
    intro y; rw [Nat.div_add_mod, Nat.div_add_mod]
  set Qx := x / 2 ^ a / 2 ^ (c + 2)
  set Q : Fin s → ℕ := fun ℓ => hs ℓ / 2 ^ a / 2 ^ (c + 2)
  set R := x % 2 ^ a + ∑ ℓ ∈ A, hs ℓ % 2 ^ a with hR
  set K := A.card with hK
  have hKs : K ≤ s := by
    rw [hK]; exact (Finset.card_le_univ _).trans (by simp)
  have hRlt : R < (K + 1) * 2 ^ a := by
    have h1 : ∑ ℓ ∈ A, hs ℓ % 2 ^ a ≤ ∑ _ℓ ∈ A, (2 ^ a - 1) :=
      Finset.sum_le_sum (fun ℓ _ => Nat.le_sub_one_of_lt (Nat.mod_lt _ (by positivity)))
    rw [Finset.sum_const, smul_eq_mul] at h1
    have h2 : x % 2 ^ a < 2 ^ a := Nat.mod_lt _ (by positivity)
    have h3 : K * (2 ^ a - 1) ≤ K * 2 ^ a := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h4 : (K + 1) * 2 ^ a = K * 2 ^ a + 2 ^ a := by ring
    rw [hR, h4]; rw [← hK] at h1; omega
  set car := R / 2 ^ a with hcar
  have hcarK : car ≤ K := by
    have : R / 2 ^ a < K + 1 := (Nat.div_lt_iff_lt_mul (by positivity)).2 hRlt
    omega
  have hNeq : x + ∑ ℓ ∈ A, hs ℓ = 2 ^ a * (2 ^ (c + 2) * (Qx + ∑ ℓ ∈ A, Q ℓ) +
      ((2 ^ c - s * 2 ^ g) + K * 2 ^ g + car)) + R % 2 ^ a := by
    have hxe := hdec x
    rw [hx] at hxe
    have hhe : ∑ ℓ ∈ A, hs ℓ = ∑ ℓ ∈ A, (2 ^ a * (2 ^ (c + 2) * Q ℓ + 2 ^ g) + hs ℓ % 2 ^ a) :=
      Finset.sum_congr rfl (fun ℓ _ => by
        have := hdec (hs ℓ); rw [hh ℓ] at this; exact this)
    rw [hhe, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, smul_eq_mul]
    have hRd : R = 2 ^ a * car + R % 2 ^ a := (Nat.div_add_mod R (2 ^ a)).symm
    rw [hR] at hRd
    conv_lhs => rw [hxe]
    rw [← hK]
    linear_combination hRd
  set V := (2 ^ c - s * 2 ^ g) + K * 2 ^ g + car with hV
  have hfull : (∀ ℓ, ω ℓ = true) ↔ K = s := by
    rw [hK, hA]
    constructor
    · intro h; rw [Finset.filter_true_of_mem (fun ℓ _ => h ℓ)]; simp
    · intro h ℓ
      have h' : (univ.filter (fun ℓ => ω ℓ = true)).card = (univ : Finset (Fin s)).card := by
        simpa using h
      have := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h'.ge
      have hmem : ℓ ∈ univ.filter (fun ℓ => ω ℓ = true) := by rw [this]; exact Finset.mem_univ _
      exact (Finset.mem_filter.mp hmem).2
  obtain ⟨hVlt', hVc'⟩ := window_arith hKs hcarK hsg hgc
  have hc2 : 2 ^ (c + 2) = 4 * 2 ^ c := by rw [pow_add]; ring
  have hc1 : 2 ^ (c + 1) = 2 * 2 ^ c := by rw [pow_succ]; ring
  have hVlt : V < 2 ^ (c + 1) := by rw [hc1]; exact hVlt'
  have hVc : V < 2 ^ (c + 2) := by rw [hc2]; omega
  have hmod : (x + ∑ ℓ, if ω ℓ then hs ℓ else 0) / 2 ^ a % 2 ^ (c + 2) = V := by
    rw [hsum, hNeq, Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hVc]
  rw [hmod, hfull]
  exact ⟨hVlt, hVc'⟩


/-! ### One window: the pattern and the sign reversal -/

section Window

variable {m s : ℕ}

/-- Pattern bit at window offset `j` for coordinate `k` (`k = 0` is `x`, `k = ℓ+1` is `h_ℓ`):
base `2^c - s 2^g` for `x`, step `2^g` for every `h_ℓ`. -/
def patBit (s c g : ℕ) (k : Fin (s + 1)) (j : ℕ) : Bool :=
  if k = 0 then (2 ^ c - s * 2 ^ g).testBit j else decide (j = g)

/-- A bit column is compatible with the pattern at offset `j` (bit `c` of `x`, the
penultimate bit, is free: this is `η`). -/
def winOK (s c g : ℕ) (j : ℕ) (col : Fin (s + 1) → Fin 2) : Prop :=
  ∀ k, (j = c ∧ k = 0) ∨ decide (col k = 1) = patBit s c g k j

/-- Window event: the window of width `c+2` ending at bit `t` carries the pattern. -/
def winE (c g t : ℕ) (z : Fin m → Fin (s + 1) → Fin 2) : Prop :=
  ∀ p : Fin m, t - (c + 1) ≤ (p : ℕ) → (p : ℕ) ≤ t → winOK s c g ((p : ℕ) - (t - (c + 1))) (z p)

lemma window_block {c t : ℕ} (ht : c + 1 ≤ t) (htm : t < m) (X : ℕ) (d : Fin m → Fin 2)
    (hX : X = num d) (B : ℕ) (hB : B < 2 ^ (c + 2))
    (hbit : ∀ j (hj : j < c + 2), decide (d ⟨t - (c + 1) + j, by omega⟩ = 1) = B.testBit j) :
    X / 2 ^ (t - (c + 1)) % 2 ^ (c + 2) = B := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < c + 2
  · simp only [hj, decide_true, Bool.true_and]
    rw [hX, show j + (t - (c + 1)) = ((⟨t - (c + 1) + j, by omega⟩ : Fin m) : ℕ) by simp; omega,
      testBit_num]
    exact hbit j hj
  · simp only [hj, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hB (Nat.pow_le_pow_right (by norm_num)
      (by omega)))).symm

lemma winE_x {c g t : ℕ} (hs : 1 ≤ s) (ht : c + 1 ≤ t) (htm : t < m)
    (hgc : s * 2 ^ g + 2 ^ g ≤ 2 ^ c)
    {z : Fin m → Fin (s + 1) → Fin 2} (hE : winE (s := s) c g t z)
    (h0 : z ⟨t - 1, by omega⟩ 0 = 0) :
    xNum z / 2 ^ (t - (c + 1)) % 2 ^ (c + 2) = 2 ^ c - s * 2 ^ g := by
  have hBc : 2 ^ c - s * 2 ^ g < 2 ^ c := by
    have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    have : 2 ^ g ≤ s * 2 ^ g := Nat.le_mul_of_pos_left _ hs
    omega
  have hcc : 2 ^ c ≤ 2 ^ (c + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine window_block ht htm _ _ rfl _ (by omega) (fun j hj => ?_)
  have hok := hE ⟨t - (c + 1) + j, by omega⟩ (by simp) (by simp; omega) 0
  simp only [Nat.add_sub_cancel_left] at hok
  by_cases hjc : j = c
  · have hp : (⟨t - (c + 1) + j, by omega⟩ : Fin m) = ⟨t - 1, by omega⟩ := by ext; simp; omega
    rw [hp, h0, hjc, Nat.testBit_lt_two_pow hBc]
    decide
  · rcases hok with hok | hok
    · exact absurd hok.1 hjc
    · rw [hok]; simp [patBit]

lemma winE_h {c g t : ℕ} (ht : c + 1 ≤ t) (htm : t < m) (hg : g < c + 2)
    {z : Fin m → Fin (s + 1) → Fin 2} (hE : winE (s := s) c g t z) (ℓ : Fin s) :
    hNum z ℓ / 2 ^ (t - (c + 1)) % 2 ^ (c + 2) = 2 ^ g := by
  refine window_block ht htm _ _ rfl _ (Nat.pow_lt_pow_right (by norm_num) hg) (fun j hj => ?_)
  have hok := hE ⟨t - (c + 1) + j, by omega⟩ (by simp) (by simp; omega) ℓ.succ
  simp only [Nat.add_sub_cancel_left] at hok
  rcases hok with hok | hok
  · exact absurd hok.2 (Fin.succ_ne_zero ℓ)
  · rw [hok, Nat.testBit_two_pow]
    simp only [patBit, Fin.succ_ne_zero, ite_false]
    rcases eq_or_ne j g with h | h
    · simp [h]
    · simp [h, Ne.symm h]

/-- Toggle bit `p` of `x` (the coordinate `0` of column `p`). -/
def toggle (p : Fin m) (z : Fin m → Fin (s + 1) → Fin 2) : Fin m → Fin (s + 1) → Fin 2 :=
  Function.update z p (Function.update (z p) 0 (1 - z p 0))

lemma toggle_toggle (p : Fin m) (z : Fin m → Fin (s + 1) → Fin 2) : toggle p (toggle p z) = z := by
  funext i k
  unfold toggle
  by_cases hi : i = p
  · subst hi
    by_cases hk : k = 0
    · subst hk; simp
    · simp
  · simp [Function.update_of_ne hi]

lemma toggle_ne (p : Fin m) (z : Fin m → Fin (s + 1) → Fin 2) : toggle p z ≠ z := by
  intro h
  have := congrFun (congrFun h p) 0
  simp only [toggle, Function.update_self] at this
  generalize z p 0 = v at this
  revert v; decide

lemma toggle_apply_of_ne {p i : Fin m} (hi : i ≠ p) (z : Fin m → Fin (s + 1) → Fin 2) :
    toggle p z i = z i := by
  simp [toggle, Function.update_of_ne hi]

lemma num_update {d : Fin m → Fin 2} {p : Fin m} (hp : d p = 0) :
    num (Function.update d p 1) = num d + 2 ^ (p : ℕ) := by
  unfold num
  rw [← Finset.add_sum_erase _ _ (mem_univ p), ← Finset.add_sum_erase _ _ (mem_univ p)]
  have : ∑ i ∈ univ.erase p, ((Function.update d p 1 i : Fin 2) : ℕ) * 2 ^ (i : ℕ)
      = ∑ i ∈ univ.erase p, (d i : ℕ) * 2 ^ (i : ℕ) :=
    Finset.sum_congr rfl (fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  rw [this, hp, Function.update_self]
  simp; ring

lemma xNum_toggle {p : Fin m} {z : Fin m → Fin (s + 1) → Fin 2} (hp : z p 0 = 0) :
    xNum (toggle p z) = xNum z + 2 ^ (p : ℕ) := by
  unfold xNum
  rw [← num_update (d := fun i => z i 0) hp]
  congr 1
  funext i
  by_cases hi : i = p
  · subst hi; simp [toggle, hp]
  · simp [toggle, Function.update_of_ne hi]

lemma hNum_toggle (p : Fin m) (z : Fin m → Fin (s + 1) → Fin 2) (ℓ : Fin s) :
    hNum (toggle p z) ℓ = hNum z ℓ := by
  unfold hNum
  congr 1
  funext i
  by_cases hi : i = p
  · subst hi; simp [toggle]
  · simp [toggle, Function.update_of_ne hi]

lemma prod_sg_flip (S : Finset ℕ) (p t : ℕ) (hpt : p ≠ t) (ht : t ∈ S) (F : Prop) [Decidable F] :
    ∏ i ∈ S, sg (decide (i = p ∨ (F ∧ i = t))) = sg (decide (p ∈ S)) * sg (decide F) := by
  have hpt' : ∀ i, sg (decide (i = p ∨ (F ∧ i = t))) =
      (if i = p then -1 else 1) * (if i = t then sg (decide F) else 1) := by
    intro i
    by_cases h1 : i = p
    · subst h1; simp [sg, hpt]
    · by_cases h2 : i = t
      · subst h2; by_cases hF : F <;> simp [sg, h1, hF]
      · simp [sg, h1, h2]
  rw [Finset.prod_congr rfl (fun i _ => hpt' i), Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.prod_ite_eq']
  simp only [ht, ite_true]
  by_cases hp : p ∈ S <;> simp [sg, hp]

/-- The sign reversal: toggling `η` in a successful window reverses the Gowers integrand. -/
lemma Jr_toggle {c g t : ℕ} (hs : 1 ≤ s) (ht : c + 1 ≤ t) (htm : t < m)
    (hsg : s < 2 ^ g) (hgc : s * 2 ^ g + 2 ^ g ≤ 2 ^ c) (hg : g < c + 2)
    (S : Finset ℕ) (htS : t ∈ S) {z : Fin m → Fin (s + 1) → Fin 2} (hE : winE (s := s) c g t z)
    (h0 : z ⟨t - 1, by omega⟩ 0 = 0) :
    Jr S (toggle ⟨t - 1, by omega⟩ z) = - Jr S z := by
  set a := t - (c + 1) with ha
  have hac : a + c = t - 1 := by omega
  have hx := winE_x hs ht htm hgc hE h0
  have hh := winE_h ht htm hg hE
  have hNv : ∀ ω, Nv (toggle ⟨t - 1, by omega⟩ z) ω = Nv z ω + 2 ^ (a + c) := by
    intro ω
    unfold Nv
    rw [xNum_toggle h0]
    simp only [hNum_toggle, hac]
    ring
  have hvert := fun ω => vertex_window (s := s) a c g hsg hgc (xNum z) (hNum z) hx hh ω
  have hflip : ∀ ω, ∏ i ∈ S, sg ((Nv (toggle ⟨t - 1, by omega⟩ z) ω).testBit i) =
      (∏ i ∈ S, sg ((Nv z ω).testBit i)) * (sg (decide (t - 1 ∈ S)) *
        sg (decide (∀ ℓ, ω ℓ = true))) := by
    intro ω
    rw [hNv]
    have hV := (hvert ω).1
    have hfl := fun i => flip_bits (Nv z ω) a c i hV
    simp only [hfl, sg_xor, Finset.prod_mul_distrib]
    congr 1
    have hfull : ∀ i, decide (i = a + c ∨ (2 ^ c ≤ Nv z ω / 2 ^ a % 2 ^ (c + 2) ∧ i = a + c + 1))
        = decide (i = t - 1 ∨ ((∀ ℓ, ω ℓ = true) ∧ i = t)) := by
      intro i
      have h2 := (hvert ω).2
      unfold Nv
      simp only [h2, hac, show t - 1 + 1 = t by omega]
    simp only [hfull]
    exact prod_sg_flip S (t - 1) t (by omega) htS _
  unfold Jr
  simp only [hflip, Finset.prod_mul_distrib]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h2s : sg (decide (t - 1 ∈ S)) ^ 2 ^ s = 1 := by
    obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
    rw [pow_succ', pow_mul, sq, sg_sq, one_pow]
  have hfullω : ∏ ω : Fin s → Bool, sg (decide (∀ ℓ, ω ℓ = true)) = -1 := by
    have : ∀ ω : Fin s → Bool, sg (decide (∀ ℓ, ω ℓ = true)) =
        if ω = (fun _ => true) then -1 else 1 := by
      intro ω
      by_cases h : ω = fun _ => true
      · subst h; simp [sg]
      · have : ¬ ∀ ℓ, ω ℓ = true := fun h' => h (funext h')
        simp [sg, this, h]
    rw [Finset.prod_congr rfl (fun ω _ => this ω), Finset.prod_ite_eq']
    simp
  rw [h2s, hfullω]
  ring

end Window


/-! ### Greedy choice of disjoint windows -/

lemma greedy_windows (b : ℕ) (hb : 1 ≤ b) (S : Finset ℕ) :
    ∃ T ⊆ S, (∀ t ∈ T, ∀ u ∈ T, t < u → t + b ≤ u) ∧ S.card ≤ b * T.card := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨t, htdef⟩ : ∃ t, t = S.max' hne := ⟨_, rfl⟩
    have htS : t ∈ S := htdef ▸ S.max'_mem hne
    set S' := S.filter (fun x => x + b ≤ t) with hS'
    have htS' : t ∉ S' := by
      intro h; rw [hS', Finset.mem_filter] at h; omega
    have hsub : S' ⊂ S := Finset.ssubset_iff_subset_ne.2
      ⟨Finset.filter_subset _ _, fun h => htS' (h ▸ htS)⟩
    obtain ⟨T', hT'S', hgap', hcard'⟩ := ih S' hsub
    refine ⟨insert t T', ?_, ?_, ?_⟩
    · exact Finset.insert_subset htS (hT'S'.trans (Finset.filter_subset _ _))
    · intro x hx y hy hxy
      have hle : ∀ v ∈ T', v + b ≤ t := fun v hv => (Finset.mem_filter.1 (hT'S' hv)).2
      rcases Finset.mem_insert.1 hx with hxt | hx'
      · rcases Finset.mem_insert.1 hy with hyt | hy'
        · omega
        · have := hle y hy'; omega
      · rcases Finset.mem_insert.1 hy with hyt | hy'
        · rw [hyt]; exact hle x hx'
        · exact hgap' x hx' y hy' hxy
    · have htT' : t ∉ T' := fun h => htS' (hT'S' h)
      rw [Finset.card_insert_of_notMem htT']
      have hdiff : S \ S' ⊆ Finset.Icc (t + 1 - b) t := by
        intro x hx
        rw [Finset.mem_sdiff, hS', Finset.mem_filter] at hx
        have : x ≤ S.max' hne := S.le_max' x hx.1
        rw [← htdef] at this
        have h3 : ¬ (x + b ≤ t) := fun h => hx.2 ⟨hx.1, h⟩
        rw [Finset.mem_Icc]; omega
      have h1 : (S \ S').card ≤ b := (Finset.card_le_card hdiff).trans (by simp; omega)
      have h2 : S.card = (S \ S').card + S'.card :=
        (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)).symm
      rw [mul_add, mul_one]; omega

/-! ### Counting configurations -/

section Count

variable {m s : ℕ}

/-- The bit positions of the window ending at `t`. -/
def wpos (m c t : ℕ) : Finset (Fin m) :=
  univ.filter (fun p : Fin m => t - (c + 1) ≤ (p : ℕ) ∧ (p : ℕ) ≤ t)

lemma card_wpos_le (m c t : ℕ) : (wpos m c t).card ≤ c + 2 := by
  have : (wpos m c t).card ≤ (Finset.Icc (t - (c + 1)) t).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p : ℕ)) ?_ (fun p _ q _ h => Fin.ext h)
    intro p hp
    simp only [wpos, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hp
    simp only [Finset.coe_Icc, Set.mem_Icc]; exact hp
  simp at this; omega

lemma winE_congr {c g t : ℕ} {z z' : Fin m → Fin (s + 1) → Fin 2}
    (h : ∀ p ∈ wpos m c t, z p = z' p) : winE (s := s) c g t z ↔ winE (s := s) c g t z' := by
  unfold winE
  constructor
  · intro hz p h1 h2
    rw [← h p (by simp [wpos]; omega)]; exact hz p h1 h2
  · intro hz p h1 h2
    rw [h p (by simp [wpos]; omega)]; exact hz p h1 h2

lemma wpos_disjoint {c t u : ℕ} (htu : t + (c + 2) ≤ u) (p : Fin m) (hp : p ∈ wpos m c t) :
    p ∉ wpos m c u := by
  simp only [wpos, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  omega

/-- The reference column realizing the pattern (with `η = 0`). -/
def cstar (s c g j : ℕ) : Fin (s + 1) → Fin 2 := fun k => if patBit s c g k j then 1 else 0

lemma winOK_cstar (s c g j : ℕ) : winOK s c g j (cstar s c g j) := by
  intro k; right
  unfold cstar
  cases patBit s c g k j <;> simp

attribute [local instance] Classical.propDecidable

lemma expect_prod_coord {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    (φ : ι → κ → ℝ) :
    𝔼 z : ι → κ, ∏ i, φ i (z i) = ∏ i, 𝔼 c : κ, φ i c := by
  rw [Fintype.expect_eq_sum_div_card, sum_prod_coord, Fintype.card_fun]
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  push_cast; rfl

lemma expect_mul_of_indep {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    (W : Finset ι) (f g : (ι → κ) → ℝ)
    (hf : ∀ z z', (∀ i ∈ W, z i = z' i) → f z = f z')
    (hg : ∀ z z', (∀ i ∉ W, z i = z' i) → g z = g z') :
    𝔼 z, f z * g z = (𝔼 z, f z) * (𝔼 z, g z) := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  have hN : (0 : ℝ) < Fintype.card (ι → κ) := by exact_mod_cast Fintype.card_pos
  rw [div_mul_div_comm, sum_mul_sum_of_indep W f g hf hg]
  field_simp

/-- The probability that a window carries the pattern is at least `|C|^{-(c+2)}`. -/
lemma prob_winE_ge {c g t : ℕ} :
    ((1 : ℝ) / 2 ^ (s + 1)) ^ (c + 2) ≤
      𝔼 z : Fin m → Fin (s + 1) → Fin 2, (if winE (s := s) c g t z then (1 : ℝ) else 0) := by
  have hpt : ∀ z : Fin m → Fin (s + 1) → Fin 2,
      (∏ p : Fin m, (if p ∈ wpos m c t then
        (if z p = cstar s c g ((p : ℕ) - (t - (c + 1))) then (1 : ℝ) else 0) else 1))
      ≤ (if winE (s := s) c g t z then (1 : ℝ) else 0) := by
    intro z
    by_cases hall : ∀ p ∈ wpos m c t, z p = cstar s c g ((p : ℕ) - (t - (c + 1)))
    · have hE : winE (s := s) c g t z := by
        intro p h1 h2
        rw [hall p (by simp [wpos]; omega)]
        exact winOK_cstar _ _ _ _
      rw [ite_eq_left_iff.mpr (fun h => absurd hE h)]
      refine le_of_eq (Finset.prod_eq_one (fun p _ => ?_))
      split_ifs with h1 h2
      · rfl
      · exact absurd (hall p h1) h2
      · rfl
    · push Not at hall
      obtain ⟨p, hp, hne⟩ := hall
      rw [Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp, hne])]
      split_ifs <;> norm_num
  refine le_trans ?_ (Finset.expect_le_expect (fun z _ => hpt z))
  rw [expect_prod_coord (fun p (col : Fin (s + 1) → Fin 2) =>
    (if p ∈ wpos m c t then (if col = cstar s c g ((p : ℕ) - (t - (c + 1))) then (1 : ℝ) else 0)
      else 1))]
  have hone : ∀ p : Fin m, 𝔼 col : Fin (s + 1) → Fin 2,
      (if p ∈ wpos m c t then (if col = cstar s c g ((p : ℕ) - (t - (c + 1))) then (1 : ℝ) else 0)
        else 1) = if p ∈ wpos m c t then (1 : ℝ) / 2 ^ (s + 1) else 1 := by
    intro p
    split_ifs with hp
    · rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq']
      simp
    · simp
  rw [Finset.prod_congr rfl (fun p _ => hone p), Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]
  have hq : (0 : ℝ) ≤ 1 / 2 ^ (s + 1) := by positivity
  have hq1 : (1 : ℝ) / 2 ^ (s + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  apply pow_le_pow_of_le_one hq hq1
  have := card_wpos_le m c t
  simpa [wpos] using this

end Count


/-! ### The involution and the main estimate -/

section Main

attribute [local instance] Classical.propDecidable

variable {m s : ℕ}

lemma winOK_update0 (c g : ℕ) (col : Fin (s + 1) → Fin 2) (v : Fin 2) :
    winOK s c g c (Function.update col 0 v) ↔ winOK s c g c col := by
  constructor <;> intro h k <;> by_cases hk : k = 0
  · left; exact ⟨rfl, hk⟩
  · have := h k; rw [Function.update_of_ne hk] at this; exact this
  · left; exact ⟨rfl, hk⟩
  · have := h k; rw [← Function.update_of_ne hk v col] at this; exact this

lemma winE_toggle_iff {c g t u : ℕ} (ht : c + 1 ≤ t) (htm : t < m)
    (hsep : t = u ∨ t + (c + 2) ≤ u ∨ u + (c + 2) ≤ t) (z : Fin m → Fin (s + 1) → Fin 2) :
    winE (s := s) c g u (toggle ⟨t - 1, by omega⟩ z) ↔ winE (s := s) c g u z := by
  rcases hsep with rfl | hsep
  · unfold winE
    refine forall_congr' (fun p => imp_congr_right (fun h1 => imp_congr_right (fun h2 => ?_)))
    by_cases hp : p = ⟨t - 1, by omega⟩
    · have hoff : (p : ℕ) - (t - (c + 1)) = c := by rw [hp]; simp; omega
      rw [hoff, hp]
      unfold toggle
      rw [Function.update_self]
      exact winOK_update0 c g (z ⟨t - 1, by omega⟩) _
    · rw [toggle_apply_of_ne hp]
  · apply winE_congr
    intro p hp
    have hne : p ≠ ⟨t - 1, by omega⟩ := by
      intro h; subst h
      simp only [wpos, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      omega
    exact toggle_apply_of_ne hne z

/-- The first successful window. -/
noncomputable def firstWin (c g : ℕ) (T : Finset ℕ) (z : Fin m → Fin (s + 1) → Fin 2) : ℕ :=
  if h : (T.filter (fun t => winE (s := s) c g t z)).Nonempty then
    (T.filter (fun t => winE (s := s) c g t z)).min' h else 0

lemma firstWin_spec {c g : ℕ} {T : Finset ℕ} {z : Fin m → Fin (s + 1) → Fin 2}
    (h : ∃ t ∈ T, winE (s := s) c g t z) :
    firstWin c g T z ∈ T ∧ winE (s := s) c g (firstWin c g T z) z := by
  have hne : (T.filter (fun t => winE (s := s) c g t z)).Nonempty := by
    obtain ⟨t, ht, hE⟩ := h; exact ⟨t, Finset.mem_filter.2 ⟨ht, hE⟩⟩
  unfold firstWin
  simp only [hne, ↓reduceDIte]
  exact Finset.mem_filter.1 (Finset.min'_mem _ hne)

/-- Sign-reversing involution: the good configurations contribute nothing. -/
lemma sum_good_eq_zero (hs : 1 ≤ s) {c g : ℕ} (hsg : s < 2 ^ g) (hgc : s * 2 ^ g + 2 ^ g ≤ 2 ^ c)
    (hg : g < c + 2) (S T : Finset ℕ) (hT : ∀ t ∈ T, c + 1 ≤ t ∧ t < m ∧ t ∈ S)
    (hgap : ∀ t ∈ T, ∀ u ∈ T, t < u → t + (c + 2) ≤ u) :
    ∑ z ∈ univ.filter (fun z : Fin m → Fin (s + 1) → Fin 2 => ∃ t ∈ T, winE (s := s) c g t z),
      Jr S z = 0 := by
  set G := univ.filter (fun z : Fin m → Fin (s + 1) → Fin 2 => ∃ t ∈ T, winE (s := s) c g t z)
  have hspec : ∀ z ∈ G, firstWin c g T z ∈ T ∧ winE (s := s) c g (firstWin c g T z) z :=
    fun z hz => firstWin_spec (Finset.mem_filter.1 hz).2
  have hlt : ∀ z ∈ G, firstWin c g T z - 1 < m := fun z hz => by
    have := hT _ (hspec z hz).1; omega
  have hsep : ∀ t ∈ T, ∀ u ∈ T, t = u ∨ t + (c + 2) ≤ u ∨ u + (c + 2) ≤ t := by
    intro t ht u hu
    rcases lt_trichotomy t u with h | h | h
    · exact Or.inr (Or.inl (hgap t ht u hu h))
    · exact Or.inl h
    · exact Or.inr (Or.inr (hgap u hu t ht h))
  have hiff : ∀ z (hz : z ∈ G), ∀ u ∈ T,
      winE (s := s) c g u (toggle ⟨firstWin c g T z - 1, hlt z hz⟩ z) ↔ winE (s := s) c g u z :=
    fun z hz u hu => winE_toggle_iff (hT _ (hspec z hz).1).1 (hT _ (hspec z hz).1).2.1
      (hsep _ (hspec z hz).1 u hu) z
  have hfirst : ∀ z (hz : z ∈ G),
      firstWin c g T (toggle ⟨firstWin c g T z - 1, hlt z hz⟩ z) = firstWin c g T z := by
    intro z hz
    have hfil : T.filter (fun t => winE (s := s) c g t (toggle ⟨firstWin c g T z - 1, hlt z hz⟩ z))
        = T.filter (fun t => winE (s := s) c g t z) :=
      Finset.filter_congr (fun u hu => hiff z hz u hu)
    generalize toggle ⟨firstWin c g T z - 1, hlt z hz⟩ z = w at hfil ⊢
    unfold firstWin
    simp only [hfil]
  have hmem : ∀ z (hz : z ∈ G), toggle ⟨firstWin c g T z - 1, hlt z hz⟩ z ∈ G := by
    intro z hz
    obtain ⟨h1, h2⟩ := hspec z hz
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, _, h1, (hiff z hz _ h1).2 h2⟩
  refine Finset.sum_involution (fun z hz => toggle ⟨firstWin c g T z - 1, hlt z hz⟩ z)
    ?_ ?_ hmem ?_
  · -- the integrand changes sign
    intro z hz
    obtain ⟨h1, h2⟩ := hspec z hz
    obtain ⟨ht1, ht2, ht3⟩ := hT _ h1
    by_cases h0 : z ⟨firstWin c g T z - 1, hlt z hz⟩ 0 = 0
    · rw [Jr_toggle hs ht1 ht2 hsg hgc hg S ht3 h2 h0]; ring
    · set z0 := toggle ⟨firstWin c g T z - 1, hlt z hz⟩ z with hz0
      have h00 : z0 ⟨firstWin c g T z - 1, hlt z hz⟩ 0 = 0 := by
        rw [hz0]; unfold toggle; simp only [Function.update_self]
        generalize z ⟨firstWin c g T z - 1, hlt z hz⟩ 0 = v at h0
        revert v; decide
      have hE0 : winE (s := s) c g (firstWin c g T z) z0 := (hiff z hz _ h1).2 h2
      have := Jr_toggle hs ht1 ht2 hsg hgc hg S ht3 hE0 h00
      rw [hz0, toggle_toggle] at this
      rw [this]; ring
  · intro z hz _
    exact toggle_ne _ z
  · intro z hz
    have := hfirst z hz
    have hfin : (⟨firstWin c g T (toggle ⟨firstWin c g T z - 1, hlt z hz⟩ z) - 1,
        hlt _ (hmem z hz)⟩ : Fin m) = ⟨firstWin c g T z - 1, hlt z hz⟩ := Fin.ext (by simp [this])
    rw [hfin, toggle_toggle]

lemma bad_indicator (T : Finset ℕ) (E : ℕ → Prop) :
    (if ¬ ∃ t ∈ T, E t then (1 : ℝ) else 0) = ∏ t ∈ T, (1 - if E t then (1 : ℝ) else 0) := by
  by_cases h1 : ∃ t ∈ T, E t
  · obtain ⟨t, ht, hE⟩ := h1
    rw [Finset.prod_eq_zero ht (by simp [hE])]
    simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    exact ⟨t, ht, hE⟩
  · have h2 : ∀ t ∈ T, ¬ E t := fun t ht hE => h1 ⟨t, ht, hE⟩
    rw [Finset.prod_eq_one (fun t ht => by simp [h2 t ht])]
    simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not]
    exact h1

lemma expect_prod_bad {c g : ℕ} (T : Finset ℕ)
    (hgap : ∀ t ∈ T, ∀ u ∈ T, t < u → t + (c + 2) ≤ u) :
    𝔼 z : Fin m → Fin (s + 1) → Fin 2, ∏ t ∈ T, (1 - if winE (s := s) c g t z then (1 : ℝ) else 0)
      = ∏ t ∈ T, (1 - 𝔼 z : Fin m → Fin (s + 1) → Fin 2,
          if winE (s := s) c g t z then (1 : ℝ) else 0) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert t T htT ih =>
    have hgapT : ∀ t ∈ T, ∀ u ∈ T, t < u → t + (c + 2) ≤ u :=
      fun a ha b hb hab => hgap a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab
    simp only [Finset.prod_insert htT]
    rw [expect_mul_of_indep (wpos m c t)]
    · rw [ih hgapT, Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
    · intro z z' h
      simp only [winE_congr (g := g) h]
    · intro z z' h
      refine Finset.prod_congr rfl (fun u hu => ?_)
      have hut : u ≠ t := fun h' => htT (h' ▸ hu)
      have hdis : ∀ p ∈ wpos m c u, z p = z' p := by
        intro p hp
        apply h
        rcases lt_or_gt_of_ne hut with h1 | h1
        · exact wpos_disjoint
            (hgap u (Finset.mem_insert_of_mem hu) t (Finset.mem_insert_self _ _) h1) p hp
        · intro hpt
          exact wpos_disjoint
            (hgap t (Finset.mem_insert_self _ _) u (Finset.mem_insert_of_mem hu) h1) p hpt hp
      simp only [winE_congr (g := g) hdis]

/-- Main counting estimate: with `|T|` disjoint windows ending at active sites, the Gowers
average of the Walsh sign is at most `(1 - |C|^{-(c+2)})^{|T|}` in absolute value. -/
lemma abs_expect_Jr_le (hs : 1 ≤ s) {c g : ℕ} (hsg : s < 2 ^ g) (hgc : s * 2 ^ g + 2 ^ g ≤ 2 ^ c)
    (hg : g < c + 2) (S T : Finset ℕ) (hT : ∀ t ∈ T, c + 1 ≤ t ∧ t < m ∧ t ∈ S)
    (hgap : ∀ t ∈ T, ∀ u ∈ T, t < u → t + (c + 2) ≤ u) :
    |𝔼 z : Fin m → Fin (s + 1) → Fin 2, Jr S z| ≤
      (1 - ((1 : ℝ) / 2 ^ (s + 1)) ^ (c + 2)) ^ T.card := by
  set q := ((1 : ℝ) / 2 ^ (s + 1)) ^ (c + 2) with hq
  rw [Fintype.expect_eq_sum_div_card,
    ← Finset.sum_filter_add_sum_filter_not univ
      (fun z : Fin m → Fin (s + 1) → Fin 2 => ∃ t ∈ T, winE (s := s) c g t z),
    sum_good_eq_zero hs hsg hgc hg S T hT hgap, zero_add]
  have hN : (0 : ℝ) < Fintype.card (Fin m → Fin (s + 1) → Fin 2) := by
    exact_mod_cast Fintype.card_pos
  rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
  calc |∑ z ∈ univ.filter (fun z : Fin m → Fin (s + 1) → Fin 2 => ¬ ∃ t ∈ T, winE (s := s) c g t z),
          Jr S z|
      ≤ ∑ z ∈ univ.filter (fun z : Fin m → Fin (s + 1) → Fin 2 => ¬ ∃ t ∈ T, winE (s := s) c g t z),
          |Jr S z| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z : Fin m → Fin (s + 1) → Fin 2,
          (if ¬ ∃ t ∈ T, winE (s := s) c g t z then (1 : ℝ) else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        split_ifs <;> simp [abs_Jr]
    _ = (𝔼 z : Fin m → Fin (s + 1) → Fin 2,
          ∏ t ∈ T, (1 - if winE (s := s) c g t z then (1 : ℝ) else 0)) *
          Fintype.card (Fin m → Fin (s + 1) → Fin 2) := by
        rw [Fintype.expect_eq_sum_div_card, div_mul_cancel₀ _ hN.ne']
        exact Finset.sum_congr rfl (fun z _ => bad_indicator T _)
    _ ≤ (1 - q) ^ T.card * Fintype.card (Fin m → Fin (s + 1) → Fin 2) := by
        refine mul_le_mul_of_nonneg_right ?_ hN.le
        rw [expect_prod_bad T hgap, ← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun t _ => ?_) (fun t _ => ?_)
        · have : 𝔼 z : Fin m → Fin (s + 1) → Fin 2,
              (if winE (s := s) c g t z then (1 : ℝ) else 0) ≤
                𝔼 _z : Fin m → Fin (s + 1) → Fin 2, 1 :=
            Finset.expect_le_expect (fun z _ => by split_ifs <;> norm_num)
          rw [Finset.expect_const Finset.univ_nonempty] at this
          linarith
        · have := prob_winE_ge (m := m) (s := s) (c := c) (g := g) (t := t)
          linarith

end Main

/-! ### Lemma `lem:walsh` -/

/-- The explicit decay rate in `lem:walsh`: `c_s = 2^{-(s+1)(2s+3)} / ((2s+3) 2^s)`. -/
noncomputable def walshRate (s : ℕ) : ℝ :=
  ((1 : ℝ) / 2 ^ (s + 1)) ^ (2 * s + 3) / ((2 * s + 3) * 2 ^ s)

lemma walshRate_pos (s : ℕ) : 0 < walshRate s := by unfold walshRate; positivity

/-- **Lemma `lem:walsh`** (P1.tex l.383). For every `s ≥ 1` (in particular every fixed `s ≥ 2`),
the cyclic `U^s` norm on `ℤ/2^mℤ` of a Walsh sign `(-1)^{Σ_{i∈S} x_i}` of weight `w = |S|` is
at most `C_s e^{-c_s w}`, with `C_s = e` and `c_s = walshRate s` (uniformly in the word
length `m`). The proof follows the paper: disjoint windows of `2s+3` bits ending at active
sites, base `2^{2s+1} - s 2^s + η 2^{2s+1}` for `x` and step `2^s` for every `h_ℓ`; switching
`η` flips the penultimate bit at every vertex and the last (active) bit exactly at the full
vertex, so the conditional mean vanishes as soon as one window succeeds.

Rigor: proved in Lean (standard axioms). -/
theorem lem_walsh (s : ℕ) (hs : 1 ≤ s) (m : ℕ) (S : Finset ℕ) (hS : S ⊆ range m) :
    gowersU s (walshSign m S) ≤ Real.exp 1 * Real.exp (- walshRate s * S.card) := by
  -- parameters: g = s, c = 2s+1, windows of width b = c+2 = 2s+3
  have hsg : s < 2 ^ s := Nat.lt_two_pow_self
  have hgc : s * 2 ^ s + 2 ^ s ≤ 2 ^ (2 * s + 1) := by
    have h1 : s + 1 ≤ 2 ^ (s + 1) := (Nat.lt_two_pow_self).le
    have : (s + 1) * 2 ^ s ≤ 2 ^ (s + 1) * 2 ^ s := Nat.mul_le_mul_right _ h1
    rw [← pow_add, show s + 1 + s = 2 * s + 1 by ring] at this
    linarith
  have hg : s < 2 * s + 1 + 2 := by omega
  -- choose the windows
  obtain ⟨T, hTS, hgap, hcard⟩ := greedy_windows (2 * s + 1 + 2) (by omega)
    (S.filter (fun t => 2 * s + 1 + 1 ≤ t))
  have hT : ∀ t ∈ T, 2 * s + 1 + 1 ≤ t ∧ t < m ∧ t ∈ S := by
    intro t ht
    have := Finset.mem_filter.1 (hTS ht)
    exact ⟨this.2, Finset.mem_range.1 (hS this.1), this.1⟩
  have hbound := abs_expect_Jr_le (m := m) hs hsg hgc hg S T hT hgap
  -- the weight bound `w ≤ b |T| + b`
  have hw : (S.card : ℝ) ≤ (2 * s + 3) * T.card + (2 * s + 3) := by
    have h1 : S.card ≤ (S.filter (fun t => 2 * s + 1 + 1 ≤ t)).card + (2 * s + 2) := by
      have := Finset.card_filter_add_card_filter_not (s := S) (fun t => 2 * s + 1 + 1 ≤ t)
      have h2 : (S.filter (fun t => ¬ 2 * s + 1 + 1 ≤ t)).card ≤ 2 * s + 2 := by
        have : S.filter (fun t => ¬ 2 * s + 1 + 1 ≤ t) ⊆ range (2 * s + 2) := by
          intro x hx; rw [Finset.mem_filter] at hx; rw [Finset.mem_range]; omega
        exact (Finset.card_le_card this).trans (by simp)
      omega
    have hcard' : (S.filter (fun t => 2 * s + 1 + 1 ≤ t)).card ≤ (2 * s + 3) * T.card := hcard
    have : S.card ≤ (2 * s + 3) * T.card + (2 * s + 3) := by omega
    exact_mod_cast this
  set q := ((1 : ℝ) / 2 ^ (s + 1)) ^ (2 * s + 1 + 2) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    rw [hq]; apply pow_le_one₀ (by positivity)
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  -- `(1 - q)^{|T|} ≤ exp(-q|T|) ≤ e · exp(-(q/b) w)`
  have hexp : (1 - q) ^ T.card ≤ Real.exp 1 * Real.exp (-(q / (2 * s + 3)) * S.card) := by
    have h1 : (1 - q) ^ T.card ≤ Real.exp (-q) ^ T.card :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-q)]) _
    rw [← Real.exp_natCast_mul, ← Real.exp_add] at *
    refine h1.trans (Real.exp_le_exp.2 ?_)
    have hb : (0 : ℝ) < 2 * s + 3 := by positivity
    have : q / (2 * s + 3) * S.card ≤ q * T.card + q := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hb]
      nlinarith
    nlinarith
  have havg : ‖gowersAvg s (walshSign m S)‖ ≤
      Real.exp 1 * Real.exp (-(q / (2 * s + 3)) * S.card) := by
    rw [gowersAvg_walsh S hS, Complex.norm_real, Real.norm_eq_abs]
    exact hbound.trans hexp
  -- take the `2^s`-th root
  unfold gowersU
  have hpos : (0 : ℝ) ≤ 1 / 2 ^ s := by positivity
  calc ‖gowersAvg s (walshSign m S)‖ ^ ((1 : ℝ) / 2 ^ s)
      ≤ (Real.exp 1 * Real.exp (-(q / (2 * s + 3)) * S.card)) ^ ((1 : ℝ) / 2 ^ s) :=
        Real.rpow_le_rpow (norm_nonneg _) havg hpos
    _ = Real.exp (1 / 2 ^ s) * Real.exp (- walshRate s * S.card) := by
        rw [Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul]
        congr 2
        · ring
        · unfold walshRate; rw [hq]; field_simp
    _ ≤ Real.exp 1 * Real.exp (- walshRate s * S.card) := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)

/-- `lem:walsh` in the form `∃ C c > 0, ‖walsh‖_{U^s} ≤ C e^{-c w}` (P1.tex l.383).

Rigor: proved in Lean (standard axioms). -/
theorem lem_walsh_exists (s : ℕ) (hs : 1 ≤ s) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (m : ℕ) (S : Finset ℕ), S ⊆ range m →
      gowersU s (walshSign m S) ≤ C * Real.exp (- c * S.card) :=
  ⟨Real.exp 1, walshRate s, walshRate_pos s, fun m S hS => lem_walsh s hs m S hS⟩

end DigitSums.H1.TypeI
