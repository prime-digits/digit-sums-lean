import Mathlib
import DigitSums.H1.RedMB6
import DigitSums.H1.RedMB7
import DigitSums.H1.RedMB8

/-!
# Bridges B-6 / B-7 → B-8 of `prop:both`

Source: Paper 1 v3.0 (`inputs-final-papers/v3.0/Paper1-v3.0.tex`), proof of `prop:both`,
ll. 2148–2179. Glue between three proved steps:

* B-6 (`RedMB6.lean`, ll. 2148–2150): random Bézout shifts, `b6_marginal_u` / `b6_marginal_w`.
* B-7 (`RedMB7.lean`, ll. 2152–2162): `b7_cauchyG_le_D`, `|G| ≤ |D|` with kernel `kerK` (over `ℕ`).
* B-8 (`RedMB8.lean`, ll. 2164–2179): `b8_B2`, with kernel `b8K` (over `ℤ`) and the marginal
  domination as a hypothesis `hmd`.

## Results

1. Kernel bridge.
   * `kerK_eq_b8K`: `kerK V₀ l B α x y (X + Y) = b8K V₀ (l/B) (αl) X Y x y` (identity, casts only).
   * `b8xVal_eq_repX_add`: for a unit `x` with integer inverse `x̄`, B-8's reduced representative
     `b8xVal q (u b) x = (u b x̄ mod q)/q` differs from B-7's `repX u b q x̄ = u b x̄ / q` by an integer.
   * `kerK_repX_eq_b8K`: hence (by `kerK_add_int`) B-7's kernel at `t = X_x + Y_y` equals B-8's
     kernel with both representatives reduced mod `1`.
   * `b7_D_to_b8` (**main, step 1**): the output of `b7_cauchyG_le_D` in exactly the shape that
     `b8_averaged_abstract` / `b8_averaged_cauchy` / `b8_B2` consume: for one-bounded `c`,
     `|G(gp, gv)| ≤ |b8D X₁ X₂ c₈ d₈ K₈|` with `X₁ = units mod gp in X` (as a `Finset ℤ`),
     `X₂ = units mod gv in X`, one-bounded `c₈, d₈ : ℤ → ℂ`, and
     `K₈ = b8K V₀ (l/B) (αl) (b8xVal (gp) (u b_{gp}) ·) (b8xVal (gv) (w b_{gv}) ·)`, `l = gpv`.
     `unitsZ_isUnit` gives B-8's hypothesis `hXunit`.
2. Marginal-domination bridge.
   * `b6_hmd_u` (**main, step 2**): B-8's `hmd` for the paper's sample space. Fix `g`. Samples are
     `ω = ((p, v), k)` with `(p, v) ∈ PV` (retained moduli pairs, `P < v ≤ 2P`, Bézout pairs
     `u₀(p,v) v + w₀(p,v) p = 1`) and `k` a retained shift of B-6; the weight is
     `w(ω) = P⁻² · #retained(p,v)⁻¹` (denominator `P²` over `p, v`, uniform over retained shifts).
     The class of `ω` is `p` (i.e. `q₁ = gp`), the multiplier is `β(ω) = u_k b_{gp}`,
     `u_k = u₀ + kp`. Then for every `F ≥ 0` on `ZMod (gp)`:
     `Σ_{ω: class p} w(ω) F(β ω) ≤ 2·3^{ω(g)} · (1/P) / (gp) · Σ_b F(b)`.
     So `C_md = 2·3^{ω(g)}` (≤ `2τ(g)²` by `three_pow_omega_le`) and class mass `m_p = 1/P`.
   * `b6_hmd_w`: the symmetric statement (class `v`, multiplier `w_k b_{gv}`), not needed by B-8.
3. `b678_G_to_B2` (**main, step 3**): from the paper's `G` (B-7's `cauchyG`), averaged as in
   ll. 2148–2179, to (B2):
   `((P⁻² Σ_{(p,v)∈PV} |G(gp,gv)|)/(A²/L))⁴ ≤ 4 (|PV|/P²)² · 2·3^{ω(g)} · (|Ps|/P) · (8κ+4T+6)
     · (L³/A⁴) · Σ_ω w(ω) Σ_{x,x'∈X'} ψ(x)ψ(x') |Σ_{y∈Y'} ψ(y) K_ω(x',y) \overline{K_ω(x,y)}|²`
   with `K_ω = kerB8 …` the kernel of l. 2160 for the shift `ω`. The window is `R = 2c_V B/P`
   (`= 2 c_V W` since `PW = B`); hypotheses as in `b8_B2`, with `R L ≤ κ q₁` written out.

## Remarks (matching)

* The only marginal B-8 uses is the `u`-side one (function of `u b_{q₁}` for fixed `p`); this is
  exactly `b6_marginal_u` after the change of variables `r ↦ r b_{q₁}` (a bijection of `ZMod q₁`
  since `b_{q₁}` is a unit). No mismatch: B-8 averages over `(p, v, k)` with classes `p`, and B-6
  averages over `(v, k)` for fixed `p`. The paper's "denominator `P²`" is the weight `P⁻²`; the
  class mass is then `1/P` (the remaining `1/P` of the `v`-average is absorbed by `b6_marginal_u`).
* `E|G|`: `G(q₁, q₂)` does not depend on the shift, and the shift average has mass one per pair
  (the retained set is nonempty by `retained_density`), so `E|G| = P⁻² Σ_{(p,v)} |G(gp, gv)|`.
* The total mass `Σ w = |PV|/P²` and `Σ_p m_p = |Ps|/P` are left explicit. For `PV ⊆ (P,2P]²`
  they are `O(1)` (at most `((P+1)/P)²`, resp. `(P+1)/P`); that count is not formalized here.
* B-8 needs a modulus `q γ > 0` for every class `γ ∈ ℕ`; internally the class modulus is
  `max (gp) 1`, equal to `gp` on all classes that occur.
* Coefficients: B-7 gives `|c'| ≤ |c|`, B-8 needs `|c'| ≤ 1`, so `c` is one-bounded (the text
  normalizes to one-bounded coefficients, l. 2128).

Rigor: proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators ComplexConjugate
noncomputable section
namespace DigitSums.H1.RedM

/-! ### 1. The kernel bridge -/

/-- B-7's kernel equals B-8's kernel (`s = l/B`, `a = αl`), up to the casts `ℕ → ℤ → ℝ`. -/
theorem kerK_eq_b8K (V0 : ℝ → ℝ) (l B α : ℝ) (x y : ℕ) (Xx Yy : ℝ) :
    kerK V0 l B α x y (Xx + Yy) = b8K V0 (l / B) (α * l) Xx Yy (x : ℤ) (y : ℤ) := by
  unfold kerK b8K
  simp only [Int.cast_natCast]

/-- B-8's reduced representative `(u b x̄ mod q)/q` and B-7's `u b x̄/q` differ by an integer. -/
theorem b8xVal_eq_repX_add (q : ℕ) (hq : 0 < q) (u : ℤ) (b x : ℕ) (xi : ℤ)
    (hxi : (x : ℤ) * xi ≡ 1 [ZMOD q]) :
    ∃ m : ℤ, b8xVal q (u * b) x = repX u b q xi + m := by
  have : NeZero q := ⟨hq.ne'⟩
  set r : ℕ := (((u * b : ℤ) : ZMod q) * ((x : ℤ) : ZMod q)⁻¹).val with hr
  have hinv : ((x : ℤ) : ZMod q)⁻¹ = (xi : ZMod q) := by
    apply ZMod.inv_eq_of_mul_eq_one
    have := (ZMod.intCast_eq_intCast_iff _ _ _).2 hxi
    push_cast at this ⊢
    exact this
  have hcong : ((u * b * xi : ℤ) : ZMod q) = ((r : ℤ) : ZMod q) := by
    rw [Int.cast_natCast, hr, ZMod.natCast_zmod_val, hinv]
    push_cast
    ring
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hcong
  refine ⟨m, ?_⟩
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hrm : ((r : ℤ) : ℝ) = ((u * b * xi : ℤ) : ℝ) + q * m := by
    have : (r : ℤ) = u * b * xi + q * m := by linarith
    rw [this]; push_cast; ring
  unfold b8xVal repX
  rw [← hr]
  have : ((r : ℕ) : ℝ) = ((r : ℤ) : ℝ) := by push_cast; rfl
  rw [this, hrm]
  field_simp

/-- **Kernel bridge** (B-7 `kerK` ↔ B-8 `b8K`): at `t = X_x + Y_y` with B-7's representatives
`u b₁ x̄/q₁`, `w b₂ ȳ/q₂`, B-7's kernel equals B-8's kernel with the representatives reduced mod
`1` (`b8xVal`), for units `x (q₁)`, `y (q₂)` with integer inverses. -/
theorem kerK_repX_eq_b8K (V0 : ℝ → ℝ) (l B α : ℝ) (q1 q2 : ℕ) (hq1 : 0 < q1) (hq2 : 0 < q2)
    (u w : ℤ) (b1 b2 x y : ℕ) (xi yi : ℤ) (hxi : (x : ℤ) * xi ≡ 1 [ZMOD q1])
    (hyi : (y : ℤ) * yi ≡ 1 [ZMOD q2]) :
    kerK V0 l B α x y (repX u b1 q1 xi + repX w b2 q2 yi)
      = b8K V0 (l / B) (α * l) (b8xVal q1 (u * b1) x) (b8xVal q2 (w * b2) y) x y := by
  obtain ⟨m1, h1⟩ := b8xVal_eq_repX_add q1 hq1 u b1 x xi hxi
  obtain ⟨m2, h2⟩ := b8xVal_eq_repX_add q2 hq2 w b2 y yi hyi
  rw [← kerK_eq_b8K, h1, h2]
  have : repX u b1 q1 xi + m1 + (repX w b2 q2 yi + m2)
      = (repX u b1 q1 xi + repX w b2 q2 yi) + ((m1 + m2 : ℤ) : ℝ) := by push_cast; ring
  rw [this, kerK_add_int]

/-- `bilinD` of B-7 is `b8D X X` of B-8. -/
theorem bilinD_eq_b8D (X : Finset ℕ) (c' d' : ℕ → ℂ) (K : ℕ → ℕ → ℂ) :
    bilinD X c' d' K = b8D X X c' d' K := rfl

/-- The units mod `q` of a set of short variables, as a `Finset ℤ` (B-8's `X`). -/
def unitsZ (X : Finset ℕ) (q : ℕ) : Finset ℤ :=
  (X.filter (fun x => Nat.Coprime x q)).image (fun x : ℕ => (x : ℤ))

theorem unitsZ_isUnit (X : Finset ℕ) (q : ℕ) : ∀ x ∈ unitsZ X q, IsUnit (x : ZMod q) := by
  intro x hx
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
  have hc := (Finset.mem_filter.1 hn).2
  rw [Int.cast_natCast]
  exact (ZMod.unitOfCoprime n hc).isUnit

theorem unitsZ_card_le (X : Finset ℕ) (q : ℕ) : (unitsZ X q).card ≤ X.card :=
  (Finset.card_image_le).trans (Finset.card_filter_le _ _)

theorem unitsZ_sub (X : Finset ℕ) (q : ℕ) (S : Finset ℤ) (hS : ∀ x ∈ X, (x : ℤ) ∈ S) :
    unitsZ X q ⊆ S := by
  intro x hx
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
  exact hS n (Finset.mem_filter.1 hn).1

/-- **Step 1: B-7's output in B-8's shape** (`prop:both`, ll. 2152–2162 → 2164). For one shift
`(u, w)` with `uv + wp = 1`, units `b_{gp}`, `b_{gv}` and one-bounded `c`:
`|G(gp, gv)| ≤ |b8D X₁ X₂ c₈ d₈ K₈|`, `X₁ = unitsZ X (gp)`, `X₂ = unitsZ X (gv)`, `|c₈|, |d₈| ≤ 1`,
`K₈(x,y) = b8K V₀ (l/B) (αl) (b8xVal (gp) (u b_{gp}) x) (b8xVal (gv) (w b_{gv}) y) x y`, `l = gpv`.
This is the input format of `b8_averaged_abstract` / `b8_averaged_cauchy` / `b8_B2`
(`κ = ℤ`, `X (cls ω) = X₁`, `Y ω = X₂`, `s = l/B`, `a = αl`, `β = u b_{gp}`,
`Yv ω = b8xVal (gv) (w b_{gv})`). Rigor: proved in Lean (standard axioms). -/
theorem b7_D_to_b8 (X Nset : Finset ℕ) (V0 : ℝ → ℝ) (B α : ℝ) (hB : 0 < B)
    (hV0 : ∀ t : ℝ, t ≤ 0 → V0 t = 0) (hNset : ∀ n : ℕ, V0 (n / B) ≠ 0 → n ∈ Nset)
    (c : ℕ → ℂ) (hc1 : ∀ x, ‖c x‖ ≤ 1) (b : ℕ → ℕ) (g p v : ℕ) (hg : 0 < g) (hp : 0 < p)
    (hv : 0 < v) (hb1 : Nat.Coprime (b (g * p)) (g * p)) (hb2 : Nat.Coprime (b (g * v)) (g * v))
    (u w : ℤ) (huw : u * v + w * p = 1) :
    ∃ c8 d8 : ℤ → ℂ, (∀ x, ‖c8 x‖ ≤ 1) ∧ (∀ y, ‖d8 y‖ ≤ 1) ∧
      ‖cauchyG X Nset (fun n => V0 (n / B)) α c b (g * p) (g * v)‖
        ≤ ‖b8D (unitsZ X (g * p)) (unitsZ X (g * v)) c8 d8
            (fun x y => b8K V0 (((g * p * v : ℕ) : ℝ) / B) (α * ((g * p * v : ℕ) : ℝ))
              (b8xVal (g * p) (u * (b (g * p) : ℤ)) x)
              (b8xVal (g * v) (w * (b (g * v) : ℤ)) y) x y)‖ := by
  have hq1 : 0 < g * p := Nat.mul_pos hg hp
  have hq2 : 0 < g * v := Nat.mul_pos hg hv
  set xi : ℕ → ℤ := fun x => (((x : ZMod (g * p))⁻¹).val : ℤ) with hxi_def
  set yi : ℕ → ℤ := fun y => (((y : ZMod (g * v))⁻¹).val : ℤ) with hyi_def
  have hxi : ∀ x, Nat.Coprime x (g * p) → (x : ℤ) * xi x ≡ 1 [ZMOD (g * p : ℕ)] :=
    fun x hx => inv_val_spec x (g * p) hq1 hx
  have hyi : ∀ y, Nat.Coprime y (g * v) → (y : ℤ) * yi y ≡ 1 [ZMOD (g * v : ℕ)] :=
    fun y hy => inv_val_spec y (g * v) hq2 hy
  obtain ⟨c', d', hc', hd', hc0, hd0, hG⟩ := b7_cauchyG_le_D X Nset V0 B α hB hV0 hNset c b g p v
    (g * p) (g * v) hg hp hv rfl rfl hb1 hb2 u w huw xi yi hxi hyi
  refine ⟨fun z => c' z.toNat, fun z => d' z.toNat, fun z => (hc' _).trans (hc1 _),
    fun z => (hd' _).trans (hc1 _), hG.trans (le_of_eq ?_)⟩
  congr 1
  have hinj : ∀ a ∈ X.filter (fun x => Nat.Coprime x (g * p)), ∀ a' ∈ X.filter
      (fun x => Nat.Coprime x (g * p)), ((a : ℤ) = (a' : ℤ)) → a = a' :=
    fun a _ a' _ h => by exact_mod_cast h
  have hinj2 : ∀ a ∈ X.filter (fun x => Nat.Coprime x (g * v)), ∀ a' ∈ X.filter
      (fun x => Nat.Coprime x (g * v)), ((a : ℤ) = (a' : ℤ)) → a = a' :=
    fun a _ a' _ h => by exact_mod_cast h
  unfold bilinD b8D unitsZ
  rw [Finset.sum_image hinj, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hcx
  · rw [Finset.sum_image hinj2, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hcy
    · simp only [Int.toNat_natCast]
      rw [kerK_repX_eq_b8K V0 _ B α (g * p) (g * v) hq1 hq2 u w (b (g * p)) (b (g * v)) x y
        (xi x) (yi y) (hxi x hcx) (hyi y hcy)]
    · simp [hd0 y hcy]
  · simp [hc0 x hcx]

/-! ### 2. The marginal-domination bridge -/

/-- Sample index `ω = ((p, v), k)`: a moduli pair and a shift. -/
abbrev ShiftIdx := Σ _ : ℕ × ℕ, ℕ

/-- The paper's sample space for fixed `g` (ll. 2148–2150): pairs `(p, v) ∈ PV` and, for each, the
retained shifts `k` of B-6. -/
def shiftSamples (g : ℕ) (PV : Finset (ℕ × ℕ)) (u0 w0 : ℕ → ℕ → ℤ) : Finset ShiftIdx :=
  PV.sigma fun pv => retainedSet g pv.1 pv.2 (u0 pv.1 pv.2) (w0 pv.1 pv.2)

/-- The weight: denominator `P²` over `p, v`, uniform over the retained shifts. -/
def shiftWeight (g : ℕ) (P : ℝ) (u0 w0 : ℕ → ℕ → ℤ) (ω : ShiftIdx) : ℝ :=
  1 / P ^ 2 * (1 / ((retainedSet g ω.1.1 ω.1.2 (u0 ω.1.1 ω.1.2) (w0 ω.1.1 ω.1.2)).card : ℝ))

/-- The shifted Bézout coefficients `u_k = u₀ + kp`, `w_k = w₀ - kv`. -/
def shiftU (u0 : ℕ → ℕ → ℤ) (ω : ShiftIdx) : ℤ := u0 ω.1.1 ω.1.2 + ω.2 * ω.1.1
def shiftW (w0 : ℕ → ℕ → ℤ) (ω : ShiftIdx) : ℤ := w0 ω.1.1 ω.1.2 - ω.2 * ω.1.2

lemma sum_sigma_filter_fst {M : Type*} [AddCommMonoid M] (PV : Finset (ℕ × ℕ))
    (S : ℕ × ℕ → Finset ℕ) (p : ℕ) (h : ShiftIdx → M) :
    ∑ ω ∈ (PV.sigma S).filter (fun ω => ω.1.1 = p), h ω
      = ∑ v ∈ (PV.filter (fun pv => pv.1 = p)).image Prod.snd, ∑ k ∈ S (p, v), h ⟨(p, v), k⟩ := by
  rw [Finset.sum_image (fun a ha a' ha' e => by
    have h1 := (Finset.mem_filter.1 ha).2
    have h2 := (Finset.mem_filter.1 ha').2
    exact Prod.ext (h1.trans h2.symm) e)]
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun pv _ => ?_
  obtain ⟨p', v'⟩ := pv
  by_cases hp : p' = p
  · subst hp; simp
  · simp [hp]

lemma sum_sigma_filter_snd {M : Type*} [AddCommMonoid M] (PV : Finset (ℕ × ℕ))
    (S : ℕ × ℕ → Finset ℕ) (v : ℕ) (h : ShiftIdx → M) :
    ∑ ω ∈ (PV.sigma S).filter (fun ω => ω.1.2 = v), h ω
      = ∑ p ∈ (PV.filter (fun pv => pv.2 = v)).image Prod.fst, ∑ k ∈ S (p, v), h ⟨(p, v), k⟩ := by
  rw [Finset.sum_image (fun a ha a' ha' e => by
    have h1 := (Finset.mem_filter.1 ha).2
    have h2 := (Finset.mem_filter.1 ha').2
    exact Prod.ext e (h1.trans h2.symm))]
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun pv _ => ?_
  obtain ⟨p', v'⟩ := pv
  by_cases hv : v' = v
  · subst hv; simp
  · simp [hv]

/-- Multiplication by a unit permutes `ZMod q`. -/
lemma sum_mul_unit (q : ℕ) [NeZero q] (b : ℕ) (hb : Nat.Coprime b q) (F : ZMod q → ℝ) :
    ∑ r : ZMod q, F (r * (b : ZMod q)) = ∑ r, F r := by
  have := Equiv.sum_comp (Units.mulRight (ZMod.unitOfCoprime b hb)) F
  simpa [ZMod.coe_unitOfCoprime] using this

/-- **Step 2: B-8's `hmd` from B-6** (`prop:both`, ll. 2148–2150 → 2170). Fixed `g`; samples
`ω = ((p, v), k)`, weight `P⁻² · #retained⁻¹`, class `p`, multiplier `β = u_k b_{gp}`. For the class
`p` (with `P < p ≤ 2P`, `b_{gp}` a unit) and every `F ≥ 0` on `ZMod q₁`, `q₁ = gp`:
`Σ_{ω : class p} w(ω) F(β ω) ≤ 2·3^{ω(g)} · (1/P) / q₁ · Σ_b F b`, i.e. `hmd` with
`C_md = 2·3^{ω(g)}`, `m_p = 1/P`. Rigor: proved in Lean (standard axioms). -/
theorem b6_hmd_u (g : ℕ) (hg : 0 < g) (P : ℝ) (hP : 0 < P) (PV : Finset (ℕ × ℕ))
    (hPV : ∀ pv ∈ PV, P < pv.2 ∧ (pv.2 : ℝ) ≤ 2 * P) (u0 w0 : ℕ → ℕ → ℤ)
    (huw : ∀ pv ∈ PV, u0 pv.1 pv.2 * pv.2 + w0 pv.1 pv.2 * pv.1 = 1) (b : ℕ → ℕ) (p : ℕ)
    (hPp : P < p) (hp2 : (p : ℝ) ≤ 2 * P) (hb : Nat.Coprime (b (g * p)) (g * p))
    (q : ℕ) [NeZero q] (hq : q = g * p) (F : ZMod q → ℝ) (hF : ∀ r, 0 ≤ F r) :
    ∑ ω ∈ (shiftSamples g PV u0 w0).filter (fun ω => ω.1.1 = p),
        shiftWeight g P u0 w0 ω * F ((shiftU u0 ω * (b (g * ω.1.1) : ℤ) : ℤ) : ZMod q)
      ≤ 2 * 3 ^ g.primeFactors.card * (1 / P) / q * ∑ r, F r := by
  have hp : 0 < p := by
    have : (0 : ℝ) < p := hP.trans hPp
    exact_mod_cast this
  set Vp := (PV.filter (fun pv => pv.1 = p)).image Prod.snd with hVp
  have hVpP : ∀ v ∈ Vp, P < v ∧ (v : ℝ) ≤ 2 * P := by
    intro v hv
    obtain ⟨pv, hpv, rfl⟩ := Finset.mem_image.1 hv
    exact hPV pv (Finset.mem_filter.1 hpv).1
  have huwp : ∀ v ∈ Vp, u0 p v * v + w0 p v * p = 1 := by
    intro v hv
    obtain ⟨pv, hpv, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hpv
    have := huw pv h1
    rw [h2] at this
    exact this
  set f : ZMod q → ℝ := fun r => F (r * ((b (g * p) : ℕ) : ZMod q)) with hf
  have hf0 : ∀ r, 0 ≤ f r := fun r => hF _
  have hbq : Nat.Coprime (b (g * p)) q := hq ▸ hb
  have hsumf : ∑ r, f r = ∑ r, F r := sum_mul_unit q (b (g * p)) hbq F
  have hmarg := b6_marginal_u g p q hq hg hp P hP hPp hp2 Vp hVpP (fun v => u0 p v)
    (fun v => w0 p v) huwp f hf0
  unfold shiftSamples
  rw [sum_sigma_filter_fst]
  have hrw : ∀ v ∈ Vp, ∑ k ∈ retainedSet g p v (u0 p v) (w0 p v),
      shiftWeight g P u0 w0 ⟨(p, v), k⟩ *
        F ((shiftU u0 ⟨(p, v), k⟩ * (b (g * p) : ℤ) : ℤ) : ZMod q)
      = 1 / P * (1 / P * ((1 / ((retainedSet g p v (u0 p v) (w0 p v)).card : ℝ)) *
          ∑ k ∈ retainedSet g p v (u0 p v) (w0 p v), f ((u0 p v + k * p : ℤ) : ZMod q))) := by
    intro v _
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [shiftWeight, shiftU, hf]
    push_cast
    ring
  rw [Finset.sum_congr rfl hrw, ← Finset.mul_sum, ← Finset.mul_sum]
  have hP' : 0 ≤ 1 / P := by positivity
  calc 1 / P * (1 / P * ∑ v ∈ Vp, 1 / ((retainedSet g p v (u0 p v) (w0 p v)).card : ℝ) *
        ∑ k ∈ retainedSet g p v (u0 p v) (w0 p v), f ((u0 p v + k * p : ℤ) : ZMod q))
      ≤ 1 / P * (2 * 3 ^ g.primeFactors.card * ((1 / (q : ℝ)) * ∑ r, f r)) :=
        mul_le_mul_of_nonneg_left hmarg hP'
    _ = 2 * 3 ^ g.primeFactors.card * (1 / P) / q * ∑ r, F r := by
        rw [hsumf]; ring

/-- The symmetric `w`-side domination (class `v`, multiplier `w_k b_{gv}`), from `b6_marginal_w`.
Not needed by B-8 (which only uses the `u`-side); recorded for the `Y`-side of the later steps. -/
theorem b6_hmd_w (g : ℕ) (hg : 0 < g) (P : ℝ) (hP : 0 < P) (PV : Finset (ℕ × ℕ))
    (hPV : ∀ pv ∈ PV, P < pv.1 ∧ (pv.1 : ℝ) ≤ 2 * P) (u0 w0 : ℕ → ℕ → ℤ)
    (huw : ∀ pv ∈ PV, u0 pv.1 pv.2 * pv.2 + w0 pv.1 pv.2 * pv.1 = 1) (b : ℕ → ℕ) (v : ℕ)
    (hPv : P < v) (hv2 : (v : ℝ) ≤ 2 * P) (hb : Nat.Coprime (b (g * v)) (g * v))
    (q : ℕ) [NeZero q] (hq : q = g * v) (F : ZMod q → ℝ) (hF : ∀ r, 0 ≤ F r) :
    ∑ ω ∈ (shiftSamples g PV u0 w0).filter (fun ω => ω.1.2 = v),
        shiftWeight g P u0 w0 ω * F ((shiftW w0 ω * (b (g * ω.1.2) : ℤ) : ℤ) : ZMod q)
      ≤ 2 * 3 ^ g.primeFactors.card * (1 / P) / q * ∑ r, F r := by
  have hv : 0 < v := by
    have : (0 : ℝ) < v := hP.trans hPv
    exact_mod_cast this
  set Pv := (PV.filter (fun pv => pv.2 = v)).image Prod.fst with hPvd
  have hPvP : ∀ p ∈ Pv, P < p ∧ (p : ℝ) ≤ 2 * P := by
    intro p hp
    obtain ⟨pv, hpv, rfl⟩ := Finset.mem_image.1 hp
    exact hPV pv (Finset.mem_filter.1 hpv).1
  have huwv : ∀ p ∈ Pv, u0 p v * v + w0 p v * p = 1 := by
    intro p hp
    obtain ⟨pv, hpv, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hpv
    have := huw pv h1
    rw [h2] at this
    exact this
  set f : ZMod q → ℝ := fun r => F (r * ((b (g * v) : ℕ) : ZMod q)) with hf
  have hf0 : ∀ r, 0 ≤ f r := fun r => hF _
  have hbq : Nat.Coprime (b (g * v)) q := hq ▸ hb
  have hsumf : ∑ r, f r = ∑ r, F r := sum_mul_unit q (b (g * v)) hbq F
  have hmarg := b6_marginal_w g v q hq hg hv P hP hPv hv2 Pv hPvP (fun p => u0 p v)
    (fun p => w0 p v) huwv f hf0
  unfold shiftSamples
  rw [sum_sigma_filter_snd]
  have hrw : ∀ p ∈ Pv, ∑ k ∈ retainedSet g p v (u0 p v) (w0 p v),
      shiftWeight g P u0 w0 ⟨(p, v), k⟩ *
        F ((shiftW w0 ⟨(p, v), k⟩ * (b (g * v) : ℤ) : ℤ) : ZMod q)
      = 1 / P * (1 / P * ((1 / ((retainedSet g p v (u0 p v) (w0 p v)).card : ℝ)) *
          ∑ k ∈ retainedSet g p v (u0 p v) (w0 p v), f ((w0 p v - k * v : ℤ) : ZMod q))) := by
    intro p _
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [shiftWeight, shiftW, hf]
    push_cast
    ring
  rw [Finset.sum_congr rfl hrw, ← Finset.mul_sum, ← Finset.mul_sum]
  have hP' : 0 ≤ 1 / P := by positivity
  calc 1 / P * (1 / P * ∑ p ∈ Pv, 1 / ((retainedSet g p v (u0 p v) (w0 p v)).card : ℝ) *
        ∑ k ∈ retainedSet g p v (u0 p v) (w0 p v), f ((w0 p v - k * v : ℤ) : ZMod q))
      ≤ 1 / P * (2 * 3 ^ g.primeFactors.card * ((1 / (q : ℝ)) * ∑ r, f r)) :=
        mul_le_mul_of_nonneg_left hmarg hP'
    _ = 2 * 3 ^ g.primeFactors.card * (1 / P) / q * ∑ r, F r := by
        rw [hsumf]; ring

/-! ### 3. From `G` to (B2) -/

/-- The kernel `K_ω` of l. 2160 for the sample `ω = ((p, v), k)`: `l = gpv`, `s = l/B`, `a = αl`,
`X_x = (u_k b_{gp} x̄ mod gp)/(gp)`, `Y_y = (w_k b_{gv} ȳ mod gv)/(gv)`. -/
def kerB8 (V0 : ℝ → ℝ) (B α : ℝ) (b : ℕ → ℕ) (g : ℕ) (u0 w0 : ℕ → ℕ → ℤ) (ω : ShiftIdx) :
    ℤ → ℤ → ℂ :=
  fun x y => b8K V0 (((g * ω.1.1 * ω.1.2 : ℕ) : ℝ) / B) (α * ((g * ω.1.1 * ω.1.2 : ℕ) : ℝ))
    (b8xVal (g * ω.1.1) (shiftU u0 ω * (b (g * ω.1.1) : ℤ)) x)
    (b8xVal (g * ω.1.2) (shiftW w0 ω * (b (g * ω.1.2) : ℤ)) y) x y

/-- The shift average has mass one per pair: `Σ_ω w(ω) h(p, v) = P⁻² Σ_{(p,v)} h(p, v)`. -/
lemma shift_mass (g : ℕ) (hg : 0 < g) (P : ℝ) (PV : Finset (ℕ × ℕ)) (u0 w0 : ℕ → ℕ → ℤ)
    (huw : ∀ pv ∈ PV, u0 pv.1 pv.2 * pv.2 + w0 pv.1 pv.2 * pv.1 = 1) (h : ℕ × ℕ → ℝ) :
    ∑ ω ∈ shiftSamples g PV u0 w0, shiftWeight g P u0 w0 ω * h ω.1
      = ∑ pv ∈ PV, 1 / P ^ 2 * h pv := by
  unfold shiftSamples
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun pv hpv => ?_
  have hd := retained_density g pv.1 pv.2 hg (u0 pv.1 pv.2) (w0 pv.1 pv.2) (huw pv hpv)
  have hne : (retainedSet g pv.1 pv.2 (u0 pv.1 pv.2) (w0 pv.1 pv.2)).card ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hd; omega
  have hne' : ((retainedSet g pv.1 pv.2 (u0 pv.1 pv.2) (w0 pv.1 pv.2)).card : ℝ) ≠ 0 := by
    exact_mod_cast hne
  simp only [shiftWeight, Finset.sum_const, nsmul_eq_mul]
  field_simp

open Classical in
/-- **Step 3: from the paper's `G` to (B2)** (`prop:both`, ll. 2146–2179), for fixed `g`.

Samples: moduli pairs `(p, v) ∈ PV` (`p ∈ Ps`, `P < p, v ≤ 2P`, Bézout `u₀ v + w₀ p = 1`), and the
retained shifts `k` of B-6; weight `P⁻² #retained⁻¹` (`shiftWeight`). `G(gp, gv)` is B-3/B-7's
`cauchyG` with the majorant `V₀(n/B)` of the long variable (`V₀ = 0` on `(-∞, 0]` and off
`[-c_V, c_V]`, `Nset ⊇ supp`), one-bounded `c`, units `b_q`. Short variables `X ⊆ [a₀, a₀ + H]`,
enlarged sets `X' ⊇ X`, `Y' ⊇ X` with majorants `ψ_x, ψ_y` (`≥ 0` on `X'`, `Y'`, `≥ 1` on `X`).
With `|X| ≤ 2A`, `H ≤ A`, `L ≤ A`, `L ≤ gp`, `(2c_V B/P) L ≤ κ gp`, `τ(gp) ≤ T`:
`((P⁻² Σ_{(p,v)} |G(gp,gv)|)/(A²/L))⁴ ≤ 4 (|PV|/P²)² · 2·3^{ω(g)} · (|Ps|/P) · (8κ+4T+6) · (L³/A⁴)
  · Σ_ω w(ω) Σ_{x,x'∈X'} ψ_x(x)ψ_x(x') |Σ_{y∈Y'} ψ_y(y) K_ω(x',y) \overline{K_ω(x,y)}|²`.
The loss `2·3^{ω(g)} ≤ 2τ(g)²` is B-6's; the rest is B-8's. Rigor: proved in Lean (standard
axioms). -/
theorem b678_G_to_B2 (g : ℕ) (hg : 0 < g) (P : ℝ) (hP : 0 < P)
    (PV : Finset (ℕ × ℕ)) (Ps : Finset ℕ)
    (hPV : ∀ pv ∈ PV, pv.1 ∈ Ps ∧ P < pv.2 ∧ (pv.2 : ℝ) ≤ 2 * P)
    (hPs : ∀ p ∈ Ps, P < p ∧ (p : ℝ) ≤ 2 * P)
    (u0 w0 : ℕ → ℕ → ℤ) (huw : ∀ pv ∈ PV, u0 pv.1 pv.2 * pv.2 + w0 pv.1 pv.2 * pv.1 = 1)
    (X Nset : Finset ℕ) (V0 : ℝ → ℝ) (B α : ℝ) (hB : 0 < B)
    (hV0 : ∀ t : ℝ, t ≤ 0 → V0 t = 0) (hNset : ∀ n : ℕ, V0 (n / B) ≠ 0 → n ∈ Nset)
    (cV : ℝ) (hcV : 0 ≤ cV) (hV : ∀ r, cV < |r| → V0 r = 0)
    (c : ℕ → ℂ) (hc1 : ∀ x, ‖c x‖ ≤ 1) (b : ℕ → ℕ)
    (hbP : ∀ p ∈ Ps, Nat.Coprime (b (g * p)) (g * p))
    (hbV : ∀ pv ∈ PV, Nat.Coprime (b (g * pv.2)) (g * pv.2))
    (a0 : ℤ) (H : ℕ) (hXint : ∀ x ∈ X, a0 ≤ (x : ℤ) ∧ (x : ℤ) ≤ a0 + H)
    (Xp Yp : Finset ℤ) (hXp : ∀ x ∈ X, (x : ℤ) ∈ Xp) (hYp : ∀ y ∈ X, (y : ℤ) ∈ Yp)
    (ψx ψy : ℤ → ℝ) (hψx0 : ∀ x ∈ Xp, 0 ≤ ψx x) (hψx1 : ∀ x ∈ X, 1 ≤ ψx x)
    (hψy0 : ∀ y ∈ Yp, 0 ≤ ψy y) (hψy1 : ∀ y ∈ X, 1 ≤ ψy y)
    (A L κ T : ℝ) (hA : 0 < A) (hL : 0 < L) (hLA : L ≤ A) (hκ : 0 ≤ κ)
    (hXc : (X.card : ℝ) ≤ 2 * A) (hH : (H : ℝ) ≤ A)
    (hLq : ∀ p ∈ Ps, L ≤ ((g * p : ℕ) : ℝ))
    (hRL : ∀ p ∈ Ps, 2 * cV * B / P * L ≤ κ * ((g * p : ℕ) : ℝ))
    (hT0 : 0 ≤ T) (hT : ∀ p ∈ Ps, ((g * p).divisors.card : ℝ) ≤ T) :
    (((1 / P ^ 2) * ∑ pv ∈ PV,
        ‖cauchyG X Nset (fun n => V0 (n / B)) α c b (g * pv.1) (g * pv.2)‖) / (A ^ 2 / L)) ^ 4
      ≤ 4 * ((PV.card : ℝ) / P ^ 2) ^ 2 * (2 * 3 ^ g.primeFactors.card) * ((Ps.card : ℝ) / P)
          * (8 * κ + 4 * T + 6) * (L ^ 3 / A ^ 4)
          * ∑ ω ∈ shiftSamples g PV u0 w0, shiftWeight g P u0 w0 ω *
              ∑ x ∈ Xp, ∑ x' ∈ Xp, ψx x * ψx x' *
                ‖b8T Yp ψy (kerB8 V0 B α b g u0 w0 ω) x x'‖ ^ 2 := by
  set Ω := shiftSamples g PV u0 w0 with hΩ
  set w := shiftWeight g P u0 w0 with hwdef
  have hmem : ∀ ω ∈ Ω, ω.1 ∈ PV := fun ω hω => (Finset.mem_sigma.1 hω).1
  have hposp : ∀ p ∈ Ps, 0 < p := fun p hp => by
    have : (0 : ℝ) < p := hP.trans (hPs p hp).1
    exact_mod_cast this
  have hposv : ∀ pv ∈ PV, 0 < pv.2 := fun pv hpv => by
    have : (0 : ℝ) < pv.2 := hP.trans (hPV pv hpv).2.1
    exact_mod_cast this
  have hqeq : ∀ p, 0 < p → max (g * p) 1 = g * p := fun p hp => max_eq_left (Nat.mul_pos hg hp)
  have hw : ∀ ω ∈ Ω, 0 ≤ w ω := fun ω _ => by simp only [hwdef, shiftWeight]; positivity
  -- B-7, one shift at a time
  have hex : ∀ ω : ShiftIdx, ∃ cd : (ℤ → ℂ) × (ℤ → ℂ), (∀ x, ‖cd.1 x‖ ≤ 1) ∧
      (∀ y, ‖cd.2 y‖ ≤ 1) ∧ (ω ∈ Ω →
        ‖cauchyG X Nset (fun n => V0 (n / B)) α c b (g * ω.1.1) (g * ω.1.2)‖
          ≤ ‖b8D (unitsZ X (g * ω.1.1)) (unitsZ X (g * ω.1.2)) cd.1 cd.2
              (kerB8 V0 B α b g u0 w0 ω)‖) := by
    intro ω
    by_cases hω : ω ∈ Ω
    · have h1 := hmem ω hω
      have hp1 := (hPV _ h1).1
      obtain ⟨c8, d8, hc8, hd8, hG⟩ := b7_D_to_b8 X Nset V0 B α hB hV0 hNset c hc1 b g ω.1.1 ω.1.2
        hg (hposp _ hp1) (hposv _ h1) (hbP _ hp1) (hbV _ h1) (shiftU u0 ω) (shiftW w0 ω)
        (by unfold shiftU shiftW; linear_combination huw _ h1)
      exact ⟨(c8, d8), hc8, hd8, fun _ => hG⟩
    · exact ⟨(0, 0), fun _ => by simp, fun _ => by simp, fun h => absurd h hω⟩
  choose cd hcd1 hcd2 hcdG using hex
  -- B-6 gives `hmd`
  have hmd : ∀ p ∈ Ps, ∀ [NeZero (max (g * p) 1)], ∀ F : ZMod (max (g * p) 1) → ℝ,
      (∀ r, 0 ≤ F r) →
      ∑ ω ∈ Ω.filter (fun ω => ω.1.1 = p),
          w ω * F ((shiftU u0 ω * (b (g * ω.1.1) : ℤ) : ℤ) : ZMod (max (g * p) 1))
        ≤ 2 * 3 ^ g.primeFactors.card * (1 / P) / ((max (g * p) 1 : ℕ) : ℝ) * ∑ r, F r := by
    intro p hp _ F hF
    exact b6_hmd_u g hg P hP PV (fun pv h => (hPV pv h).2) u0 w0 huw b p (hPs p hp).1
      (hPs p hp).2 (hbP p hp) (max (g * p) 1) (hqeq p (hposp p hp)) F hF
  have hB2 := b8_B2 Ω w hw Ps (fun ω => ω.1.1) (fun ω hω => (hPV _ (hmem ω hω)).1)
    (fun p => max (g * p) 1) (fun p => lt_of_lt_of_le one_pos (le_max_right _ _))
    (fun ω => shiftU u0 ω * (b (g * ω.1.1) : ℤ)) (2 * 3 ^ g.primeFactors.card) (by positivity)
    (fun _ => 1 / P) (fun _ _ => by positivity)
    (fun p hp _ F hF => by convert hmd p hp F hF)
    (fun p => unitsZ X (max (g * p) 1)) (fun _ => Xp) (fun _ => a0) H
    (fun p x hx => by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
      exact hXint n (Finset.mem_filter.1 hn).1)
    (fun p => unitsZ_isUnit X _) (fun p => unitsZ_sub X _ Xp hXp) ψx (fun _ => hψx0)
    (fun p x hx => by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
      exact hψx1 n (Finset.mem_filter.1 hn).1)
    (fun ω => unitsZ X (g * ω.1.2)) (fun _ => Yp) (fun ω _ => unitsZ_sub X _ Yp hYp) ψy
    (fun _ _ => hψy0)
    (fun ω _ y hy => by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hy
      exact hψy1 n (Finset.mem_filter.1 hn).1)
    (fun ω => (cd ω).1) (fun ω => (cd ω).2) (fun ω => hcd1 ω) (fun ω => hcd2 ω) V0 cV hV
    (fun ω => ((g * ω.1.1 * ω.1.2 : ℕ) : ℝ) / B) (fun ω => α * ((g * ω.1.1 * ω.1.2 : ℕ) : ℝ))
    (fun ω hω => by
      have h1 := hmem ω hω
      have := Nat.mul_pos (Nat.mul_pos hg (hposp _ (hPV _ h1).1)) (hposv _ h1)
      positivity)
    (fun ω y => b8xVal (g * ω.1.2) (shiftW w0 ω * (b (g * ω.1.2) : ℤ)) y)
    (fun _ => 2 * cV * B / P) (fun _ => by positivity)
    (fun ω hω => by
      have h1 := hmem ω hω
      have hp := hposp _ (hPV _ h1).1
      have hv := hposv _ h1
      have hvP := (hPV _ h1).2.1
      rw [hqeq _ hp]
      have hgr : (0 : ℝ) < g := by exact_mod_cast hg
      have hpr : (0 : ℝ) < ω.1.1 := by exact_mod_cast hp
      have hvr : (0 : ℝ) < ω.1.2 := by exact_mod_cast hv
      have e : 2 * cV * ((g * ω.1.1 : ℕ) : ℝ) / (((g * ω.1.1 * ω.1.2 : ℕ) : ℝ) / B)
          = 2 * cV * B / ω.1.2 := by
        push_cast; field_simp
      rw [e]
      exact div_le_div_of_nonneg_left (by positivity) hP hvP.le)
    A L κ T ((Ps.card : ℝ) / P) hA hL hLA hκ
    (fun p _ => (by exact_mod_cast unitsZ_card_le X _ : ((unitsZ X _).card : ℝ) ≤ X.card).trans hXc)
    (fun ω _ => (by exact_mod_cast unitsZ_card_le X _ : ((unitsZ X _).card : ℝ) ≤ X.card).trans hXc)
    hH
    (fun p hp => by rw [hqeq _ (hposp p hp)]; exact hLq p hp)
    (fun p hp => by rw [hqeq _ (hposp p hp)]; exact hRL p hp)
    hT0 (fun p hp => by rw [hqeq _ (hposp p hp)]; exact hT p hp)
    (by simp [Finset.sum_const, div_eq_mul_inv])
  beta_reduce at hB2
  -- the total mass and `E|G|`
  have hM : ∑ ω ∈ Ω, w ω = (PV.card : ℝ) / P ^ 2 := by
    have := shift_mass g hg P PV u0 w0 huw (fun _ => 1)
    simp only [mul_one] at this
    rw [hΩ, hwdef, this, Finset.sum_const, nsmul_eq_mul]; ring
  have hEG : (1 / P ^ 2) * ∑ pv ∈ PV,
        ‖cauchyG X Nset (fun n => V0 (n / B)) α c b (g * pv.1) (g * pv.2)‖
      ≤ ∑ ω ∈ Ω, w ω * ‖b8D (unitsZ X (max (g * ω.1.1) 1)) (unitsZ X (g * ω.1.2)) (cd ω).1
          (cd ω).2 (fun x y => b8K V0 (((g * ω.1.1 * ω.1.2 : ℕ) : ℝ) / B)
            (α * ((g * ω.1.1 * ω.1.2 : ℕ) : ℝ))
            (b8xVal (max (g * ω.1.1) 1) (shiftU u0 ω * (b (g * ω.1.1) : ℤ)) x)
            (b8xVal (g * ω.1.2) (shiftW w0 ω * (b (g * ω.1.2) : ℤ)) y) x y)‖ := by
    rw [Finset.mul_sum, ← shift_mass g hg P PV u0 w0 huw
      (fun pv => ‖cauchyG X Nset (fun n => V0 (n / B)) α c b (g * pv.1) (g * pv.2)‖)]
    refine Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left ?_ (hw ω hω)
    rw [hqeq _ (hposp _ (hPV _ (hmem ω hω)).1)]
    exact hcdG ω hω
  have hS : ∑ ω ∈ Ω, w ω * ∑ x ∈ Xp, ∑ x' ∈ Xp, ψx x * ψx x' *
        ‖b8T Yp ψy (fun x y => b8K V0 (((g * ω.1.1 * ω.1.2 : ℕ) : ℝ) / B)
            (α * ((g * ω.1.1 * ω.1.2 : ℕ) : ℝ))
            (b8xVal (max (g * ω.1.1) 1) (shiftU u0 ω * (b (g * ω.1.1) : ℤ)) x)
            (b8xVal (g * ω.1.2) (shiftW w0 ω * (b (g * ω.1.2) : ℤ)) y) x y) x x'‖ ^ 2
      = ∑ ω ∈ Ω, w ω * ∑ x ∈ Xp, ∑ x' ∈ Xp, ψx x * ψx x' *
          ‖b8T Yp ψy (kerB8 V0 B α b g u0 w0 ω) x x'‖ ^ 2 := by
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [hqeq _ (hposp _ (hPV _ (hmem ω hω)).1)]
    rfl
  have hG0 : 0 ≤ (1 / P ^ 2) * ∑ pv ∈ PV,
      ‖cauchyG X Nset (fun n => V0 (n / B)) α c b (g * pv.1) (g * pv.2)‖ := by
    have : 0 ≤ ∑ pv ∈ PV,
        ‖cauchyG X Nset (fun n => V0 (n / B)) α c b (g * pv.1) (g * pv.2)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    positivity
  have hAL : 0 < A ^ 2 / L := by positivity
  calc (((1 / P ^ 2) * ∑ pv ∈ PV,
        ‖cauchyG X Nset (fun n => V0 (n / B)) α c b (g * pv.1) (g * pv.2)‖) / (A ^ 2 / L)) ^ 4
      ≤ ((∑ ω ∈ Ω, w ω * ‖b8D (unitsZ X (max (g * ω.1.1) 1)) (unitsZ X (g * ω.1.2)) (cd ω).1
          (cd ω).2 (fun x y => b8K V0 (((g * ω.1.1 * ω.1.2 : ℕ) : ℝ) / B)
            (α * ((g * ω.1.1 * ω.1.2 : ℕ) : ℝ))
            (b8xVal (max (g * ω.1.1) 1) (shiftU u0 ω * (b (g * ω.1.1) : ℤ)) x)
            (b8xVal (g * ω.1.2) (shiftW w0 ω * (b (g * ω.1.2) : ℤ)) y) x y)‖) / (A ^ 2 / L)) ^ 4 := by
        gcongr
    _ ≤ _ := hB2
    _ = _ := by rw [hM, hS]

end DigitSums.H1.RedM

#print axioms DigitSums.H1.RedM.kerK_eq_b8K
#print axioms DigitSums.H1.RedM.kerK_repX_eq_b8K
#print axioms DigitSums.H1.RedM.b7_D_to_b8
#print axioms DigitSums.H1.RedM.b6_hmd_u
#print axioms DigitSums.H1.RedM.b6_hmd_w
#print axioms DigitSums.H1.RedM.b678_G_to_B2
