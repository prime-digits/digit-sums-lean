import Mathlib
import DigitSums.H1.IntervalFourier
import DigitSums.H1.LargeSieve
import DigitSums.H1.RedMCauchyY

/-!
# B-7: the compatibility condition in additive characters; `|G| ≤ |D|` with kernel `K(x,y)`

Source: `notes/duet/inputs-final-papers/v3.0/Paper1-v3.0.tex`, proof of `prop:both`, ll. 2152–2162:
"Use `x,y` henceforth for the two short variables. On units put `X_x = u b_{q₁} x̄/q₁`,
`Y_y = w b_{q₂} ȳ/q₂ (mod 1)`. For compatible pairs `X_x + Y_y` is the common CRT representative
divided by `l`. Expand compatibility `b_{q₁} x̄ = b_{q₂} ȳ (mod g)` in additive characters with
total coefficient mass one. Thus for each shift `|G|` is bounded by the supremum over one-bounded
row and column weights of `|D| = |Σ*_{x,y} c'_x d'_y K(x,y)|`,
`K(x,y) = Σ_{k∈ℤ} V((l/B)(X_x+Y_y+k)) e(α l (x-y)(X_x+Y_y+k))`."

Setting. `G = cauchyG X Y' V α c b q₁ q₂` (`RedMCauchyY`, the output of B-3) with the weight
`V(n) = V₀(n/B)` on the long variable `n ∈ Y'`; the short variables `m, m'` of `cauchyG` are the
text's `x, y`. `q₁ = gp`, `q₂ = gv`, `l = gpv`, and `(u, w)` is any Bézout pair `uv + wp = 1`
(so every shift `(u + kp, w - kv)`, cf. `RedMDispersion.shift_bezout`). Inverses `x̄ = xi x`,
`ȳ = yi y` are arbitrary integer inverses; `inv_val_spec` shows the canonical `ZMod` inverse
qualifies, and `kerK_add_int` shows `K` only sees `X_x + Y_y` modulo `1`.
`X_x = repX u (b q₁) q₁ (xi x)`, `Y_y = repX w (b q₂) q₂ (yi y)`, `K = kerK V₀ l B α x y (X_x + Y_y)`.

Results (no loss at all: these are identities and a pigeonhole, no `N^{o(1)}` factor):
* `pair_sum_eq_kernel`: the inner `n`-sum of `G` for the pair `(x, y)` equals `K(x,y)` if
  `(x,q₁) = (y,q₂) = 1` and `b_{q₁}x̄ ≡ b_{q₂}ȳ (g)`, and `0` otherwise (exact).
* `cauchyG_char_expand`: `G = (1/g) Σ_{h<g} D_h` exactly, with
  `D_h = Σ_{x,y∈X} c'_h(x) d'_h(y) K(x,y)`, `c'_h(x) = 1_{(x,q₁)=1} c_x e(-h b_{q₁} x̄/g)`,
  `d'_h(y) = 1_{(y,q₂)=1} c̄_y e(h b_{q₂} ȳ/g)` (total coefficient mass `g · (1/g) = 1`).
* `b7_cauchyG_le_D` (main): there are weights `c', d'` with `|c'_x| ≤ |c_x|`, `|d'_y| ≤ |c_y|`,
  supported on units mod `q₁`, resp. `q₂`, such that `|G| ≤ |D|`.

Hypotheses needed beyond the text, all satisfied by the text's choice: `V₀(t) = 0` for `t ≤ 0`
(the majorant `V(y/B)` of `1_{[B,2B]}` can be taken supported in `[1/2, 3]`) and `Y'` contains every
`n` with `V₀(n/B) ≠ 0` (so the `n`-sum is the full lattice sum defining `K`). The restriction of
`D` to units is automatic: a solution of `xn ≡ b_{q₁} (q₁)` with `b_{q₁}` a unit forces `x` to be a
unit (`coprime_of_mul_modEq`).

Notation clash in the text (not an error): before l. 2152, `y` is the long variable of length
`B`; from l. 2152 on, `x, y` are the two short variables `m, m'` of length `A`.

Rigor: proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators ComplexConjugate
noncomputable section
namespace DigitSums.H1.RedM

/-- Sum over one residue class of a finitely supported `F`, as a sum over the lattice. -/
theorem sum_class_eq_tsum (Y' : Finset ℕ) (F : ℤ → ℂ) (l : ℕ) (hl : 0 < l) (R : ℤ)
    (hF : ∀ n : ℤ, F n ≠ 0 → ∃ m ∈ Y', (m : ℤ) = n) :
    ∑ m ∈ Y', (if (m : ℤ) ≡ R [ZMOD l] then F m else 0) = ∑' k : ℤ, F (R + l * k) := by
  classical
  set S := Y'.filter (fun m : ℕ => (m : ℤ) ≡ R [ZMOD l]) with hS
  set φ : ℕ → ℤ := fun m => ((m : ℤ) - R) / l with hφ
  have hl' : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne'
  have hback : ∀ m ∈ S, R + l * φ m = m := by
    intro m hm
    have h := (Finset.mem_filter.1 hm).2
    have hd : (l : ℤ) ∣ (m : ℤ) - R := (Int.modEq_iff_dvd.1 h.symm)
    simp only [hφ]
    rw [Int.mul_ediv_cancel' hd]; ring
  have hinj : Set.InjOn φ S := by
    intro a ha b hb hab
    have h1 := hback a ha
    have h2 := hback b hb
    have : (a : ℤ) = b := by rw [← h1, ← h2, hab]
    exact_mod_cast this
  rw [tsum_eq_sum (s := S.image φ) ?_]
  · rw [Finset.sum_image hinj, ← Finset.sum_filter]
    exact Finset.sum_congr rfl fun m hm => by rw [hback m hm]
  · intro k hk
    by_contra hne
    obtain ⟨m, hm, hmk⟩ := hF _ hne
    apply hk
    refine Finset.mem_image.2 ⟨m, Finset.mem_filter.2 ⟨hm, ?_⟩, ?_⟩
    · rw [hmk]
      exact Int.modEq_iff_dvd.2 ⟨-k, by ring⟩
    · simp only [hφ, hmk]
      rw [show R + (l : ℤ) * k - R = l * k by ring, Int.mul_ediv_cancel_left _ hl']

/-- A solution of `x n ≡ b (q)` with `b` a unit forces `x` to be a unit. -/
lemma coprime_of_mul_modEq {x n b q : ℕ} (hb : Nat.Coprime b q) (h : x * n ≡ b [MOD q]) :
    Nat.Coprime x q := by
  rw [← ZMod.isUnit_iff_coprime]
  have h' : ((x * n : ℕ) : ZMod q) = (b : ZMod q) := (ZMod.natCast_eq_natCast_iff _ _ _).2 h
  have hu : IsUnit ((x * n : ℕ) : ZMod q) := by rw [h']; exact (ZMod.isUnit_iff_coprime _ _).2 hb
  push_cast at hu
  exact isUnit_of_mul_isUnit_left hu

/-- For a unit `x` with inverse `xi`, `x n ≡ b (q) ↔ n ≡ b xi (q)`. -/
lemma mul_modEq_iff {x n b q : ℕ} {xi : ℤ} (hxi : (x : ℤ) * xi ≡ 1 [ZMOD q]) :
    x * n ≡ b [MOD q] ↔ (n : ℤ) ≡ b * xi [ZMOD q] := by
  rw [← Int.natCast_modEq_iff, ← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff]
  have h : ((x : ℤ) : ZMod q) * ((xi : ℤ) : ZMod q) = 1 := by
    have := (ZMod.intCast_eq_intCast_iff _ _ _).2 hxi; push_cast at this ⊢; exact this
  simp only [Int.cast_natCast] at h
  push_cast
  constructor
  · intro e; linear_combination (xi : ZMod q) * e - (n : ZMod q) * h
  · intro e; linear_combination (x : ZMod q) * e + (b : ZMod q) * h

/-- **CRT with a Bézout pair.** If `uv + wp = 1`, then for `r₁ ≡ r₂ (g)` the system
`n ≡ r₁ (gp)`, `n ≡ r₂ (gv)` is equivalent to `n ≡ uv r₁ + wp r₂ (gpv)`; for `r₁ ≢ r₂ (g)` it
has no solution. -/
lemma crt_iff (g p v : ℤ) (u w r1 r2 n : ℤ) (huw : u * v + w * p = 1) :
    (n ≡ r1 [ZMOD g * p] ∧ n ≡ r2 [ZMOD g * v]) ↔
      (r1 ≡ r2 [ZMOD g] ∧ n ≡ u * v * r1 + w * p * r2 [ZMOD g * p * v]) := by
  simp only [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    refine ⟨⟨v * t - p * s, by linear_combination ht - hs⟩, ⟨u * s + w * t, ?_⟩⟩
    linear_combination u * v * hs + w * p * ht + n * huw
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    refine ⟨⟨v * t - w * s, ?_⟩, ⟨p * t + u * s, ?_⟩⟩
    · linear_combination ht - w * p * hs - r1 * huw
    · linear_combination ht + u * v * hs - r2 * huw


/-- The kernel `K(x,y) = Σ_{k∈ℤ} V((l/B)(t+k)) e(α l (x-y)(t+k))` at the real representative
`t = X_x + Y_y`. -/
def kerK (V0 : ℝ → ℝ) (l B α : ℝ) (x y : ℕ) (t : ℝ) : ℂ :=
  ∑' k : ℤ, ((V0 (l / B * (t + k)) : ℝ) : ℂ) * Spec.e (α * l * ((x : ℝ) - y) * (t + k))

/-- The representative `u b x̄ / q` (`X_x`, resp. `Y_y` with `w`, `q₂`). -/
def repX (u : ℤ) (b q : ℕ) (xi : ℤ) : ℝ := ((u * b * xi : ℤ) : ℝ) / q

lemma e_mul_conj (a b : ℝ) : Spec.e a * conj (Spec.e b) = Spec.e (a - b) := by
  rw [LargeSieveAux.conj_e, sub_eq_add_neg, IntervalFourier_aux_e_add]

/-- **The inner `n`-sum of `G` is the kernel `K(x,y)`** (`prop:both`, v3.0 ll. 2152–2157).
For `uv + wp = 1`, `q₁ = gp`, `q₂ = gv`, `l = gpv`, units `b₁ (q₁)`, `b₂ (q₂)`, inverses `x̄ = xi`,
`ȳ = yi`, and a weight `V(n/B)` supported in `n > 0` and inside `Y'`:
`Σ_{n∈Y'} V(n/B) 1_{xn≡b₁(q₁), yn≡b₂(q₂)} e(αxn) e(-αyn)` equals `K(x,y)` when `x, y` are units
and `b₁x̄ ≡ b₂ȳ (g)`, and `0` otherwise. -/
theorem pair_sum_eq_kernel (Y' : Finset ℕ) (V0 : ℝ → ℝ) (B α : ℝ) (hB : 0 < B)
    (hV0 : ∀ t : ℝ, t ≤ 0 → V0 t = 0) (hY' : ∀ n : ℕ, V0 (n / B) ≠ 0 → n ∈ Y')
    (g p v : ℕ) (hg : 0 < g) (hp : 0 < p) (hv : 0 < v) (u w : ℤ)
    (huw : u * v + w * p = 1) (b1 b2 : ℕ) (hb1 : Nat.Coprime b1 (g * p))
    (hb2 : Nat.Coprime b2 (g * v)) (x y : ℕ) (xi yi : ℤ)
    (hxi : Nat.Coprime x (g * p) → (x : ℤ) * xi ≡ 1 [ZMOD (g * p : ℕ)])
    (hyi : Nat.Coprime y (g * v) → (y : ℤ) * yi ≡ 1 [ZMOD (g * v : ℕ)]) :
    ∑ n ∈ Y', ((V0 (n / B) : ℝ) : ℂ) *
        (if x * n ≡ b1 [MOD g * p] ∧ y * n ≡ b2 [MOD g * v]
          then Spec.e (α * (x * n : ℕ)) * conj (Spec.e (α * (y * n : ℕ))) else 0)
      = if Nat.Coprime x (g * p) ∧ Nat.Coprime y (g * v) ∧ (b1 * xi : ℤ) ≡ b2 * yi [ZMOD g]
        then kerK V0 (g * p * v : ℕ) B α x y (repX u b1 (g * p) xi + repX w b2 (g * v) yi)
        else 0 := by
  classical
  set R : ℤ := u * v * (b1 * xi) + w * p * (b2 * yi) with hR
  -- the system is equivalent to one class modulo `l`
  have hsys : ∀ n : ℕ, Nat.Coprime x (g * p) → Nat.Coprime y (g * v) →
      ((x * n ≡ b1 [MOD g * p] ∧ y * n ≡ b2 [MOD g * v]) ↔
        ((b1 * xi : ℤ) ≡ b2 * yi [ZMOD g] ∧ (n : ℤ) ≡ R [ZMOD (g * p * v : ℕ)])) := by
    intro n hx hy
    rw [mul_modEq_iff (hxi hx), mul_modEq_iff (hyi hy)]
    have := crt_iff g p v u w (b1 * xi) (b2 * yi) n huw
    push_cast at this ⊢
    exact this
  split_ifs with hc
  · obtain ⟨hx, hy, hcomp⟩ := hc
    set F : ℤ → ℂ := fun n => ((V0 (n / B) : ℝ) : ℂ) * Spec.e (α * ((x : ℝ) - y) * n) with hF
    have hterm : ∀ n ∈ Y', ((V0 (n / B) : ℝ) : ℂ) *
        (if x * n ≡ b1 [MOD g * p] ∧ y * n ≡ b2 [MOD g * v]
          then Spec.e (α * (x * n : ℕ)) * conj (Spec.e (α * (y * n : ℕ))) else 0)
        = if (n : ℤ) ≡ R [ZMOD (g * p * v : ℕ)] then F n else 0 := by
      intro n _
      by_cases hn : (n : ℤ) ≡ R [ZMOD (g * p * v : ℕ)]
      · rw [if_pos ((hsys n hx hy).2 ⟨hcomp, hn⟩), if_pos hn, e_mul_conj]
        simp only [hF]
        congr 2
        push_cast; ring_nf
      · rw [if_neg (fun h => hn ((hsys n hx hy).1 h).2), if_neg hn, mul_zero]
    rw [Finset.sum_congr rfl hterm, sum_class_eq_tsum Y' F (g * p * v)
      (Nat.mul_pos (Nat.mul_pos hg hp) hv) R ?_]
    · unfold kerK
      refine tsum_congr fun k => ?_
      have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
      have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      have hvr : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
      have hlt : ((g * p * v : ℕ) : ℝ) * (repX u b1 (g * p) xi + repX w b2 (g * v) yi) = R := by
        simp only [repX, hR]; push_cast; field_simp
      have hlin : (((R + ((g * p * v : ℕ) : ℤ) * k : ℤ)) : ℝ)
          = ((g * p * v : ℕ) : ℝ) * (repX u b1 (g * p) xi + repX w b2 (g * v) yi + k) := by
        rw [mul_add, hlt]; push_cast; ring
      simp only [hF]
      rw [hlin]
      set T := repX u b1 (g * p) xi + repX w b2 (g * v) yi
      have h1 : ((g * p * v : ℕ) : ℝ) * (T + k) / B = ((g * p * v : ℕ) : ℝ) / B * (T + k) := by ring
      have h2 : α * ((x : ℝ) - y) * (((g * p * v : ℕ) : ℝ) * (T + k))
          = α * ((g * p * v : ℕ) : ℝ) * ((x : ℝ) - y) * (T + k) := by ring
      rw [h1, h2]
    · intro n hn
      have hV : V0 (n / B) ≠ 0 := by
        intro h0; apply hn; simp only [hF, h0]; simp
      have hnpos : 0 < n := by
        by_contra h
        exact hV (hV0 _ (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast not_lt.1 h) hB.le))
      refine ⟨n.toNat, hY' _ ?_, Int.toNat_of_nonneg hnpos.le⟩
      have : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnpos.le
      rw [this]; exact hV
  · refine Finset.sum_eq_zero fun n _ => ?_
    rw [if_neg, mul_zero]
    rintro ⟨h1, h2⟩
    have hx := coprime_of_mul_modEq hb1 h1
    have hy := coprime_of_mul_modEq hb2 h2
    exact hc ⟨hx, hy, ((hsys n hx hy).1 ⟨h1, h2⟩).1⟩


/-- The bilinear form `D = Σ*_{x,y} c'_x d'_y K(x,y)` (the `*` is carried by the weights). -/
def bilinD (X : Finset ℕ) (c' d' : ℕ → ℂ) (K : ℕ → ℕ → ℂ) : ℂ :=
  ∑ x ∈ X, ∑ y ∈ X, c' x * d' y * K x y

/-- **Additive characters for the compatibility condition**, total coefficient mass one:
`1_{a ≡ b (g)} = (1/g) Σ_{h<g} e(-ha/g) e(hb/g)`. -/
lemma compat_expand (g : ℕ) (hg : 0 < g) (a b : ℤ) :
    (if a ≡ b [ZMOD g] then (1 : ℂ) else 0)
      = (1 / (g : ℂ)) * ∑ h ∈ Finset.range g,
          Spec.e (-(h * a : ℝ) / g) * Spec.e ((h * b : ℝ) / g) := by
  have hg' : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have hs := IntervalFourier_aux_sum g hg (b - a)
  have he : ∀ h ∈ Finset.range g, Spec.e (-(h * a : ℝ) / g) * Spec.e ((h * b : ℝ) / g)
      = Spec.e ((h : ℝ) * ((b - a : ℤ) : ℝ) / g) := by
    intro h _
    rw [← IntervalFourier_aux_e_add]; congr 1; push_cast; ring
  rw [Finset.sum_congr rfl he, hs]
  by_cases hd : (g : ℤ) ∣ b - a
  · rw [if_pos (Int.modEq_iff_dvd.2 hd), if_pos hd]; field_simp
  · rw [if_neg (fun h => hd (Int.modEq_iff_dvd.1 h)), if_neg hd, mul_zero]


/-- **`G` as a sum of the kernel over compatible unit pairs** (`prop:both`, ll. 2152–2157), for one
Bézout pair `(u, w)` (so for each shift). -/
theorem cauchyG_eq_kernel (X Y' : Finset ℕ) (V0 : ℝ → ℝ) (B α : ℝ) (hB : 0 < B)
    (hV0 : ∀ t : ℝ, t ≤ 0 → V0 t = 0) (hY' : ∀ n : ℕ, V0 (n / B) ≠ 0 → n ∈ Y')
    (c : ℕ → ℂ) (b : ℕ → ℕ) (g p v q1 q2 : ℕ) (hg : 0 < g) (hp : 0 < p) (hv : 0 < v)
    (hq1 : q1 = g * p) (hq2 : q2 = g * v) (hb1 : Nat.Coprime (b q1) q1)
    (hb2 : Nat.Coprime (b q2) q2) (u w : ℤ) (huw : u * v + w * p = 1) (xi yi : ℕ → ℤ)
    (hxi : ∀ x, Nat.Coprime x q1 → (x : ℤ) * xi x ≡ 1 [ZMOD q1])
    (hyi : ∀ y, Nat.Coprime y q2 → (y : ℤ) * yi y ≡ 1 [ZMOD q2]) :
    cauchyG X Y' (fun n => V0 (n / B)) α c b q1 q2
      = ∑ x ∈ X, ∑ y ∈ X, c x * conj (c y) *
          (if Nat.Coprime x q1 ∧ Nat.Coprime y q2 ∧ ((b q1 : ℤ) * xi x ≡ (b q2 : ℤ) * yi y [ZMOD g])
            then kerK V0 (g * p * v : ℕ) B α x y (repX u (b q1) q1 (xi x) + repX w (b q2) q2 (yi y))
            else 0) := by
  unfold cauchyG
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  subst hq1 hq2
  exact pair_sum_eq_kernel Y' V0 B α hB hV0 hY' g p v hg hp hv u w huw (b (g * p)) (b (g * v))
    hb1 hb2 x y (xi x) (yi y) (hxi x) (hyi y)


/-- The row weight `c'_h(x) = 1_{(x,q₁)=1} c_x e(-h b₁ x̄/g)`. -/
def rowW (c : ℕ → ℂ) (q1 g b1 : ℕ) (xi : ℕ → ℤ) (h : ℕ) (x : ℕ) : ℂ :=
  if Nat.Coprime x q1 then c x * Spec.e (-((h : ℝ) * ((b1 : ℤ) * xi x : ℤ)) / g) else 0

/-- The column weight `d'_h(y) = 1_{(y,q₂)=1} c̄_y e(h b₂ ȳ/g)`. -/
def colW (c : ℕ → ℂ) (q2 g b2 : ℕ) (yi : ℕ → ℤ) (h : ℕ) (y : ℕ) : ℂ :=
  if Nat.Coprime y q2 then conj (c y) * Spec.e (((h : ℝ) * ((b2 : ℤ) * yi y : ℤ)) / g) else 0

lemma norm_rowW_le (c : ℕ → ℂ) (q1 g b1 : ℕ) (xi : ℕ → ℤ) (h x : ℕ) :
    ‖rowW c q1 g b1 xi h x‖ ≤ ‖c x‖ := by
  unfold rowW; split_ifs
  · rw [norm_mul, IntervalFourierAux.norm_e, mul_one]
  · simp

lemma norm_colW_le (c : ℕ → ℂ) (q2 g b2 : ℕ) (yi : ℕ → ℤ) (h y : ℕ) :
    ‖colW c q2 g b2 yi h y‖ ≤ ‖c y‖ := by
  unfold colW; split_ifs
  · rw [norm_mul, IntervalFourierAux.norm_e, mul_one, Complex.norm_conj]
  · simp

/-- **Character expansion of `G`** (`prop:both`, ll. 2155–2157): exactly
`G = (1/g) Σ_{h<g} D_h`, `D_h = Σ*_{x,y} c'_h(x) d'_h(y) K(x,y)`. -/
theorem cauchyG_char_expand (X Y' : Finset ℕ) (V0 : ℝ → ℝ) (B α : ℝ) (hB : 0 < B)
    (hV0 : ∀ t : ℝ, t ≤ 0 → V0 t = 0) (hY' : ∀ n : ℕ, V0 (n / B) ≠ 0 → n ∈ Y')
    (c : ℕ → ℂ) (b : ℕ → ℕ) (g p v q1 q2 : ℕ) (hg : 0 < g) (hp : 0 < p) (hv : 0 < v)
    (hq1 : q1 = g * p) (hq2 : q2 = g * v) (hb1 : Nat.Coprime (b q1) q1)
    (hb2 : Nat.Coprime (b q2) q2) (u w : ℤ) (huw : u * v + w * p = 1) (xi yi : ℕ → ℤ)
    (hxi : ∀ x, Nat.Coprime x q1 → (x : ℤ) * xi x ≡ 1 [ZMOD q1])
    (hyi : ∀ y, Nat.Coprime y q2 → (y : ℤ) * yi y ≡ 1 [ZMOD q2]) :
    cauchyG X Y' (fun n => V0 (n / B)) α c b q1 q2
      = (1 / (g : ℂ)) * ∑ h ∈ Finset.range g,
          bilinD X (rowW c q1 g (b q1) xi h) (colW c q2 g (b q2) yi h)
            (fun x y => kerK V0 (g * p * v : ℕ) B α x y
              (repX u (b q1) q1 (xi x) + repX w (b q2) q2 (yi y))) := by
  rw [cauchyG_eq_kernel X Y' V0 B α hB hV0 hY' c b g p v q1 q2 hg hp hv hq1 hq2 hb1 hb2 u w huw
    xi yi hxi hyi]
  unfold bilinD
  set K : ℕ → ℕ → ℂ := fun x y => kerK V0 (g * p * v : ℕ) B α x y
    (repX u (b q1) q1 (xi x) + repX w (b q2) q2 (yi y)) with hK
  symm
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : Nat.Coprime x q1
  · by_cases hy : Nat.Coprime y q2
    · have hce := compat_expand g hg ((b q1 : ℤ) * xi x) ((b q2 : ℤ) * yi y)
      have e1 : (if Nat.Coprime x q1 ∧ Nat.Coprime y q2 ∧
            ((b q1 : ℤ) * xi x ≡ (b q2 : ℤ) * yi y [ZMOD g]) then K x y else 0)
          = (if ((b q1 : ℤ) * xi x ≡ (b q2 : ℤ) * yi y [ZMOD g]) then (1 : ℂ) else 0) * K x y := by
        by_cases hc : ((b q1 : ℤ) * xi x ≡ (b q2 : ℤ) * yi y [ZMOD g])
        · rw [if_pos ⟨hx, hy, hc⟩, if_pos hc, one_mul]
        · rw [if_neg (fun h => hc h.2.2), if_neg hc, zero_mul]
      rw [e1, hce]
      symm
      simp only [rowW, colW, if_pos hx, if_pos hy, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      push_cast
      ring
    · simp [hy, colW]
  · simp [hx, rowW]

/-- **B-7: reduction of `|G|` to one bilinear form with kernel `K`** (`prop:both`, v3.0
ll. 2152–2162). For one Bézout pair `(u, w)` (so for each shift), `|G(q₁,q₂)|` is at most
`|D|` for row and column weights bounded by `|c|` and supported on units. -/
theorem b7_cauchyG_le_D (X Y' : Finset ℕ) (V0 : ℝ → ℝ) (B α : ℝ) (hB : 0 < B)
    (hV0 : ∀ t : ℝ, t ≤ 0 → V0 t = 0) (hY' : ∀ n : ℕ, V0 (n / B) ≠ 0 → n ∈ Y')
    (c : ℕ → ℂ) (b : ℕ → ℕ) (g p v q1 q2 : ℕ) (hg : 0 < g) (hp : 0 < p) (hv : 0 < v)
    (hq1 : q1 = g * p) (hq2 : q2 = g * v) (hb1 : Nat.Coprime (b q1) q1)
    (hb2 : Nat.Coprime (b q2) q2) (u w : ℤ) (huw : u * v + w * p = 1) (xi yi : ℕ → ℤ)
    (hxi : ∀ x, Nat.Coprime x q1 → (x : ℤ) * xi x ≡ 1 [ZMOD q1])
    (hyi : ∀ y, Nat.Coprime y q2 → (y : ℤ) * yi y ≡ 1 [ZMOD q2]) :
    ∃ c' d' : ℕ → ℂ, (∀ x, ‖c' x‖ ≤ ‖c x‖) ∧ (∀ y, ‖d' y‖ ≤ ‖c y‖) ∧
      (∀ x, ¬ Nat.Coprime x q1 → c' x = 0) ∧ (∀ y, ¬ Nat.Coprime y q2 → d' y = 0) ∧
      ‖cauchyG X Y' (fun n => V0 (n / B)) α c b q1 q2‖
        ≤ ‖bilinD X c' d' (fun x y => kerK V0 (g * p * v : ℕ) B α x y
              (repX u (b q1) q1 (xi x) + repX w (b q2) q2 (yi y)))‖ := by
  set K : ℕ → ℕ → ℂ := fun x y => kerK V0 (g * p * v : ℕ) B α x y
    (repX u (b q1) q1 (xi x) + repX w (b q2) q2 (yi y)) with hK
  set D : ℕ → ℂ := fun h => bilinD X (rowW c q1 g (b q1) xi h) (colW c q2 g (b q2) yi h) K with hD
  obtain ⟨h0, hh0, hmax⟩ := Finset.exists_max_image (Finset.range g) (fun h => ‖D h‖)
    ⟨0, Finset.mem_range.2 hg⟩
  refine ⟨rowW c q1 g (b q1) xi h0, colW c q2 g (b q2) yi h0, norm_rowW_le c q1 g (b q1) xi h0,
    norm_colW_le c q2 g (b q2) yi h0, fun x hx => by simp [rowW, hx],
    fun y hy => by simp [colW, hy], ?_⟩
  rw [cauchyG_char_expand X Y' V0 B α hB hV0 hY' c b g p v q1 q2 hg hp hv hq1 hq2 hb1 hb2 u w huw
    xi yi hxi hyi]
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  rw [norm_mul]
  have h1 : ‖(1 / (g : ℂ))‖ = 1 / (g : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h1]
  calc 1 / (g : ℝ) * ‖∑ h ∈ Finset.range g, D h‖
      ≤ 1 / (g : ℝ) * ∑ h ∈ Finset.range g, ‖D h‖ := by gcongr; exact norm_sum_le _ _
    _ ≤ 1 / (g : ℝ) * ∑ _h ∈ Finset.range g, ‖D h0‖ := by gcongr with h hh; exact hmax h hh
    _ = ‖D h0‖ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp


/-- `K` depends on the representative `t` only modulo `1`, so `X_x`, `Y_y` may be taken modulo `1`
and any inverses `x̄`, `ȳ` may be used. -/
theorem kerK_add_int (V0 : ℝ → ℝ) (l B α : ℝ) (x y : ℕ) (t : ℝ) (m : ℤ) :
    kerK V0 l B α x y (t + m) = kerK V0 l B α x y t := by
  unfold kerK
  conv_rhs => rw [← (Equiv.addRight m).tsum_eq]
  refine tsum_congr fun k => ?_
  simp only [Equiv.coe_addRight]
  push_cast
  ring_nf

/-- The canonical inverse `((x : ZMod q)⁻¹).val` satisfies the inverse hypothesis of `b7_cauchyG_le_D`. -/
theorem inv_val_spec (x q : ℕ) (hq : 0 < q) (hx : Nat.Coprime x q) :
    (x : ℤ) * (((x : ZMod q)⁻¹).val : ℤ) ≡ 1 [ZMOD q] := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_val, ZMod.cast_id', id, ZMod.coe_mul_inv_eq_one x hx]

end DigitSums.H1.RedM

#print axioms DigitSums.H1.RedM.b7_cauchyG_le_D
#print axioms DigitSums.H1.RedM.cauchyG_char_expand
#print axioms DigitSums.H1.RedM.kerK_add_int
#print axioms DigitSums.H1.RedM.inv_val_spec
