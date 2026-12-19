import Mathlib
import DigitSums.H1.StructDecompTerminal
import DigitSums.H1.FullLevelParams
import DigitSums.H1.B1B5.B1B5_Algebra

/-!
# Paper 1 v4.3, `prop:struct-decomp` (top-shell cyclic-box structural decomposition)

Paper text (v4.3 ll. 1475-1482):

> Fix integers `b,r ≥ 2` and `d ≥ 1`, put `N = b^n` and `W = rad(br)`, and let
> `F(m) = 1_S(m) e(Q(ε(m))/r)` be a degree-`d` polynomial digit cell on `[0,N)`. For any
> parameters `k,k' ≥ 1` and comparison collar `a < min(10^{-7}, κ_*(b))`, running the descent of
> Theorem `cor:base` with thresholds `k log n` and `K_0 = k' log n` produces an exact identity on
> the top shell `[N/b,N)` decomposing `F` into:
> (i) high parts and heavy-defect parts, supported on exterior-collar cells, with per-step
> coefficient mass `≪ n^{m_i k}`, cyclic `U^{s_*}` norm `≤ n^{-cK_i k/2}` or `O(e^{-cK_0})`, and
> bad-specialization probability `O(n^{-cK_i k/2})`; and
> (ii) a terminal (light) part `T` which, on each fine cell fixing both
> width-`⌈κ_*(b)n⌉` end collars, decomposes without mass loss into a linear combination of
> base-`b` twisted end-block cylinders `f` of width `κ_*(b)`, denominator `r_0` with
> `rad(br_0) ∣ W`, at most `n^{0.4}` interior prescribed digits, at most `n^{0.4}` runs, and total
> weighted mass `∑|coeff| M_f ≤ n^{O(k)} M_z`.

## What is proved here

* `terminal_partition` — the step of the proof that turns the light part into cylinders
  ("Factoring `r' = r'_b r_0` ... partitions the fine cell without mass loss into base-`b`
  twisted end-block cylinders"), for an ARBITRARY end-collar width `c` whose collars contain
  the positions `Zd` fixed by the descent's top cells (e.g. `Zd = collar n ⌊an⌋`, `⌊an⌋ ≤ c`), from the shape of the light part on the descent's top
  cells (`DescentLightShape`).
* `struct_decomp_ii_allWidths` — the repaired (ii): every width `κ'` with `a ≤ κ'`
  (`⌈κ'n⌉ ≤ n`), in particular every `κ' ∈ [a, κ_*(b)]`.
* `struct_decomp_ii_frozen` — the frozen (ii), width exactly `κ_*(b)`, DERIVED from
  `struct_decomp_ii_allWidths` at `κ' = κ_*(b)` (`a < κ_*(b)`), with the paper's counts
  `≤ h(g+2)(K_0+1)` interior prescribed digits and `≤ K_0+1` runs, and `≤ n^{0.4}` for both
  under the paper's standing choice `h(g+2)(K_0+1) ≤ n^{0.4}`.

## What is NOT proved (open node)

`DescentLightShape` is the output of the descent of Theorem `cor:base` (Section 3, ll. 453-1140)
on the light branch: on every top cell of the descent (both comparison collars of width `l`
fixed) the light part is a finite sum of `LightTerm`s (exceptional one-letter phases times run
phases with a fixed denominator `r' = r'_b r_0`) of total coefficient mass `≤ Mass`
(`= n^{O(k)}` in the paper).  It is taken as a hypothesis; the descent itself (and all of
part (i)) is not formalized.  `thm:main-unified`(a) is PARTIAL in LEAN-SPEC.tsv.
`StructDecompOneLetter.lean` pushes the node one step back: `DescentLightShape` follows from
`DescentOneLetterShape` (one-letter phases `e(∑_s f_s(ε_s)/r')` with at most `K_0` middle
defects, the paper's light branch), via the paper's "on each defect-free run the exponent is
constant plus `u_i(⌊m/B^i⌋ - B^{j-i}⌊m/B^j⌋)`" (`OneLetterTerm.eval_eq_toLight`).
-/

namespace DigitSums.H1.StructDecomp

open scoped BigOperators
open Finset DigitSums.H1.EndBlock

/-- **Open node: shape of the light part produced by the descent** (proof of `cor:base`,
"Physical one-letter phases" and "The last word"; used in the proof of `prop:struct-decomp`:
"On each fine cell, the light part has mass `n^{O(k)}` in exceptional one-letter phases times
run phases `e(u(⌊m/B^i⌋ - B^{j-i}⌊m/B^j⌋)/r')`").  For every top cell of the descent (collar
values `w` on `[0,l) ∪ [n-l,n)`), `T` agrees on that cell with a finite sum of valid light terms
in radix `B = b^h`, denominator `rb * r0`, with at most `Emax` exceptional letters and `Tmax`
runs each, and total coefficient mass `≤ Mass`.  `Zd` is the set of base-`b` positions fixed by
a descent top cell (both comparison collars; e.g. `collar n ⌊an⌋`). -/
def DescentLightShape (b h n rb r0 Emax Tmax : ℕ) (Zd : Finset ℕ) (Mass : ℝ)
    (Tfun : ℕ → ℂ) : Prop :=
  ∀ w : ℕ → ℕ, ∃ (K : ℕ) (Lt : Fin K → LightTerm),
    (∀ β, (Lt β).Valid ∧ (Lt β).E.card ≤ Emax ∧ (Lt β).T ≤ Tmax) ∧
    (∑ β, ‖(Lt β).c‖) ≤ Mass ∧
    ∀ m < b ^ n, inZ b Zd w m → Tfun m = ∑ β, (Lt β).eval b h (rb * r0) m

lemma collar_mono {n l c : ℕ} (hlc : l ≤ c) : collar n l ⊆ collar n c := by
  intro s hs
  simp only [collar, mem_union, mem_range, mem_Ico] at hs ⊢; omega

lemma inZ_mono {b : ℕ} {Z Z' : Finset ℕ} {w : ℕ → ℕ} {m : ℕ} (hZ : Z' ⊆ Z)
    (h : inZ b Z w m) : inZ b Z' w m := fun s hs => h s (hZ hs)

/-- **Terminal partition (every collar width `c` with `Zd ⊆ [0,c) ∪ [n-c,n)`).**  On a fine cell fixing the
width-`c` end collars (values `w`), `T` is an exact linear combination of base-`b` twisted
end-block cylinders whose prescribed set contains both width-`c` collars, with
`≤ h·Emax + h·g·Tmax` interior prescribed digits, `≤ Tmax` runs inside `[c, n-c)`, denominator
`r_0` (`(r_0,b)=1`, `r_0 ∣ r'`), units digit that of the cell, and weighted mass
`∑|coeff| M_f ≤ Mass · M_z`. -/
theorem terminal_partition {b h g n c rb r0 Emax Tmax : ℕ} (hb : 1 ≤ b) (hc : c ≤ n)
    {Zd : Finset ℕ} (hZd : Zd ⊆ collar n c) (hrb : rb ∣ b ^ (h * g)) (hrb0 : 0 < rb)
    (hcop : Nat.Coprime r0 b) (hr0 : 0 < r0) {Mass : ℝ} {Tfun : ℕ → ℂ}
    (hD : DescentLightShape b h n rb r0 Emax Tmax Zd Mass Tfun) (w : ℕ → ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (coeff : ι → ℂ) (C : ι → TwCyl),
      (∀ m < b ^ n, (if inZ b (collar n c) w m then Tfun m else 0) =
        ∑ α, coeff α * (C α).g b m) ∧
      (∀ α, IsEndBlockCyl b n c (h * Emax + h * g * Tmax) Tmax (rb * r0) (C α)) ∧
      (0 < c → ∀ α, (C α).dv 0 = w 0) ∧
      (∑ α, ‖coeff α‖ * (cardZ b n (C α).Z (C α).dv : ℝ)) ≤
        Mass * (cardZ b n (collar n c) w : ℝ) := by
  obtain ⟨K, Lt, hval, hmass, hT⟩ := hD w
  let ι := Σ β : Fin K, {v // v ∈ (Lt β).good b h g n c w}
  let coeff : ι → ℂ := fun α => (Lt α.1).coef b h g n c (rb * r0) α.2.1
  let C : ι → TwCyl := fun α => (Lt α.1).cyl b h g n c rb r0 α.2.1
  have hsum : ∀ (F : ∀ β : Fin K, ((Lt β).Zset h g n c → Fin b) → ℝ),
      ∑ α : ι, F α.1 α.2.1 = ∑ β, ∑ v ∈ (Lt β).good b h g n c w, F β v := by
    intro F
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun β _ => ?_
    exact Finset.sum_coe_sort ((Lt β).good b h g n c w) (F β)
  have hsumC : ∀ (F : ∀ β : Fin K, ((Lt β).Zset h g n c → Fin b) → ℂ),
      ∑ α : ι, F α.1 α.2.1 = ∑ β, ∑ v ∈ (Lt β).good b h g n c w, F β v := by
    intro F
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun β _ => ?_
    exact Finset.sum_coe_sort ((Lt β).good b h g n c w) (F β)
  refine ⟨ι, inferInstance, coeff, C, ?_, ?_, ?_, ?_⟩
  · intro m hm
    rw [hsumC (fun β v => (Lt β).coef b h g n c (rb * r0) v * ((Lt β).cyl b h g n c rb r0 v).g b m)]
    have : (if inZ b (collar n c) w m then Tfun m else 0) =
        ∑ β, (if inZ b (collar n c) w m then (Lt β).eval b h (rb * r0) m else 0) := by
      by_cases hin : inZ b (collar n c) w m
      · simp only [if_pos hin]
        exact hT m hm (inZ_mono hZd hin)
      · simp only [if_neg hin, sum_const_zero]
    rw [this]
    refine sum_congr rfl fun β _ => ?_
    exact (Lt β).term_decomp (hval β).1 hb hc hrb hrb0 hr0 w hm
  · intro α
    refine (Lt α.1).cyl_isEndBlock (hval α.1).1 hc ?_ (hval α.1).2.2 hcop hr0 α.2.1
    have h1 := (hval α.1).2.1
    have h2 := (hval α.1).2.2
    gcongr
  · intro hc0 α
    exact (Lt α.1).cyl_units_digit hc0 w α.2.2
  · rw [hsum (fun β v => ‖(Lt β).coef b h g n c (rb * r0) v‖ *
      (cardZ b n ((Lt β).cyl b h g n c rb r0 v).Z ((Lt β).cyl b h g n c rb r0 v).dv : ℝ))]
    calc _ ≤ ∑ β, ‖(Lt β).c‖ * (cardZ b n (collar n c) w : ℝ) :=
          sum_le_sum fun β _ => (Lt β).term_mass (hval β).1 hb (rb * r0) w
      _ = (∑ β, ‖(Lt β).c‖) * (cardZ b n (collar n c) w : ℝ) := by rw [sum_mul]
      _ ≤ Mass * (cardZ b n (collar n c) w : ℝ) :=
          mul_le_mul_of_nonneg_right hmass (Nat.cast_nonneg _)

/-- **`prop:struct-decomp` (ii), repaired: every width `κ'` with `a ≤ κ'`.**  If the descent
with comparison collar `⌊an⌋` produces a light part of the stated shape, then on each fine cell
fixing both width-`⌈κ'n⌉` end collars, `T` decomposes without mass loss into base-`b` twisted
end-block cylinders of width `κ'` (prescribing `[0,⌈κ'n⌉) ∪ [n-⌈κ'n⌉,n)`, free runs inside
`[⌈κ'n⌉, n-⌈κ'n⌉)`), denominator `r_0` prime to `b` dividing `r'`. -/
theorem struct_decomp_ii_allWidths {b h g n rb r0 Emax Tmax : ℕ} (hb : 1 ≤ b)
    (hrb : rb ∣ b ^ (h * g)) (hrb0 : 0 < rb) (hcop : Nat.Coprime r0 b) (hr0 : 0 < r0)
    {a κ' : ℝ} (haκ : a ≤ κ') (hκn : ⌈κ' * n⌉₊ ≤ n) {Mass : ℝ} {Tfun : ℕ → ℂ}
    (hD : DescentLightShape b h n rb r0 Emax Tmax (collar n ⌊a * n⌋₊) Mass Tfun) (w : ℕ → ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (coeff : ι → ℂ) (C : ι → TwCyl),
      (∀ m < b ^ n, (if inZ b (collar n ⌈κ' * n⌉₊) w m then Tfun m else 0) =
        ∑ α, coeff α * (C α).g b m) ∧
      (∀ α, IsEndBlockCyl b n ⌈κ' * n⌉₊ (h * Emax + h * g * Tmax) Tmax (rb * r0) (C α)) ∧
      (0 < ⌈κ' * n⌉₊ → ∀ α, (C α).dv 0 = w 0) ∧
      (∑ α, ‖coeff α‖ * (cardZ b n (C α).Z (C α).dv : ℝ)) ≤
        Mass * (cardZ b n (collar n ⌈κ' * n⌉₊) w : ℝ) := by
  have hlc : ⌊a * n⌋₊ ≤ ⌈κ' * n⌉₊ :=
    le_trans (Nat.floor_le_floor (mul_le_mul_of_nonneg_right haκ (Nat.cast_nonneg n)))
      (Nat.floor_le_ceil _)
  exact terminal_partition hb hκn (collar_mono hlc) hrb hrb0 hcop hr0 hD w

lemma kappaStar_le_one (b : ℕ) : DigitSums.H1.FullLevel.kappaStar b ≤ 1 := by
  unfold DigitSums.H1.FullLevel.kappaStar
  exact le_trans (min_le_left _ _) (by norm_num)

/-- **`prop:struct-decomp` (ii), frozen statement (width `κ_*(b)`).**  Obtained from
`struct_decomp_ii_allWidths` at `κ' = κ_*(b)` (allowed since `a < κ_*(b)`).  With the paper's
counts: interior prescribed digits `≤ h(g+2)(K_0+1)` and runs `≤ K_0+1` (when every light term
has `≤ 2(K_0+1)` exceptional letters and `≤ K_0+1` runs), both `≤ n^{0.4}` whenever
`h(g+2)(K_0+1) ≤ n^{0.4}`. -/
theorem struct_decomp_ii_frozen {b h g n rb r0 K0 : ℕ} (hb : 1 ≤ b) (hh : 1 ≤ h)
    (hrb : rb ∣ b ^ (h * g)) (hrb0 : 0 < rb) (hcop : Nat.Coprime r0 b) (hr0 : 0 < r0)
    {a : ℝ} (ha : a < DigitSums.H1.FullLevel.kappaStar b) {Mass : ℝ} {Tfun : ℕ → ℂ}
    (hD : DescentLightShape b h n rb r0 (2 * (K0 + 1)) (K0 + 1) (collar n ⌊a * n⌋₊) Mass Tfun)
    (w : ℕ → ℕ) :
    let c := ⌈DigitSums.H1.FullLevel.kappaStar b * n⌉₊
    ∃ (ι : Type) (_ : Fintype ι) (coeff : ι → ℂ) (C : ι → TwCyl),
      (∀ m < b ^ n, (if inZ b (collar n c) w m then Tfun m else 0) =
        ∑ α, coeff α * (C α).g b m) ∧
      (∀ α, IsEndBlockCyl b n c (h * (g + 2) * (K0 + 1)) (K0 + 1) (rb * r0) (C α)) ∧
      (0 < c → ∀ α, (C α).dv 0 = w 0) ∧
      (∑ α, ‖coeff α‖ * (cardZ b n (C α).Z (C α).dv : ℝ)) ≤
        Mass * (cardZ b n (collar n c) w : ℝ) ∧
      (((h * (g + 2) * (K0 + 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ (0.4 : ℝ) →
        (((K0 + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (0.4 : ℝ))) := by
  intro c
  have hκn : c ≤ n := by
    apply Nat.ceil_le.2
    calc DigitSums.H1.FullLevel.kappaStar b * n ≤ 1 * n :=
          mul_le_mul_of_nonneg_right (kappaStar_le_one b) (Nat.cast_nonneg n)
      _ = n := one_mul _
  obtain ⟨ι, hι, coeff, C, h1, h2, h3, h4⟩ :=
    struct_decomp_ii_allWidths hb hrb hrb0 hcop hr0 ha.le hκn hD w
  refine ⟨ι, hι, coeff, C, h1, fun α => ?_, h3, h4, ?_⟩
  · have hc := h2 α
    refine ⟨hc.Zsub, hc.collar_sub, le_trans hc.interior ?_, hc.runs, hc.disj, hc.free,
      hc.inside, hc.cop, hc.dvd, hc.pos⟩
    have : h * (2 * (K0 + 1)) + h * g * (K0 + 1) = h * (g + 2) * (K0 + 1) := by ring
    omega
  · intro hn
    refine le_trans ?_ hn
    have : K0 + 1 ≤ h * (g + 2) * (K0 + 1) := by
      have : 1 ≤ h * (g + 2) := Nat.one_le_iff_ne_zero.2 (by positivity)
      nlinarith
    exact_mod_cast this

/-- Non-vacuity of the open node: any single valid light term satisfies `DescentLightShape`
(for any fixed-position set `Zd`). -/
theorem descentLightShape_single (b h n rb r0 : ℕ) (Zd : Finset ℕ) (L : LightTerm)
    (hL : L.Valid) :
    DescentLightShape b h n rb r0 L.E.card L.T Zd ‖L.c‖ (fun m => L.eval b h (rb * r0) m) :=
  fun _ => ⟨1, fun _ => L, fun _ => ⟨hL, le_rfl, le_rfl⟩, by simp, fun m _ _ => by simp⟩

/-- First sentence of the proof: "Expanding the congruences `Q_j(ε(m)) ≡ v_j mod r` by additive
characters modulo `r` reduces to `t = 0`."  For each `m` (with `qVal = Q(ε(m))`,
`vals j = Q_j(ε(m))`): `1_S(m) e(Q/r)` is a combination of `r^t` phases
`e((Q + ∑_j c_j Q_j)/r)` (each of degree `≤ d` when `Q, Q_j` are) whose coefficients do not depend
on `m` and have total mass exactly `1`.  (Re-export of `B1B5Algebra.cell_char_expansion` and
`B1B5Algebra.cell_char_l1_mass`; note `B1B5Algebra.ePhase = ee`.) -/
theorem struct_decomp_reduce_t0 (r t : ℕ) (hr : 1 ≤ r) (qVal : ℤ) (vals vs : Fin t → ℤ) :
    ((if (∀ j : Fin t, vals j ≡ vs j [ZMOD (r : ℤ)]) then
        B1B5Algebra.ePhase ((qVal : ℝ) / (r : ℝ)) else 0) =
      ∑ c : Fin t → Fin r,
        (((r : ℂ) ^ t)⁻¹ *
            B1B5Algebra.ePhase (-(∑ j : Fin t, ((c j).val : ℝ) * (vs j : ℝ)) / (r : ℝ))) *
          B1B5Algebra.ePhase (((qVal : ℝ) + ∑ j : Fin t, ((c j).val : ℝ) * (vals j : ℝ)) /
            (r : ℝ))) ∧
    (∑ c : Fin t → Fin r,
      ‖((r : ℂ) ^ t)⁻¹ *
        B1B5Algebra.ePhase (-(∑ j : Fin t, ((c j).val : ℝ) * (vs j : ℝ)) / (r : ℝ))‖) = 1 :=
  ⟨B1B5Algebra.cell_char_expansion r t hr qVal vals vs, B1B5Algebra.cell_char_l1_mass r t hr vs⟩

lemma ePhase_eq_ee (x : ℝ) : B1B5Algebra.ePhase x = ee x := by
  unfold B1B5Algebra.ePhase ee; congr 1; push_cast; ring

end DigitSums.H1.StructDecomp
