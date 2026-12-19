import Mathlib
import DigitSums.H1.Spec
import DigitSums.H1.ShellClean
import DigitSums.H1.V36aItem5_TwoSidedUncond

/-!
# `thm:uncond-twosided` (Paper 1 v4.3, statement l. 192, proof Appendix B): encoding and reduction

* `UncondTwoSidedStatement`: faithful `Prop` encoding of the theorem (no earlier encoding exists in
  the tree: `V36aItem5_TwoSidedUncond.lean` defines a non-shell-relative `twoSidedDigitSum` and no
  statement). Side claims of the statement: `prime_mem_roughModuli`, `window_on_third_half`.
* `gTop`, `eTop_eq_gTop`, `gTop_pwConst`, `card_jumpsTop`: the top-digit factor is
  `g_top({log_b n})` with `g_top` piecewise constant with `≤ J = (b-1) b^{k_top-1}` jumps, i.e. it
  satisfies the hypotheses of `lem:shell-clean` (`DigitSums.H1.ShellClean.shell_clean`).
* `step0_smoothing`: Step 0's replacement of `g_top` by `g_Δ` costs
  `≪_{b,φ} M |𝒬| J log N`, proved from `shell_clean` (1).
* `exponents`: the exponent bookkeeping of Steps 0–3 (all exponents `< 1` for small `η`).
* `uncondTwoSided_of_smoothed`: `SmoothedStatement φ → UncondTwoSidedStatement`, i.e. the theorem
  reduced (formally) to its mollified form.

## Not proved here (OPEN)
`SmoothedStatement φ`, i.e. Steps 0 (characters) – 3 of the paper's proof: Fourier expansion of
`g_Δ({log_b n})` into `n^{it_k}` and of `F_low` into characters mod `s`; reduction to primitive
`χ* mod q*`, `q* > Q₀`; Vaughan's identity; Type II via `lem:fixed-twist-ls` (in the tree,
`DigitSums.H1.SH.fixed_twist_ls`, from (C1), (C2)) and Perron separation; Type I via Perron, the
contour shift to `Re z = 1/2` for `L(z, χ*ψ)` and the approximate functional equation (needs
convexity bounds and the AFE for Dirichlet `L`-functions, not in Mathlib), Cases 1–2 (Hölder
`(2,4,4)` with `lem:shell-clean` (2)), and the assembly.
-/

open MeasureTheory Complex Finset

noncomputable section
namespace DigitSums.H1.UncondTwoSided

open DigitSums.H1.Spec
open DigitSums.H1.ShellClean (PwConst smoothG exSet)
open DigitSums.H1.V36a.Item5 (digitSum)

/-! ## Definitions -/

/-- Number of base-`b` digits of `n` (`r` with `n ∈ [b^{r-1}, b^r)` for `n ≥ 1`). -/
def numDigits (b n : ℕ) : ℕ := (Nat.digits b n).length

/-- `s_{b,low}(n)`: sum of the `k` least-significant base-`b` digits of `n`. -/
def sLow (b k n : ℕ) : ℕ := digitSum b (n % b ^ k)

/-- `s_{b,top}(n)`: sum of the `k` most-significant base-`b` digits of `n`, relative to the shell
`[b^{r-1}, b^r)` containing `n` (all digits when `n` has fewer than `k` digits). -/
def sTop (b k n : ℕ) : ℕ := digitSum b (n / b ^ (numDigits b n - k))

/-- `k = ⌊κ log_b N⌋`. -/
def kOf (b : ℕ) (κ : ℝ) (N : ℕ) : ℕ := ⌊κ * Real.logb b N⌋₊

/-- `F_{two-sided}(n) = e(α (s_{b,top}(n) + s_{b,low}(n)))` with `k_top = kt`, `k_low = kl`. -/
def Ftwo (b : ℕ) (α : ℝ) (kt kl n : ℕ) : ℂ := e (α * ((sTop b kt n + sLow b kl n : ℕ) : ℝ))

open Classical in
/-- `𝒬 = {q ∼ Q = N^θ : (q,b) = 1, P^-(q) > N^ρ}` (`ρ = κ/2 + η` in the theorem). -/
def roughModuli (b N : ℕ) (θ ρ : ℝ) : Finset ℕ :=
  (dyadic ((N : ℝ) ^ θ)).filter
    (fun q => Nat.Coprime q b ∧ ∀ p : ℕ, p.Prime → p ∣ q → (N : ℝ) ^ ρ < p)

/-! ## The frozen-form statement -/

/-- **Paper 1 v4.3, `thm:uncond-twosided`** (statement l. 192; proof Appendix B).

Paper: *Let `b ≥ 2`, `α ∈ ℝ` with `(b-1)α ∉ ℤ`, `θ ∈ (0,1/2)`, and `κ_top, κ_low ≥ 0` satisfy
`κ := κ_top + κ_low < min(1-2θ, 1/3)`. Let `f ∈ {Λ, μ, 1_ℙ}`, fix `η > 0` small, and let
`𝒬 = {q ∼ Q = N^θ : (q,b) = 1, P^-(q) > Q_0 := N^{κ/2+η}}` (which contains all prime moduli
`p ∼ N^θ`, `p ∤ b`, whenever `κ < 2θ`, in particular on all of `θ ∈ [1/3,1/2)`). Then there
exists `c = c(θ, κ_top, κ_low, η) > 0` such that, GRH-free,
`∑_{q∈𝒬} max_{(a,q)=1} max_{y≤N} |Δ_{f,F_two-sided}([1,y];q,a)| ≪_{b,η} N^{1-c}.
On all of `θ ∈ [1/3,1/2)`, the window reduces to `κ_top + κ_low < 1 - 2θ`, matching the
Dirichlet-GRH barrier unconditionally.*

Here `k_top = ⌊κ_top log_b N⌋`, `k_low = ⌊κ_low log_b N⌋`, `F_two-sided = Ftwo`,
`Δ_{f,F}([1,y];q,a) = Spec.Delta (f·F) 1 y q a`. Readings: `N ≥ 2` is an integer; "fix `η > 0`
small" = for all `η ∈ (0, η₀)`; `max_{(a,q)=1} max_{y ≤ N}` by choice functions `a, y`;
the implied constant `K` and `c` are chosen after all fixed parameters (`b, α, θ, κ's, f, η`). -/
def UncondTwoSidedStatement : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (α : ℝ), (∀ z : ℤ, ((b : ℝ) - 1) * α ≠ z) →
  ∀ (θ κt κl : ℝ), 0 < θ → θ < 1 / 2 → 0 ≤ κt → 0 ≤ κl → κt + κl < min (1 - 2 * θ) (1 / 3) →
  ∀ f ∈ ({vonMangoldtC, moebiusC, primeInd} : Set (ℕ → ℂ)),
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ N : ℕ, 2 ≤ N →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
    ∀ (y : ℕ → ℕ), (∀ q, y q ≤ N) →
      ∑ q ∈ roughModuli b N θ ((κt + κl) / 2 + η),
          ‖Delta (fun n => f n * Ftwo b α (kOf b κt N) (kOf b κl N) n) 1 (y q) q (a q)‖
        ≤ K * (N : ℝ) ^ (1 - c)

/-! ## The parenthetical claims of the statement -/

/-- `𝒬` contains every prime `p ∼ N^θ`, `p ∤ b`, when `κ/2 + η < θ`. -/
theorem prime_mem_roughModuli {b N p : ℕ} {θ ρ : ℝ} (hN : 1 ≤ N) (hρ : ρ < θ) (hp : p.Prime)
    (hpb : ¬ p ∣ b) (hpQ : p ∈ dyadic ((N : ℝ) ^ θ)) : p ∈ roughModuli b N θ ρ := by
  classical
  unfold roughModuli
  refine Finset.mem_filter.mpr ⟨hpQ, (Nat.Prime.coprime_iff_not_dvd hp).mpr hpb, ?_⟩
  intro p' hp' hdvd
  have : p' = p := (Nat.prime_dvd_prime_iff_eq hp' hp).mp hdvd
  subst this
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (N : ℝ) ^ ρ ≤ (N : ℝ) ^ θ := Real.rpow_le_rpow_of_exponent_le hN1 hρ.le
  have h2 : (N : ℝ) ^ θ < p' := by
    have := (Finset.mem_Ioc.mp hpQ).1
    have h0 : 0 ≤ (N : ℝ) ^ θ := by positivity
    exact (Nat.floor_lt h0).mp this
  linarith

/-- On `θ ∈ [1/3, 1/2)`: `κ < 2θ` holds automatically, so for `η < θ - κ/2` every prime
`p ∼ N^θ`, `p ∤ b`, lies in `𝒬`; and the window `min(1-2θ, 1/3)` equals `1 - 2θ`. -/
theorem window_on_third_half {θ κ : ℝ} (hθ : 1 / 3 ≤ θ) (hκ : κ < min (1 - 2 * θ) (1 / 3)) :
    κ < 2 * θ ∧ min (1 - 2 * θ) (1 / 3) = 1 - 2 * θ := by
  have : min (1 - 2 * θ) (1 / 3) = 1 - 2 * θ := min_eq_left (by linarith)
  refine ⟨?_, this⟩
  rw [this] at hκ; linarith

/-! ## Exponent bookkeeping (Steps 0–3 of the proof) -/

/-- All the exponents in the proof are `< 1` for `η` small: Step 0 (`θ + κ_top`, `κ`),
Step 1 (`θ + κ/2 - 1/2 < 0`; `Q₀^{-1}(Js)^{1/2} = U^{-1/2}(Js)^{1/2} = N^{-η}`), Perron errors
(`θ + κ/2`), Step 3 (`1/2 + θ + κ/2`, `1/2 + 3κ/2 + 2η`). (`V36a.Item5.q11135_hybrid_exponents_close`
assumes the extra `κ < 2θ`, which the theorem does not, so it is not used here.) -/
theorem exponents {θ κt κl : ℝ} (_hθ : 0 < θ) (hκt : 0 ≤ κt) (hκl : 0 ≤ κl)
    (hκ : κt + κl < min (1 - 2 * θ) (1 / 3)) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ → ∃ c : ℝ, 0 < c ∧
      θ + κt ≤ 1 - c ∧ κt + κl ≤ 1 - c ∧ θ + (κt + κl) / 2 ≤ 1 / 2 - c ∧
      1 / 2 + θ + (κt + κl) / 2 ≤ 1 - c ∧ 1 / 2 + 3 * (κt + κl) / 2 + 2 * η ≤ 1 - c := by
  have h1 : κt + κl < 1 - 2 * θ := lt_of_lt_of_le hκ (min_le_left _ _)
  have h2 : κt + κl < 1 / 3 := lt_of_lt_of_le hκ (min_le_right _ _)
  set m := min (1 - 2 * θ - (κt + κl)) (1 / 3 - (κt + κl)) with hm
  have hm0 : 0 < m := lt_min (by linarith) (by linarith)
  refine ⟨m / 4, by positivity, fun η hη hη0 => ⟨m / 4, by positivity, ?_⟩⟩
  have hm1 : m ≤ 1 - 2 * θ - (κt + κl) := min_le_left _ _
  have hm2 : m ≤ 1 / 3 - (κt + κl) := min_le_right _ _
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ## The top-digit function on `ℝ/ℤ` -/

/-- `g_top(u) = e(α · s(⌊b^{k-1+{u}}⌋))`: the top `k` digits of `n` are `⌊b^{k-1+{log_b n}}⌋`. -/
def gTop (b k : ℕ) (α : ℝ) (u : ℝ) : ℂ :=
  e (α * (digitSum b ⌊(b : ℝ) ^ ((k : ℝ) - 1 + Int.fract u)⌋₊ : ℝ))

/-- Jump set of `g_top`: `0` and `log_b m - (k-1)` for `b^{k-1} < m < b^k`. -/
def jumpsTop (b k : ℕ) : Finset ℝ :=
  insert 0 ((Finset.Ioo (b ^ (k - 1)) (b ^ k)).image (fun m : ℕ => Real.logb b m - ((k : ℝ) - 1)))

lemma card_jumpsTop {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) :
    (jumpsTop b k).card ≤ (b - 1) * b ^ (k - 1) := by
  refine (Finset.card_insert_le _ _).trans ?_
  have := Finset.card_image_le (s := Finset.Ioo (b ^ (k - 1)) (b ^ k))
    (f := fun m : ℕ => Real.logb b m - ((k : ℝ) - 1))
  rw [Nat.card_Ioo] at this
  have hpow : b ^ k = b * b ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : 1 ≤ b ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
  have : b ^ k - b ^ (k - 1) - 1 + 1 = (b - 1) * b ^ (k - 1) := by
    rw [hpow, Nat.sub_mul, one_mul]
    have : b ^ (k - 1) < b * b ^ (k - 1) := by nlinarith
    omega
  omega

lemma numDigits_eq {b n : ℕ} (hb : 2 ≤ b) (hn : n ≠ 0) : numDigits b n = Nat.log b n + 1 :=
  Nat.length_digits b n (by omega) hn

lemma mem_shell {b n : ℕ} (hb : 2 ≤ b) (hn : n ≠ 0) :
    n ∈ Finset.Ico (b ^ (numDigits b n - 1)) (b ^ numDigits b n) := by
  rw [numDigits_eq hb hn, Finset.mem_Ico, Nat.add_sub_cancel]
  exact ⟨Nat.pow_log_le_self b hn, Nat.lt_pow_succ_log_self (by omega) n⟩

/-- `e(α s_top(n)) = g_top({log_b n})` for every `n ≥ b^{k-1}` (`k ≥ 1`). -/
theorem eTop_eq_gTop {b k n : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) (hn : b ^ (k - 1) ≤ n) (α : ℝ) :
    e (α * (sTop b k n : ℝ)) = gTop b k α (Real.logb b n) := by
  have hn0 : n ≠ 0 := by have := Nat.one_le_pow (k - 1) b (by omega); omega
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  set r := numDigits b n with hr
  have hshell := mem_shell hb hn0
  rw [← hr] at hshell
  have hr1 : 1 ≤ r := by rw [hr, numDigits_eq hb hn0]; omega
  have hkr : k ≤ r := by
    rw [hr, numDigits_eq hb hn0]
    have := Nat.le_log_of_pow_le (by omega : 1 < b) hn
    omega
  have hfr := DigitSums.H1.ShellClean.fract_logb hb hr1 hshell
  simp only [gTop, sTop]
  rw [← hr]
  congr 3
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  congr 1
  rw [hfr]
  have hn0' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have e1 : (k : ℝ) - 1 + (Real.logb b n - ((r - 1 : ℕ) : ℝ)) =
      Real.logb b n + (-(((r - k : ℕ)) : ℝ)) := by
    rw [Nat.cast_sub hkr, Nat.cast_sub hr1]; push_cast; ring
  rw [e1, Real.rpow_add hb0, Real.rpow_logb hb0 hb1.ne' hn0', Real.rpow_neg hb0.le,
    Real.rpow_natCast]
  push_cast
  rw [div_eq_mul_inv]

lemma gTop_periodic (b k : ℕ) (α : ℝ) : Function.Periodic (gTop b k α) 1 := by
  intro u; simp only [gTop, Int.fract_add_one]

lemma gTop_measurable (b k : ℕ) (α : ℝ) : Measurable (gTop b k α) := by
  unfold gTop
  have h1 : Measurable (fun u : ℝ => (b : ℝ) ^ ((k : ℝ) - 1 + Int.fract u)) :=
    Measurable.pow measurable_const
      ((measurable_const (a := (k : ℝ) - 1)).add (measurable_fract (R := ℝ)))
  have h2 : Measurable (fun u : ℝ => ⌊(b : ℝ) ^ ((k : ℝ) - 1 + Int.fract u)⌋₊) :=
    Nat.measurable_floor.comp h1
  have h3 : Measurable (fun u : ℝ => (digitSum b ⌊(b : ℝ) ^ ((k : ℝ) - 1 + Int.fract u)⌋₊ : ℝ)) :=
    (measurable_from_nat (f := fun m : ℕ => (digitSum b m : ℝ))).comp h2
  exact DigitSums.H1.ShellClean.continuous_e'.measurable.comp (measurable_const.mul h3)

/-- `g_top` satisfies the hypotheses of `lem:shell-clean` with jump set `jumpsTop b k`
(`≤ J = (b-1) b^{k-1}` jumps). -/
theorem gTop_pwConst {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) (α : ℝ) :
    PwConst (gTop b k α) (jumpsTop b k) := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  refine ⟨gTop_periodic b k α, fun u => by simp [gTop, DigitSums.H1.ShellClean.norm_e'],
    gTop_measurable b k α, ?_, ?_⟩
  · intro d hd
    simp only [jumpsTop, Finset.mem_insert, Finset.mem_image, Finset.mem_Ioo] at hd
    rcases hd with rfl | ⟨m, ⟨hm1, hm2⟩, rfl⟩
    · exact ⟨le_rfl, one_pos⟩
    · have hm0 : (0 : ℝ) < m := by
        have : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hm1
        exact_mod_cast this
      have hm1' : (b : ℝ) ^ ((k : ℝ) - 1) < m := by
        rw [show (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hk]; simp, Real.rpow_natCast]
        exact_mod_cast hm1
      have hm2' : (m : ℝ) < (b : ℝ) ^ (k : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast hm2
      constructor
      · have := (Real.lt_logb_iff_rpow_lt hb1 hm0).mpr hm1'; linarith
      · have := (Real.logb_lt_iff_lt_rpow hb1 hm0).mpr hm2'; linarith
  · intro u v huv hno
    have h0mem : (0 : ℝ) ∈ jumpsTop b k := Finset.mem_insert_self _ _
    -- same integer part
    have hfl : ⌊u⌋ = ⌊v⌋ := by
      by_contra hne
      have hlt : ⌊u⌋ < ⌊v⌋ := lt_of_le_of_ne (Int.floor_le_floor huv) hne
      have h1 : u < ⌊v⌋ := by
        have := Int.lt_floor_add_one u
        have : (⌊u⌋ : ℝ) + 1 ≤ ⌊v⌋ := by exact_mod_cast hlt
        linarith
      exact hno (⌊v⌋ : ℝ) ⟨h1.le, Int.floor_le v⟩ 0 h0mem ⌊v⌋ (by ring)
    have hfuv : Int.fract u ≤ Int.fract v := by
      rw [Int.fract, Int.fract, hfl]; linarith
    simp only [gTop]
    set A := (b : ℝ) ^ ((k : ℝ) - 1 + Int.fract u) with hA
    set B := (b : ℝ) ^ ((k : ℝ) - 1 + Int.fract v) with hB
    have hAB : A ≤ B := Real.rpow_le_rpow_of_exponent_le hb1.le (by linarith)
    have hA0 : 0 ≤ A := by positivity
    have hfloor : ⌊A⌋₊ = ⌊B⌋₊ := by
      by_contra hne
      have hlt : ⌊A⌋₊ < ⌊B⌋₊ := lt_of_le_of_ne (Nat.floor_le_floor hAB) hne
      set m := ⌊B⌋₊ with hm
      have hAm : A < m := (Nat.floor_lt hA0).mp hlt
      have hmB : (m : ℝ) ≤ B := Nat.floor_le (hA0.trans hAB)
      have hm0 : (0 : ℝ) < m := lt_of_le_of_lt hA0 hAm
      have hlo : (b : ℝ) ^ ((k : ℝ) - 1) ≤ A :=
        Real.rpow_le_rpow_of_exponent_le hb1.le (by linarith [Int.fract_nonneg u])
      have hhi : B < (b : ℝ) ^ (k : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hb1 (by linarith [Int.fract_lt_one v])
      have hmI : m ∈ Finset.Ioo (b ^ (k - 1)) (b ^ k) := by
        rw [Finset.mem_Ioo]
        constructor
        · have : ((b ^ (k - 1) : ℕ) : ℝ) < m := by
            push_cast
            rw [← Real.rpow_natCast, Nat.cast_sub hk]; push_cast; linarith
          exact_mod_cast this
        · have : (m : ℝ) < ((b ^ k : ℕ) : ℝ) := by
            push_cast; rw [← Real.rpow_natCast]; linarith
          exact_mod_cast this
      have hd : Real.logb b m - ((k : ℝ) - 1) ∈ jumpsTop b k :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m, hmI, rfl⟩)
      have hl1 : (k : ℝ) - 1 + Int.fract u < Real.logb b m :=
        (Real.lt_logb_iff_rpow_lt hb1 hm0).mpr hAm
      have hl2 : Real.logb b m ≤ (k : ℝ) - 1 + Int.fract v :=
        (Real.logb_le_iff_le_rpow hb1 hm0).mpr hmB
      apply hno (Real.logb b m - ((k : ℝ) - 1) + ⌊u⌋) _ _ hd ⌊u⌋ rfl
      constructor
      · have := Int.fract_add_floor u; linarith
      · have := Int.fract_add_floor v; rw [hfl]; linarith
    rw [hfloor]

/-! ## Step 0 of the proof: replacing `g_top` by `g_Δ` (via `lem:shell-clean` (1)) -/

/-- `F_Δ(n) = e(α s_low(n)) · g_Δ({log_b n})`, `g_Δ = g_top * K_Δ`, `Δ = N^{-2}`. -/
def Fsm (b : ℕ) (α : ℝ) (kt kl : ℕ) (φ : ℝ → ℝ) (N : ℝ) (n : ℕ) : ℂ :=
  e (α * (sLow b kl n : ℝ)) * smoothG (gTop b kt α) φ (N ^ 2)⁻¹ (Real.logb b n)

lemma norm_smoothG_le {g : ℝ → ℂ} {D : Finset ℝ} (hg : PwConst g D) {φ : ℝ → ℝ} (hφ : ShellClean.AdmPhi φ)
    {Δ : ℝ} (hΔ : 0 < Δ) (u : ℝ) : ‖smoothG g φ Δ u‖ ≤ 1 := by
  unfold smoothG
  calc ‖∫ v, g (u - v) * (ShellClean.kerD φ Δ v : ℂ)‖ ≤ ∫ v, ShellClean.kerD φ Δ v := by
        apply norm_integral_le_of_norm_le (hφ.kerD_integrable hΔ)
        refine Filter.Eventually.of_forall fun v => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ.kerD_nonneg hΔ v)]
        exact mul_le_of_le_one_left (hφ.kerD_nonneg hΔ v) (hg.bound _)
    _ = 1 := hφ.kerD_integral hΔ

lemma norm_Fsm_le {b : ℕ} (hb : 2 ≤ b) {α : ℝ} {kt kl : ℕ} (hkt : 1 ≤ kt) {φ : ℝ → ℝ}
    (hφ : ShellClean.AdmPhi φ) {N : ℝ} (hN : 0 < N) (n : ℕ) : ‖Fsm b α kt kl φ N n‖ ≤ 1 := by
  unfold Fsm
  rw [norm_mul, ShellClean.norm_e', one_mul]
  exact norm_smoothG_le (gTop_pwConst hb hkt α) hφ (by positivity) _

lemma Ftwo_eq_mul (b : ℕ) (α : ℝ) (kt kl n : ℕ) :
    Ftwo b α kt kl n = e (α * (sLow b kl n : ℝ)) * e (α * (sTop b kt n : ℝ)) := by
  unfold Ftwo
  rw [← ShellClean.e_add']
  congr 1; push_cast; ring

lemma Delta_sub (g₁ g₂ : ℕ → ℂ) (L U q a : ℕ) :
    Delta g₁ L U q a - Delta g₂ L U q a = Delta (fun n => g₁ n - g₂ n) L U q a := by
  unfold Delta
  have e1 : ∑ n ∈ Finset.Icc L U, (if n ≡ a [MOD q] then g₁ n - g₂ n else 0) =
      (∑ n ∈ Finset.Icc L U, if n ≡ a [MOD q] then g₁ n else 0) -
        ∑ n ∈ Finset.Icc L U, if n ≡ a [MOD q] then g₂ n else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_; split_ifs <;> ring
  have e2 : ∑ n ∈ Finset.Icc L U, (if Nat.Coprime n q then g₁ n - g₂ n else 0) =
      (∑ n ∈ Finset.Icc L U, if Nat.Coprime n q then g₁ n else 0) -
        ∑ n ∈ Finset.Icc L U, if Nat.Coprime n q then g₂ n else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_; split_ifs <;> ring
  rw [e1, e2]; ring

lemma norm_Delta_le (w : ℕ → ℂ) {N y : ℕ} (hy : y ≤ N) (q a : ℕ) :
    ‖Delta w 1 y q a‖ ≤ 2 * ∑ n ∈ Finset.Icc 1 N, ‖w n‖ := by
  unfold Delta
  have hsub : Finset.Icc 1 y ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc le_rfl hy
  have h1 : ‖∑ n ∈ Finset.Icc 1 y, (if n ≡ a [MOD q] then w n else 0)‖ ≤
      ∑ n ∈ Finset.Icc 1 N, ‖w n‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _))
    split_ifs <;> simp
  have h2 : ‖∑ n ∈ Finset.Icc 1 y, (if Nat.Coprime n q then w n else 0)‖ ≤
      ∑ n ∈ Finset.Icc 1 N, ‖w n‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _))
    split_ifs <;> simp
  have h3 : ‖(1 / (Nat.totient q : ℂ))‖ ≤ 1 := by
    rcases Nat.eq_zero_or_pos (Nat.totient q) with h | h
    · simp [h]
    · rw [norm_div, norm_one, Complex.norm_natCast]
      exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)
  calc _ ≤ ‖∑ n ∈ Finset.Icc 1 y, (if n ≡ a [MOD q] then w n else 0)‖ +
        ‖(1 / (Nat.totient q : ℂ)) * ∑ n ∈ Finset.Icc 1 y, (if Nat.Coprime n q then w n else 0)‖ :=
        norm_sub_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖w n‖ + 1 * ∑ n ∈ Finset.Icc 1 N, ‖w n‖ := by
        rw [norm_mul]
        exact add_le_add h1 (mul_le_mul h3 h2 (norm_nonneg _) zero_le_one)
    _ = 2 * ∑ n ∈ Finset.Icc 1 N, ‖w n‖ := by ring

/-- **Step 0 (smoothing).** Replacing `g_top` by `g_Δ` (`Δ = N^{-2}`) in `F_two-sided` changes
`∑_{q ∈ S} max_a max_{y ≤ N} |Δ_{f,F}([1,y];q,a)|` by at most
`C_{b,φ} · M · |S| · J · (log_b N + 2)`, where `J = (b-1)b^{k_top-1}` and `|f| ≤ M` on `[1,N]`.
This is the paper's "changes `O_b(J log N)` integers `n ≤ N`, costing `≪_b QJ log N`"
(here with the weight bound `M`, `M = log N` for `Λ`). Proved from `lem:shell-clean` (1). -/
theorem step0_smoothing {b : ℕ} (hb : 2 ≤ b) {φ : ℝ → ℝ} (hφ : ShellClean.AdmPhi φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N kt kl : ℕ), 2 ≤ N → 1 ≤ kt → ∀ (α : ℝ) (f : ℕ → ℂ) (M : ℝ),
      (∀ n, 1 ≤ n → n ≤ N → ‖f n‖ ≤ M) → ∀ (S : Finset ℕ) (a y : ℕ → ℕ), (∀ q, y q ≤ N) →
      ∑ q ∈ S, ‖Delta (fun n => f n * Ftwo b α kt kl n) 1 (y q) q (a q)
          - Delta (fun n => f n * Fsm b α kt kl φ N n) 1 (y q) q (a q)‖
        ≤ C * M * S.card * ((b - 1) * b ^ (kt - 1) : ℕ) * (Nat.log b N + 2) := by
  obtain ⟨C, hC, -, hsc⟩ := DigitSums.H1.ShellClean.shell_clean b hb φ hφ
  refine ⟨4 * (C + 1), by positivity, ?_⟩
  intro N kt kl hN hkt α f M hM S a y hy
  classical
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set J : ℕ := (b - 1) * b ^ (kt - 1) with hJ
  have hJ1 : 1 ≤ J := Nat.one_le_iff_ne_zero.mpr (by
    rw [hJ]; exact Nat.mul_ne_zero (by omega) (by positivity))
  have hpowJ : b ^ (kt - 1) ≤ J := by rw [hJ]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hcard := card_jumpsTop hb hkt
  obtain ⟨-, hEq, -, hcount, -⟩ := hsc N hNr J hJ1 (gTop b kt α) (jumpsTop b kt)
    (gTop_pwConst hb hkt α) hcard
  set E := exSet (jumpsTop b kt) ((N : ℝ) ^ 2)⁻¹ with hE
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 le_rfl (by omega))
  -- the bad set
  set B := (Finset.Icc 1 N).filter (fun n => Ftwo b α kt kl n ≠ Fsm b α kt kl φ N n) with hB
  set L := Nat.log b N with hL
  have hBsub : B ⊆ Finset.Icc 1 (b ^ (kt - 1)) ∪ (Finset.Icc 1 (L + 1)).biUnion
      (fun r => (Finset.Ico (b ^ (r - 1)) (b ^ r)).filter
        (fun n : ℕ => Int.fract (Real.logb b n) ∈ E)) := by
    intro n hn
    rw [hB, Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_union]
    by_cases hsmall : n ≤ b ^ (kt - 1)
    · left; exact Finset.mem_Icc.mpr ⟨hn.1.1, hsmall⟩
    · right
      have hn0 : n ≠ 0 := by omega
      by_cases hmem : Int.fract (Real.logb b n) ∈ E
      · rw [Finset.mem_biUnion]
        refine ⟨numDigits b n, ?_, ?_⟩
        · rw [Finset.mem_Icc, numDigits_eq hb hn0]
          refine ⟨by omega, ?_⟩
          have := Nat.log_mono_right (b := b) hn.1.2
          omega
        · exact Finset.mem_filter.mpr ⟨mem_shell hb hn0, hmem⟩
      · exfalso
        apply hn.2
        rw [Ftwo_eq_mul, Fsm, hEq _ hmem, eTop_eq_gTop hb hkt (by omega)]
  have hBcard : (B.card : ℝ) ≤ J * (C * (L + 1) + 1) := by
    have h1 := Finset.card_le_card hBsub
    have h2 := (Finset.card_union_le (Finset.Icc 1 (b ^ (kt - 1))) ((Finset.Icc 1 (L + 1)).biUnion
      (fun r => (Finset.Ico (b ^ (r - 1)) (b ^ r)).filter
        (fun n : ℕ => Int.fract (Real.logb b n) ∈ E)))).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _)
    have h3 : ((B.card : ℕ) : ℝ) ≤ (Finset.Icc 1 (b ^ (kt - 1))).card +
        ∑ r ∈ Finset.Icc 1 (L + 1), (((Finset.Ico (b ^ (r - 1)) (b ^ r)).filter
          (fun n : ℕ => Int.fract (Real.logb b n) ∈ E)).card : ℝ) := by
      exact_mod_cast h1.trans h2
    have h4 : ∀ r ∈ Finset.Icc 1 (L + 1), (((Finset.Ico (b ^ (r - 1)) (b ^ r)).filter
          (fun n : ℕ => Int.fract (Real.logb b n) ∈ E)).card : ℝ) ≤ C * J := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      apply hcount r hr.1
      have : b ^ r ≤ b * N := by
        calc b ^ r ≤ b ^ (L + 1) := Nat.pow_le_pow_right (by omega) hr.2
          _ = b * b ^ L := by ring
          _ ≤ b * N := Nat.mul_le_mul_left _ (Nat.pow_log_le_self b (by omega))
      exact_mod_cast this
    have h5 := Finset.sum_le_sum h4
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at h5
    rw [Nat.card_Icc] at h3
    have h6 : ((b ^ (kt - 1) + 1 - 1 : ℕ) : ℝ) ≤ J := by
      rw [Nat.add_sub_cancel]; exact_mod_cast hpowJ
    have h7 : ((L + 1 + 1 - 1 : ℕ) : ℝ) = L + 1 := by rw [Nat.add_sub_cancel]; push_cast; ring
    rw [h7] at h5
    nlinarith
  -- pointwise bound
  have hw : ∀ n ∈ Finset.Icc 1 N, ‖f n * Ftwo b α kt kl n - f n * Fsm b α kt kl φ N n‖ ≤
      if n ∈ B then 2 * M else 0 := by
    intro n hn
    split_ifs with hnB
    · rw [← mul_sub, norm_mul]
      have hF : ‖Ftwo b α kt kl n - Fsm b α kt kl φ N n‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        have : ‖Ftwo b α kt kl n‖ = 1 := ShellClean.norm_e' _
        rw [this]
        linarith [norm_Fsm_le hb (α := α) (kl := kl) hkt hφ (by positivity : (0:ℝ) < N) n]
      have hfn := hM n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
      nlinarith [norm_nonneg (f n), norm_nonneg (Ftwo b α kt kl n - Fsm b α kt kl φ N n)]
    · have : Ftwo b α kt kl n = Fsm b α kt kl φ N n := by
        by_contra h; exact hnB (Finset.mem_filter.mpr ⟨hn, h⟩)
      rw [this, sub_self, norm_zero]
  have hsumw : ∑ n ∈ Finset.Icc 1 N, ‖f n * Ftwo b α kt kl n - f n * Fsm b α kt kl φ N n‖
      ≤ 2 * M * B.card := by
    refine (Finset.sum_le_sum hw).trans ?_
    rw [← Finset.sum_filter]
    have : (Finset.Icc 1 N).filter (fun n => n ∈ B) = B := by
      ext n; simp only [Finset.mem_filter, hB]; tauto
    rw [this, Finset.sum_const, nsmul_eq_mul]; ring_nf; rfl
  have hper : ∀ q ∈ S, ‖Delta (fun n => f n * Ftwo b α kt kl n) 1 (y q) q (a q)
      - Delta (fun n => f n * Fsm b α kt kl φ N n) 1 (y q) q (a q)‖ ≤ 4 * M * B.card := by
    intro q _
    rw [Delta_sub]
    refine (norm_Delta_le _ (hy q) q (a q)).trans ?_
    linarith
  refine (Finset.sum_le_sum hper).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hL0 : (0:ℝ) ≤ L := Nat.cast_nonneg L
  have hJr : (1:ℝ) ≤ J := by exact_mod_cast hJ1
  have key : 4 * M * (B.card : ℝ) ≤ 4 * (C + 1) * M * J * ((L : ℝ) + 2) := by
    have : (B.card : ℝ) ≤ (C + 1) * J * ((L : ℝ) + 2) := by
      refine hBcard.trans ?_
      nlinarith
    nlinarith
  have hS0 : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
  calc (S.card : ℝ) * (4 * M * B.card) ≤ S.card * (4 * (C + 1) * M * J * ((L : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left key hS0
    _ = 4 * (C + 1) * M * S.card * (J : ℝ) * ((L : ℝ) + 2) := by ring

/-! ## Reduction of `thm:uncond-twosided` to its mollified form -/

/-- For `k_top = 0` nothing changes: `F_two-sided = F_Δ`. -/
lemma Ftwo_eq_Fsm_zero {b : ℕ} (hb : 2 ≤ b) {φ : ℝ → ℝ} (hφ : ShellClean.AdmPhi φ) {N : ℝ}
    (hN : 0 < N) (α : ℝ) (kl n : ℕ) : Ftwo b α 0 kl n = Fsm b α 0 kl φ N n := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hg : ∀ u, gTop b 0 α u = 1 := by
    intro u
    simp only [gTop, Nat.cast_zero, zero_sub]
    have hlt : (b : ℝ) ^ (-1 + Int.fract u) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hb1 (by linarith [Int.fract_lt_one u])
    rw [(Nat.floor_eq_zero).mpr hlt]
    simp [DigitSums.H1.V36a.Item5.digitSum, e]
  have hs : ∀ u, smoothG (gTop b 0 α) φ (N ^ 2)⁻¹ u = 1 := by
    intro u
    simp only [smoothG, hg, one_mul]
    rw [integral_complex_ofReal, hφ.kerD_integral (by positivity)]
    simp
  have htop : sTop b 0 n = 0 := by
    simp only [sTop, numDigits, Nat.sub_zero]
    rw [Nat.div_eq_of_lt (Nat.lt_base_pow_length_digits (by omega))]
    simp [DigitSums.H1.V36a.Item5.digitSum]
  rw [Ftwo_eq_mul, Fsm, hs, htop]
  simp [e]

/-- `|f| ≤ max 1 (log N)` on `[1, N]` for `f ∈ {Λ, μ, 1_ℙ}`. -/
lemma norm_f_le {f : ℕ → ℂ} (hf : f ∈ ({vonMangoldtC, moebiusC, primeInd} : Set (ℕ → ℂ)))
    {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) : ‖f n‖ ≤ max 1 (Real.log N) := by
  rcases hf with rfl | rfl | rfl
  · simp only [vonMangoldtC, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    refine le_max_of_le_right (ArithmeticFunction.vonMangoldt_le_log.trans ?_)
    exact Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnN)
  · refine le_max_of_le_left ?_
    simp only [moebiusC, Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · refine le_max_of_le_left ?_
    simp only [primeInd]; split_ifs <;> simp

lemma card_dyadic_le {Q : ℝ} (hQ : 1 ≤ Q) : ((dyadic Q).card : ℝ) ≤ 2 * Q := by
  unfold dyadic
  rw [Nat.card_Ioc]
  have h1 : (⌊2 * Q⌋₊ : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
  have h2 : Q - 1 < (⌊Q⌋₊ : ℝ) := Nat.sub_one_lt_floor Q
  have h3 : ⌊Q⌋₊ ≤ ⌊2 * Q⌋₊ := Nat.floor_le_floor (by linarith)
  rw [Nat.cast_sub h3]
  linarith

lemma pow_kOf_le {b N : ℕ} (hb : 2 ≤ b) (hN : 1 ≤ N) {κ : ℝ} (hκ : 0 ≤ κ) :
    ((b ^ kOf b κ N : ℕ) : ℝ) ≤ (N : ℝ) ^ κ := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  by_cases hk : κ * Real.logb b N ≤ 0
  · have : kOf b κ N = 0 := Nat.floor_eq_zero.mpr (by linarith)
    rw [this, pow_zero, Nat.cast_one]
    exact Real.one_le_rpow hN1 hκ
  · push Not at hk
    have hfl : (kOf b κ N : ℝ) ≤ κ * Real.logb b N := Nat.floor_le hk.le
    push_cast
    rw [← Real.rpow_natCast]
    calc (b : ℝ) ^ (kOf b κ N : ℝ) ≤ (b : ℝ) ^ (κ * Real.logb b N) :=
          Real.rpow_le_rpow_of_exponent_le hb1.le hfl
      _ = (N : ℝ) ^ κ := by
          rw [mul_comm, Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) hb1.ne' hN0]

/-- The **mollified form** of `thm:uncond-twosided` (for a fixed admissible `φ`): the same bound
with `F_two-sided` replaced by `F_Δ(n) = e(α s_low(n)) g_Δ({log_b n})`. This is exactly what the
rest of the paper's proof (Step 0 after the smoothing: characters, Fourier expansion; Steps 1–3)
establishes. It is **not** proved here (see the module docstring for what it needs). -/
def SmoothedStatement (φ : ℝ → ℝ) : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ (α : ℝ), (∀ z : ℤ, ((b : ℝ) - 1) * α ≠ z) →
  ∀ (θ κt κl : ℝ), 0 < θ → θ < 1 / 2 → 0 ≤ κt → 0 ≤ κl → κt + κl < min (1 - 2 * θ) (1 / 3) →
  ∀ f ∈ ({vonMangoldtC, moebiusC, primeInd} : Set (ℕ → ℂ)),
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ N : ℕ, 2 ≤ N →
    ∀ (a : ℕ → ℕ), (∀ q, Nat.Coprime (a q) q) →
    ∀ (y : ℕ → ℕ), (∀ q, y q ≤ N) →
      ∑ q ∈ roughModuli b N θ ((κt + κl) / 2 + η),
          ‖Delta (fun n => f n * Fsm b α (kOf b κt N) (kOf b κl N) φ N n) 1 (y q) q (a q)‖
        ≤ K * (N : ℝ) ^ (1 - c)

lemma card_roughModuli_le {b N : ℕ} (hN : 1 ≤ N) {θ ρ : ℝ} (hθ : 0 ≤ θ) :
    ((roughModuli b N θ ρ).card : ℝ) ≤ 2 * (N : ℝ) ^ θ := by
  classical
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ θ := Real.one_le_rpow (by exact_mod_cast hN) hθ
  refine le_trans ?_ (card_dyadic_le h1)
  unfold roughModuli
  exact_mod_cast Finset.card_filter_le _ _

/-- `Nat.log b N ≤ log N / log 2`. -/
lemma natLog_le {b N : ℕ} (hb : 2 ≤ b) (hN : 1 ≤ N) :
    (Nat.log b N : ℝ) ≤ Real.log N / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : ((b ^ Nat.log b N : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.pow_log_le_self b (by omega)
  have h1 : (Nat.log b N : ℝ) * Real.log b ≤ Real.log N := by
    rw [← Real.log_pow]; push_cast at hpow
    exact Real.log_le_log (by positivity) hpow
  have h2 : Real.log 2 ≤ Real.log b := Real.log_le_log (by norm_num) (by exact_mod_cast hb)
  rw [le_div_iff₀ hl2]
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log b N)]

/-- **Reduction.** `thm:uncond-twosided` follows from its mollified form: Step 0's replacement of
`g_top` by `g_Δ` (via `lem:shell-clean`) costs `≪ N^{θ+κ_top} (log N)² ≪ N^{1-θ/2}`. -/
theorem uncondTwoSided_of_smoothed {φ : ℝ → ℝ} (hφ : ShellClean.AdmPhi φ)
    (h : SmoothedStatement φ) : UncondTwoSidedStatement := by
  intro b hb α hα θ κt κl hθ hθ2 hκt hκl hκ f hf
  obtain ⟨η₀, hη₀, hη⟩ := h b hb α hα θ κt κl hθ hθ2 hκt hκl hκ f hf
  refine ⟨η₀, hη₀, fun η h0 h1 => ?_⟩
  obtain ⟨c, hc, K, hK⟩ := hη η h0 h1
  obtain ⟨C0, hC0, hstep⟩ := step0_smoothing hb hφ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hκ1 : κt + κl < 1 - 2 * θ := lt_of_lt_of_le hκ (min_le_left _ _)
  set A : ℝ := 4 / θ + 2 with hA
  set C1 : ℝ := 2 * C0 / Real.log 2 * A ^ 2 with hC1
  refine ⟨min c (θ / 2), lt_min hc (by linarith), max K 0 + C1, fun N hN a ha y hy => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  set S := roughModuli b N θ ((κt + κl) / 2 + η) with hS
  set kt := kOf b κt N with hkt
  set kl := kOf b κl N with hkl
  -- the smoothing cost
  have hcost : ∑ q ∈ S, ‖Delta (fun n => f n * Ftwo b α kt kl n) 1 (y q) q (a q)
      - Delta (fun n => f n * Fsm b α kt kl φ N n) 1 (y q) q (a q)‖ ≤ C1 * (N : ℝ) ^ (1 - θ / 2) := by
    rcases Nat.eq_zero_or_pos kt with hk0 | hk1
    · have : ∀ q, Delta (fun n => f n * Ftwo b α kt kl n) 1 (y q) q (a q)
          - Delta (fun n => f n * Fsm b α kt kl φ N n) 1 (y q) q (a q) = 0 := by
        intro q
        rw [hk0]
        simp_rw [Ftwo_eq_Fsm_zero hb hφ hN0 α kl]
        exact sub_self _
      simp_rw [this, norm_zero, Finset.sum_const_zero]
      have : 0 ≤ C1 := by positivity
      positivity
    · have hM : ∀ n, 1 ≤ n → n ≤ N → ‖f n‖ ≤ max 1 (Real.log N) :=
        fun n hn1 hnN => norm_f_le hf hn1 hnN
      refine (hstep N kt kl hN hk1 α f _ hM S a y hy).trans ?_
      -- bound each factor
      have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
      have hS' := card_roughModuli_le (b := b) (ρ := (κt + κl) / 2 + η) (by omega : 1 ≤ N) hθ.le
      have hJ : (((b - 1) * b ^ (kt - 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ κt := by
        refine le_trans ?_ (pow_kOf_le hb (by omega) hκt)
        have : (b - 1) * b ^ (kt - 1) ≤ b ^ kt := by
          calc (b - 1) * b ^ (kt - 1) ≤ b * b ^ (kt - 1) := Nat.mul_le_mul_right _ (by omega)
            _ = b ^ kt := by rw [← pow_succ']; congr 1; omega
        exact_mod_cast this
      have hL := natLog_le hb (by omega : 1 ≤ N)
      have hL2 : (Nat.log b N : ℝ) + 2 ≤ (Real.log N + 2) / Real.log 2 := by
        have : Real.log 2 < 1 := by
          have := Real.log_two_lt_d9; linarith
        rw [add_div]
        have : 2 ≤ 2 / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
        linarith
      have hM2 : max 1 (Real.log N) ≤ Real.log N + 2 := max_le (by linarith) (by linarith)
      have hlogpow : Real.log N + 2 ≤ A * (N : ℝ) ^ (θ / 4) := by
        have h4 : Real.log N ≤ (N : ℝ) ^ (θ / 4) / (θ / 4) :=
          Real.log_le_rpow_div hN0.le (by positivity)
        have h5 : (1 : ℝ) ≤ (N : ℝ) ^ (θ / 4) := Real.one_le_rpow hN1 (by positivity)
        have h6 : (N : ℝ) ^ (θ / 4) / (θ / 4) = 4 / θ * (N : ℝ) ^ (θ / 4) := by
          field_simp
        rw [hA]; nlinarith
      have hexp : (N : ℝ) ^ θ * (N : ℝ) ^ κt ≤ (N : ℝ) ^ (1 - θ) := by
        rw [← Real.rpow_add hN0]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have hfinal : (N : ℝ) ^ (1 - θ) * ((N : ℝ) ^ (θ / 4)) ^ 2 = (N : ℝ) ^ (1 - θ / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
        congr 1; push_cast; ring
      have hpos1 : 0 ≤ (N : ℝ) ^ θ := by positivity
      have hpos2 : 0 ≤ (N : ℝ) ^ κt := by positivity
      have hpos3 : 0 ≤ (N : ℝ) ^ (θ / 4) := by positivity
      calc C0 * max 1 (Real.log N) * (S.card : ℝ) * (((b - 1) * b ^ (kt - 1) : ℕ) : ℝ)
            * ((Nat.log b N : ℝ) + 2)
          ≤ C0 * (Real.log N + 2) * (2 * (N : ℝ) ^ θ) * (N : ℝ) ^ κt
            * ((Real.log N + 2) / Real.log 2) := by
            gcongr
          _ = 2 * C0 / Real.log 2 * ((N : ℝ) ^ θ * (N : ℝ) ^ κt) * (Real.log N + 2) ^ 2 := by
            field_simp
          _ ≤ 2 * C0 / Real.log 2 * (N : ℝ) ^ (1 - θ) * (A * (N : ℝ) ^ (θ / 4)) ^ 2 := by
            gcongr
          _ = C1 * (N : ℝ) ^ (1 - θ / 2) := by
            rw [hC1, ← hfinal]; ring
  -- combine
  have htri : ∀ q ∈ S, ‖Delta (fun n => f n * Ftwo b α kt kl n) 1 (y q) q (a q)‖ ≤
      ‖Delta (fun n => f n * Fsm b α kt kl φ N n) 1 (y q) q (a q)‖ +
      ‖Delta (fun n => f n * Ftwo b α kt kl n) 1 (y q) q (a q)
        - Delta (fun n => f n * Fsm b α kt kl φ N n) 1 (y q) q (a q)‖ := by
    intro q _
    have := norm_add_le (Delta (fun n => f n * Fsm b α kt kl φ N n) 1 (y q) q (a q))
      (Delta (fun n => f n * Ftwo b α kt kl n) 1 (y q) q (a q)
        - Delta (fun n => f n * Fsm b α kt kl φ N n) 1 (y q) q (a q))
    rwa [add_sub_cancel] at this
  have hsm := hK N hN a ha y hy
  rw [← hkt, ← hkl] at hsm
  have hmono1 : (N : ℝ) ^ (1 - c) ≤ (N : ℝ) ^ (1 - min c (θ / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_left c (θ / 2)])
  have hmono2 : (N : ℝ) ^ (1 - θ / 2) ≤ (N : ℝ) ^ (1 - min c (θ / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_right c (θ / 2)])
  have hC1pos : 0 ≤ C1 := by positivity
  have hNp : 0 ≤ (N : ℝ) ^ (1 - c) := by positivity
  calc ∑ q ∈ S, ‖Delta (fun n => f n * Ftwo b α kt kl n) 1 (y q) q (a q)‖
      ≤ ∑ q ∈ S, (‖Delta (fun n => f n * Fsm b α kt kl φ N n) 1 (y q) q (a q)‖ +
          ‖Delta (fun n => f n * Ftwo b α kt kl n) 1 (y q) q (a q)
            - Delta (fun n => f n * Fsm b α kt kl φ N n) 1 (y q) q (a q)‖) :=
        Finset.sum_le_sum htri
    _ ≤ K * (N : ℝ) ^ (1 - c) + C1 * (N : ℝ) ^ (1 - θ / 2) := by
        rw [Finset.sum_add_distrib]; exact add_le_add hsm hcost
    _ ≤ max K 0 * (N : ℝ) ^ (1 - min c (θ / 2)) + C1 * (N : ℝ) ^ (1 - min c (θ / 2)) := by
        have := (mul_le_mul_of_nonneg_right (le_max_left K 0) hNp).trans
            (mul_le_mul_of_nonneg_left hmono1 (le_max_right K 0))
        have := mul_le_mul_of_nonneg_left hmono2 hC1pos
        linarith
    _ = (max K 0 + C1) * (N : ℝ) ^ (1 - min c (θ / 2)) := by ring

end DigitSums.H1.UncondTwoSided

#print axioms DigitSums.H1.UncondTwoSided.uncondTwoSided_of_smoothed
#print axioms DigitSums.H1.UncondTwoSided.step0_smoothing
#print axioms DigitSums.H1.UncondTwoSided.gTop_pwConst
#print axioms DigitSums.H1.UncondTwoSided.eTop_eq_gTop
#print axioms DigitSums.H1.UncondTwoSided.prime_mem_roughModuli
#print axioms DigitSums.H1.UncondTwoSided.exponents
