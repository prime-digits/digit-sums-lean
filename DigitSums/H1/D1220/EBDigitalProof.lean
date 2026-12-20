import Mathlib
import DigitSums.H1.D1220.EBWindow
import DigitSums.H1.D1220.EBDivisor

/-!
# D1220.EB — proof of `Node_DigitalConcrete` (eq:eb-digital-base, Paper 1 v4.3 l. 1440–1444)

`B* = ∑_{1<u≤P², (u,b)=1, u∤r0} τ(u)²/√u · ∑*_a |V_{G u}(a/u)| ≪ exp(−c√n)` uniformly over
families `G` of subcell cylinders with one shared interior.

* `u < U0 = b^h`, `h = ⌊η√n⌋`: grid `l`-blocks (`l = h + r0 + 2`) in the interior
  `[A, m'−A)`, `A = ⌈n/100⌉`, at most `n^{0.4} + 2T ≤ 3n^{0.4}+4` of them lost; lem:base-digits(iii).
* `u ≥ U0`: dyadic ranges; ONE window `[A, A+M)` in the interior (`M = 2h + 4 + ⌈n/(2500 log b)⌉`,
  so `4U² ≤ b^M` for every dyadic `U ≤ 2 U0 e^{n/5000}`), shared by all `G u` thanks to
  `SameInterior` (`base_digits_ii_fam`); its block list has `≤ 4n^{0.4}+5` blocks.
* the divisor bound `τ(u) ≤ C u^{0.05}` (`EBDivisor.lemma_divisor`).
* `n < n0`: a crude finite bound.

No `sorry`, no `axiom`, no `native_decide`.
-/

open Finset
open scoped BigOperators

noncomputable section

namespace D1220.EB

open DigitSums.H1.EndBlock DigitSums.H1.P1B1.TermFullDigital DigitSums.H1.P1B1.WindowClip

/-! ## Elementary helpers -/

lemma absorb045 (D a : ℝ) (hD : 0 ≤ D) (ha : 0 < a) :
    ∃ K : ℝ, ∀ x : ℝ, 1 ≤ x → D * x ^ (0.45 : ℝ) ≤ a * Real.sqrt x + K := by
  refine ⟨D * (D / a) ^ 9, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  set y := x ^ (0.05 : ℝ) with hydef
  have hy1 : 1 ≤ y := Real.one_le_rpow hx (by norm_num)
  have h9 : x ^ (0.45 : ℝ) = y ^ 9 := by
    rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have h10 : Real.sqrt x = y ^ 10 := by
    rw [Real.sqrt_eq_rpow, hydef, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  rw [h9, h10]
  have hK : 0 ≤ D * (D / a) ^ 9 := by positivity
  have hy9 : 0 ≤ y ^ 9 := by positivity
  by_cases hy : D / a ≤ y
  · have h1 : D ≤ a * y := by rwa [div_le_iff₀ ha, mul_comm] at hy
    have : D * y ^ 9 ≤ a * y ^ 10 := by
      calc D * y ^ 9 ≤ (a * y) * y ^ 9 := mul_le_mul_of_nonneg_right h1 hy9
        _ = a * y ^ 10 := by ring
    linarith
  · push Not at hy
    have h1 : y ^ 9 ≤ (D / a) ^ 9 := pow_le_pow_left₀ (by linarith) hy.le 9
    have h2 : D * y ^ 9 ≤ D * (D / a) ^ 9 := mul_le_mul_of_nonneg_left h1 hD
    have : 0 ≤ a * y ^ 10 := by positivity
    linarith

lemma theta_eq_of_same {n m' : ℕ} {g g' : TwCyl} (h : SameInterior n m' g g')
    (hr : g.r0 = g'.r0) (b s : ℕ) : g.θ b s = g'.θ b s := by
  obtain ⟨_, _, hT, hrun⟩ := h
  unfold TwCyl.θ
  rw [hr]
  refine Fintype.sum_equiv (finCongr hT) _ _ (fun t => ?_)
  obtain ⟨h1, h2, h3⟩ := hrun t
  simp only [finCongr_apply, TwCyl.inR, h1, h2, h3]

lemma Z_iff_of_same {n m' : ℕ} {g g' : TwCyl} (h : SameInterior n m' g g') {s : ℕ}
    (hs : s ∉ subCollar n m') : s ∈ g.Z ↔ s ∈ g'.Z := by
  constructor
  · intro hz
    have h1 : s ∈ g.Z \ subCollar n m' := mem_sdiff.mpr ⟨hz, hs⟩
    rw [h.1] at h1; exact (mem_sdiff.mp h1).1
  · intro hz
    have h1 : s ∈ g'.Z \ subCollar n m' := mem_sdiff.mpr ⟨hz, hs⟩
    rw [← h.1] at h1; exact (mem_sdiff.mp h1).1

lemma not_mem_subCollar {n m' s : ℕ} (h1 : ⌈(n : ℝ) / 100⌉₊ ≤ s)
    (h2 : s + ⌈(n : ℝ) / 100⌉₊ < m') : s ∉ subCollar n m' := by
  simp only [subCollar, mem_union, mem_range, mem_Ico, not_or, not_and, not_lt]
  exact ⟨h1, fun h => by omega⟩

lemma card_interior_le {b n r0 m' : ℕ} {g : TwCyl} (hg : IsSubcell b n r0 m' g) {a c : ℕ}
    (ha : ⌈(n : ℝ) / 100⌉₊ ≤ a) (hc : c + ⌈(n : ℝ) / 100⌉₊ ≤ m') :
    ((g.Z.filter (fun z => a ≤ z ∧ z < c)).card : ℝ) ≤ (n : ℝ) ^ (0.4 : ℝ) := by
  refine le_trans ?_ hg.interior
  exact_mod_cast card_le_card fun z hz => by
    obtain ⟨hzZ, h1, h2⟩ := mem_filter.mp hz
    exact mem_sdiff.mpr ⟨hzZ, not_mem_subCollar (by omega) (by omega)⟩

lemma norm_V_le_one' (C : TwCyl) {b m u : ℕ} (hb : 2 ≤ b) (hZ : C.Z ⊆ range m) (hd : C.Disj)
    (hu : 1 < u) (hub : Nat.Coprime u b) (hur : ¬ u ∣ C.r0) (a : ℕ) (hau : Nat.Coprime a u) :
    ‖C.V b m ((a : ℝ) / (u : ℝ))‖ ≤ 1 := by
  have ha' : Int.gcd (a : ℤ) u = 1 := by rw [Int.gcd_natCast_natCast]; exact hau
  have h := C.base_digits_iii' hb hZ hd hu hub hur ha'
    (l := ⌈Real.logb b ((u : ℝ) * C.r0) + 2⌉₊) (Nat.le_ceil _) ∅ (by simp) (by simp)
  simpa using h

lemma card_red (u : ℕ) :
    (((range u).filter (fun a => Nat.Coprime a u)).card : ℝ) = (u.totient : ℝ) := by
  have : ((range u).filter (fun a => Nat.Coprime a u)).card = u.totient := by
    rw [Nat.totient_eq_card_coprime]; congr 1; ext a; simp [Nat.coprime_comm]
  exact_mod_cast this

lemma redSum_le_totient (C : TwCyl) {b m u : ℕ} (hb : 2 ≤ b) (hZ : C.Z ⊆ range m)
    (hd : C.Disj) (hu : 1 < u) (hub : Nat.Coprime u b) (hur : ¬ u ∣ C.r0) :
    redSum C b m u ≤ u.totient := by
  unfold redSum
  calc ∑ a ∈ (range u).filter (fun a => Nat.Coprime a u), ‖C.V b m ((a : ℝ) / (u : ℝ))‖
      ≤ ∑ _a ∈ (range u).filter (fun a => Nat.Coprime a u), (1 : ℝ) :=
        sum_le_sum fun a ha => norm_V_le_one' C hb hZ hd hu hub hur a (mem_filter.mp ha).2
    _ = u.totient := by rw [sum_const, nsmul_eq_mul, mul_one, card_red]

/-- `(1 - c_b)^k ≤ exp(−c_b k)`. -/
lemma one_sub_cb_pow_le {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    (1 - cb b) ^ k ≤ Real.exp (-(cb b) * k) := by
  have h0 : 0 ≤ 1 - cb b := by have := cb_le_one hb; linarith
  have h1 : 1 - cb b ≤ Real.exp (-(cb b)) := by have := Real.add_one_le_exp (-(cb b)); linarith
  calc (1 - cb b) ^ k ≤ Real.exp (-(cb b)) ^ k := pow_le_pow_left₀ h0 h1 k
    _ = Real.exp (-(cb b) * k) := by rw [← Real.exp_nat_mul]; ring_nf

/-- The weight `τ(u)²/√u` is at most `u²`. -/
lemma wt_le_sq (u : ℕ) : ((u.divisors.card : ℝ)) ^ 2 / Real.sqrt u ≤ (u : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos u with h0 | hpos
  · subst h0; simp
  have h1 : ((u.divisors.card : ℝ)) ≤ u := by exact_mod_cast Nat.card_divisors_le_self u
  have hs : 1 ≤ Real.sqrt u := by
    rw [Real.one_le_sqrt]; exact_mod_cast hpos
  rw [div_le_iff₀ (by linarith)]
  have : ((u.divisors.card : ℝ)) ^ 2 ≤ (u : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  nlinarith [sq_nonneg (u : ℝ)]

/-- Divisor bound: `τ(u)²/√u ≤ C_d² / u^{0.4}`. -/
lemma wt_le_div {u : ℕ} (hu : 1 ≤ u) :
    ((u.divisors.card : ℝ)) ^ 2 / Real.sqrt u ≤
      ((1 + 1 / ((0.05 : ℝ) * Real.log 2)) ^ ((2 : ℝ) ^ (1 / (0.05 : ℝ)))) ^ 2 /
        (u : ℝ) ^ (0.4 : ℝ) := by
  set Cd := (1 + 1 / ((0.05 : ℝ) * Real.log 2)) ^ ((2 : ℝ) ^ (1 / (0.05 : ℝ)))
  have hd := Div.lemma_divisor (δ := 0.05) (by norm_num) hu
  have hu0 : (0 : ℝ) < u := by exact_mod_cast hu
  have hτ : ((u.divisors.card : ℝ)) ^ 2 ≤ (Cd * (u : ℝ) ^ (0.05 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hd 2
  have hsq : Real.sqrt u = (u : ℝ) ^ (0.4 : ℝ) * (u : ℝ) ^ (0.1 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hu0]; norm_num
  have hp : ((u : ℝ) ^ (0.05 : ℝ)) ^ 2 = (u : ℝ) ^ (0.1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  have h01 : 0 < (u : ℝ) ^ (0.1 : ℝ) := by positivity
  have h04 : 0 < (u : ℝ) ^ (0.4 : ℝ) := by positivity
  rw [hsq, div_le_div_iff₀ (by positivity) h04]
  calc ((u.divisors.card : ℝ)) ^ 2 * (u : ℝ) ^ (0.4 : ℝ)
      ≤ (Cd * (u : ℝ) ^ (0.05 : ℝ)) ^ 2 * (u : ℝ) ^ (0.4 : ℝ) :=
        mul_le_mul_of_nonneg_right hτ h04.le
    _ = Cd ^ 2 * ((u : ℝ) ^ (0.4 : ℝ) * (u : ℝ) ^ (0.1 : ℝ)) := by rw [mul_pow, hp]; ring

/-! ## The two parts -/

/-- **Small denominators** (lem:base-digits(iii) on grid blocks of the interior). -/
lemma small_term {b n r0 m' : ℕ} (hb : 2 ≤ b) {g : TwCyl} (hg : IsSubcell b n r0 m' g)
    {l J u : ℕ} (hl : 1 ≤ l) (hfit : ⌈(n : ℝ) / 100⌉₊ + J * l + ⌈(n : ℝ) / 100⌉₊ ≤ m')
    (hu : 1 < u) (hub : Nat.Coprime u b) (hur : ¬ u ∣ r0)
    (hlu : Real.logb b ((u : ℝ) * r0) + 2 ≤ l) :
    redSum g b m' u ≤
      u.totient * Real.exp (-(cb b) * ((J : ℝ) - (3 * (n : ℝ) ^ (0.4 : ℝ) + 4))) := by
  set A := ⌈(n : ℝ) / 100⌉₊
  obtain ⟨S, hS, hSd, hJ⟩ := exists_grid_blocks g (m := m') (a := A) (J := J) hl (by omega)
  have hZw := card_interior_le hg (a := A) (c := A + J * l) le_rfl (by omega)
  have hT : (g.T : ℝ) ≤ (n : ℝ) ^ (0.4 : ℝ) + 2 := hg.runs
  have hJr : (J : ℝ) ≤ S.card + ((n : ℝ) ^ (0.4 : ℝ) + 2 * ((n : ℝ) ^ (0.4 : ℝ) + 2)) := by
    have : (J : ℝ) ≤ S.card + (((g.Z.filter (fun z => A ≤ z ∧ z < A + J * l)).card : ℝ) +
        2 * g.T) := by exact_mod_cast hJ
    linarith
  have hr0 : g.r0 = r0 := hg.r0eq
  have hur' : ¬ u ∣ g.r0 := by rw [hr0]; exact hur
  have hlu' : Real.logb b ((u : ℝ) * g.r0) + 2 ≤ l := by rw [hr0]; exact hlu
  have hpt : ∀ a ∈ (range u).filter (fun a => Nat.Coprime a u),
      ‖g.V b m' ((a : ℝ) / (u : ℝ))‖ ≤ (1 - cb b) ^ S.card := by
    intro a ha
    have ha' : Int.gcd (a : ℤ) u = 1 := by
      rw [Int.gcd_natCast_natCast]; exact (mem_filter.mp ha).2
    have h := g.base_digits_iii' hb hg.Zsub hg.disj hu hub hur' ha' hlu' S hS hSd
    simpa using h
  have hcb0 : 0 ≤ cb b := cb_nonneg hb
  have htot : (0 : ℝ) ≤ u.totient := by positivity
  calc redSum g b m' u
      ≤ ∑ _a ∈ (range u).filter (fun a => Nat.Coprime a u), (1 - cb b) ^ S.card :=
        sum_le_sum hpt
    _ = u.totient * (1 - cb b) ^ S.card := by rw [sum_const, nsmul_eq_mul, card_red]
    _ ≤ u.totient * Real.exp (-(cb b) * S.card) :=
        mul_le_mul_of_nonneg_left (one_sub_cb_pow_le hb _) htot
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ htot
        apply Real.exp_le_exp.mpr
        nlinarith

/-- **One dyadic range** with the shared window `[A, A+M)` (lem:base-digits(ii), family form). -/
lemma large_term {b n r0 m' : ℕ} (hb : 2 ≤ b) {G : ℕ → TwCyl}
    (hG : ∀ u, IsSubcell b n r0 m' (G u)) (hS : ∀ u v, SameInterior n m' (G u) (G v)) {M : ℕ}
    (hfit : ⌈(n : ℝ) / 100⌉₊ + M + ⌈(n : ℝ) / 100⌉₊ ≤ m') {U : ℝ} (hU : 1 ≤ U)
    (hUm : 4 * U ^ 2 ≤ (b : ℝ) ^ M) (Us : Finset ℕ)
    (hUs : ∀ u ∈ Us, U ≤ u ∧ (u : ℝ) < 2 * U ∧ Nat.Coprime u b) :
    ∑ u ∈ Us, redSum (G u) b m' u ≤
      8 * ((b : ℝ) * (3 + (M : ℝ) * Real.log b)) ^ (4 * (n : ℝ) ^ (0.4 : ℝ) + 5) := by
  set A := ⌈(n : ℝ) / 100⌉₊
  obtain ⟨htc, hlen, hX⟩ := window_factor_le (G 0) (by omega : 1 ≤ b) (hG 0).disj A M
  have h := base_digits_ii_fam G (G 0) hb (fun u => (hG u).Zsub) hU (s0 := A) (m' := M)
    (by omega) hUm (hG 0).disj _ htc hlen
    (fun u k hk => Z_iff_of_same (hS u 0) (not_mem_subCollar (by omega) (by omega)))
    (fun u k hk => theta_eq_of_same (hS u 0) (by rw [(hG u).r0eq, (hG 0).r0eq]) b _) Us hUs
  refine h.trans (hX.trans ?_)
  have hZw := card_interior_le (hG 0) (a := A) (c := A + M) le_rfl (by omega)
  have hT : ((G 0).T : ℝ) ≤ (n : ℝ) ^ (0.4 : ℝ) + 2 := (hG 0).runs
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hlog : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hbase : 1 ≤ (b : ℝ) * (3 + (M : ℝ) * Real.log b) := by
    nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M), mul_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M) hlog]
  rw [← Real.rpow_natCast]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.rpow_le_rpow_of_exponent_le hbase
  push_cast
  linarith

/-- `B*` termwise: `τ(u)²/√u · ∑*_a |V| ≤ u³`. -/
lemma term_le_cube {b n r0 m' : ℕ} (hb : 2 ≤ b) {g : TwCyl} (hg : IsSubcell b n r0 m' g) {u : ℕ}
    (hu : u ∈ BUset b r0 n) :
    ((u.divisors.card : ℝ)) ^ 2 / Real.sqrt u * redSum g b m' u ≤ (u : ℝ) ^ 3 := by
  simp only [BUset, mem_filter, mem_Icc] at hu
  obtain ⟨⟨hu2, _⟩, hub, hur⟩ := hu
  have hr := redSum_le_totient g hb hg.Zsub hg.disj (by omega) hub (by rw [hg.r0eq]; exact hur)
  have ht : (u.totient : ℝ) ≤ u := by exact_mod_cast Nat.totient_le u
  have hw := wt_le_sq u
  have hw0 : 0 ≤ ((u.divisors.card : ℝ)) ^ 2 / Real.sqrt u := by positivity
  calc ((u.divisors.card : ℝ)) ^ 2 / Real.sqrt u * redSum g b m' u
      ≤ (u : ℝ) ^ 2 * u := mul_le_mul hw (hr.trans ht) (redSum_nonneg _ _ _ _) (by positivity)
    _ = (u : ℝ) ^ 3 := by ring

/-- The divisor-bound constant `C_d = (1 + 1/(0.05 log 2))^{2^{20}}`. -/
def Cdiv : ℝ := (1 + 1 / ((0.05 : ℝ) * Real.log 2)) ^ ((2 : ℝ) ^ (1 / (0.05 : ℝ)))

lemma Cdiv_pos : 0 < Cdiv := by unfold Cdiv; positivity

/-- **Core bound.** With `U0 = b^h`, block length `l`, `J` grid blocks, window length `M` and `K`
dyadic ranges satisfying the fitting conditions,
`B* ≤ (b^h)^4 e^{−c_b (J − 3n^{0.4} − 4)} + K · C_d²/(b^h)^{0.4} · 8 (b(3+M log b))^{4n^{0.4}+5}`. -/
theorem core_bound {b r0 n m' : ℕ} (hb : 2 ≤ b) {G : ℕ → TwCyl}
    (hG : ∀ u, IsSubcell b n r0 m' (G u)) (hS : ∀ u v, SameInterior n m' (G u) (G v))
    {h l J M K : ℕ} (hl : 1 ≤ l)
    (hlow : ∀ u ∈ BUset b r0 n, u < b ^ h → Real.logb b ((u : ℝ) * r0) + 2 ≤ l)
    (hfitJ : ⌈(n : ℝ) / 100⌉₊ + J * l + ⌈(n : ℝ) / 100⌉₊ ≤ m')
    (hfitM : ⌈(n : ℝ) / 100⌉₊ + M + ⌈(n : ℝ) / 100⌉₊ ≤ m')
    (htop : ∀ u ∈ BUset b r0 n, (u : ℝ) < ((b ^ h : ℕ) : ℝ) * 2 ^ K)
    (hUm : ∀ k < K, 4 * dyU ((b ^ h : ℕ) : ℝ) k ^ 2 ≤ (b : ℝ) ^ M) :
    BstarFam b r0 n m' G ≤
      ((b ^ h : ℕ) : ℝ) ^ 4 * Real.exp (-(cb b) * ((J : ℝ) - (3 * (n : ℝ) ^ (0.4 : ℝ) + 4))) +
        K * (Cdiv ^ 2 / ((b ^ h : ℕ) : ℝ) ^ (0.4 : ℝ) *
          (8 * ((b : ℝ) * (3 + (M : ℝ) * Real.log b)) ^ (4 * (n : ℝ) ^ (0.4 : ℝ) + 5))) := by
  set U0 : ℝ := ((b ^ h : ℕ) : ℝ) with hU0def
  have hU01 : 1 ≤ U0 := by rw [hU0def]; exact_mod_cast Nat.one_le_pow _ _ (by omega)
  set E := Real.exp (-(cb b) * ((J : ℝ) - (3 * (n : ℝ) ^ (0.4 : ℝ) + 4)))
  set X := 8 * ((b : ℝ) * (3 + (M : ℝ) * Real.log b)) ^ (4 * (n : ℝ) ^ (0.4 : ℝ) + 5)
  set wt : ℕ → ℝ := fun u => ((u.divisors.card : ℝ)) ^ 2 / Real.sqrt u
  unfold BstarFam
  rw [← sum_filter_add_sum_filter_not (BUset b r0 n) (fun u : ℕ => u < b ^ h)]
  refine add_le_add ?_ ?_
  · -- small denominators
    have hterm : ∀ u ∈ (BUset b r0 n).filter (fun u : ℕ => u < b ^ h),
        wt u * redSum (G u) b m' u ≤ U0 ^ 3 * E := by
      intro u hu
      obtain ⟨huB, hlt⟩ := mem_filter.mp hu
      have huB' := huB
      simp only [BUset, mem_filter, mem_Icc] at huB'
      obtain ⟨⟨hu2, _⟩, hub, hur⟩ := huB'
      have hs := small_term hb (hG u) hl hfitJ (by omega) hub hur (hlow u huB hlt)
      have hw := wt_le_sq u
      have ht : (u.totient : ℝ) ≤ u := by exact_mod_cast Nat.totient_le u
      have huU : (u : ℝ) ≤ U0 := by rw [hU0def]; exact_mod_cast hlt.le
      have hE0 : 0 ≤ E := (Real.exp_pos _).le
      calc wt u * redSum (G u) b m' u ≤ (u : ℝ) ^ 2 * (u.totient * E) :=
            mul_le_mul hw hs (redSum_nonneg _ _ _ _) (by positivity)
        _ ≤ (u : ℝ) ^ 2 * (u * E) := by gcongr
        _ = (u : ℝ) ^ 3 * E := by ring
        _ ≤ U0 ^ 3 * E := by gcongr
    calc ∑ u ∈ (BUset b r0 n).filter (fun u : ℕ => u < b ^ h), wt u * redSum (G u) b m' u
        ≤ ∑ _u ∈ (BUset b r0 n).filter (fun u : ℕ => u < b ^ h), U0 ^ 3 * E := sum_le_sum hterm
      _ = ((BUset b r0 n).filter (fun u : ℕ => u < b ^ h)).card * (U0 ^ 3 * E) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ U0 * (U0 ^ 3 * E) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : ((BUset b r0 n).filter (fun u : ℕ => u < b ^ h)).card ≤ b ^ h := by
            calc _ ≤ (range (b ^ h)).card := card_le_card fun u hu => by
                    simpa using (mem_filter.mp hu).2
              _ = b ^ h := card_range _
          rw [hU0def]; exact_mod_cast this
      _ = U0 ^ 4 * E := by ring
  · -- dyadic ranges
    set H := (BUset b r0 n).filter (fun u : ℕ => ¬ u < b ^ h)
    have hU0pos : 0 < U0 := by linarith
    have hcov : ∀ u ∈ H, ∃ k < K,
        (fun k (u : ℕ) => dyU U0 k ≤ u ∧ (u : ℝ) < 2 * dyU U0 k) k u := by
      intro u hu
      obtain ⟨huB, hge⟩ := mem_filter.mp hu
      push Not at hge
      exact exists_dyadic hU0pos (by rw [hU0def]; exact_mod_cast hge) (htop u huB)
    refine (sum_le_sum_cover (fun u => wt u * redSum (G u) b m' u)
      (fun u _ => mul_nonneg (by positivity) (redSum_nonneg _ _ _ _)) K _ hcov).trans ?_
    have hw : ∀ u ∈ H, wt u ≤ Cdiv ^ 2 / U0 ^ (0.4 : ℝ) := by
      intro u hu
      obtain ⟨_, hge⟩ := mem_filter.mp hu
      push Not at hge
      have hu1 : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by omega)) hge
      have huU : U0 ≤ u := by rw [hU0def]; exact_mod_cast hge
      refine (wt_le_div hu1).trans ?_
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact Real.rpow_le_rpow (by positivity) huU (by norm_num)
    have hk : ∀ k ∈ range K, ∑ u ∈ H.filter (fun u : ℕ => dyU U0 k ≤ u ∧ (u : ℝ) < 2 * dyU U0 k),
        wt u * redSum (G u) b m' u ≤ Cdiv ^ 2 / U0 ^ (0.4 : ℝ) * X := by
      intro k hkK
      have hkK' := mem_range.mp hkK
      have hUk : 1 ≤ dyU U0 k := by
        unfold dyU
        calc (1 : ℝ) ≤ U0 * 1 := by linarith
          _ ≤ U0 * 2 ^ k := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) hU0pos.le
      set Us := H.filter (fun u : ℕ => dyU U0 k ≤ u ∧ (u : ℝ) < 2 * dyU U0 k)
      have hUs : ∀ u ∈ Us, dyU U0 k ≤ u ∧ (u : ℝ) < 2 * dyU U0 k ∧ Nat.Coprime u b := by
        intro u hu
        obtain ⟨huH, h1, h2⟩ := mem_filter.mp hu
        have huB := (mem_filter.mp huH).1
        simp only [BUset, mem_filter] at huB
        exact ⟨h1, h2, huB.2.1⟩
      have hl2 := large_term hb hG hS hfitM hUk (hUm k hkK') Us hUs
      calc ∑ u ∈ Us, wt u * redSum (G u) b m' u
          ≤ ∑ u ∈ Us, Cdiv ^ 2 / U0 ^ (0.4 : ℝ) * redSum (G u) b m' u :=
            sum_le_sum fun u hu => mul_le_mul_of_nonneg_right
              (hw u (mem_filter.mp hu).1) (redSum_nonneg _ _ _ _)
        _ = Cdiv ^ 2 / U0 ^ (0.4 : ℝ) * ∑ u ∈ Us, redSum (G u) b m' u := by rw [mul_sum]
        _ ≤ Cdiv ^ 2 / U0 ^ (0.4 : ℝ) * X :=
            mul_le_mul_of_nonneg_left hl2 (by have := Cdiv_pos; positivity)
    calc ∑ k ∈ range K, ∑ u ∈ H.filter (fun u : ℕ => dyU U0 k ≤ u ∧ (u : ℝ) < 2 * dyU U0 k),
          wt u * redSum (G u) b m' u
        ≤ ∑ _k ∈ range K, Cdiv ^ 2 / U0 ^ (0.4 : ℝ) * X := sum_le_sum hk
      _ = K * (Cdiv ^ 2 / U0 ^ (0.4 : ℝ) * X) := by rw [sum_const, card_range, nsmul_eq_mul]

/-! ## Growth estimates -/

lemma rpow_le_rpow_exp {x : ℝ} (hx : 1 ≤ x) {p q : ℝ} (hpq : p ≤ q) : x ^ p ≤ x ^ q :=
  Real.rpow_le_rpow_of_exponent_le hx hpq

lemma log_growth {b : ℕ} (hb : 2 ≤ b) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℝ, 1 ≤ x →
    (x + 2) * ((b : ℝ) * (3 + x * Real.log b)) ^ (4 * x ^ (0.4 : ℝ) + 5) ≤
      Real.exp (D * x ^ (0.45 : ℝ)) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hlb : 0 ≤ Real.log b := Real.log_nonneg hb1
  set L0 := Real.log ((b : ℝ) * (3 + Real.log b))
  have hL0 : 0 ≤ L0 := Real.log_nonneg (by nlinarith)
  refine ⟨22 + 9 * (L0 + 20), by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  set base := (b : ℝ) * (3 + x * Real.log b)
  have hbase1 : 1 ≤ base := by nlinarith [mul_nonneg hx0.le hlb]
  have hbase0 : 0 < base := by linarith
  have h45 : 1 ≤ x ^ (0.45 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have h04 : 1 ≤ x ^ (0.4 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have h005 : 0 ≤ x ^ (0.05 : ℝ) := by positivity
  have h04_45 : x ^ (0.4 : ℝ) ≤ x ^ (0.45 : ℝ) := rpow_le_rpow_exp hx (by norm_num)
  have h005_45 : x ^ (0.05 : ℝ) ≤ x ^ (0.45 : ℝ) := rpow_le_rpow_exp hx (by norm_num)
  have hmul : x ^ (0.05 : ℝ) * x ^ (0.4 : ℝ) = x ^ (0.45 : ℝ) := by
    rw [← Real.rpow_add hx0]; norm_num
  have hlogx : Real.log x ≤ 20 * x ^ (0.05 : ℝ) := by
    have := Real.log_le_rpow_div hx0.le (show (0 : ℝ) < 0.05 by norm_num)
    linarith [show x ^ (0.05 : ℝ) / 0.05 = 20 * x ^ (0.05 : ℝ) by ring]
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  -- log (x+2) ≤ 22 x^0.45
  have hA : Real.log (x + 2) ≤ 22 * x ^ (0.45 : ℝ) := by
    have h1 : Real.log (x + 2) ≤ Real.log (3 * x) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hx0.ne'] at h1
    linarith
  -- log base ≤ L0 + 20 x^0.05
  have hB : Real.log base ≤ L0 + 20 * x ^ (0.05 : ℝ) := by
    have h1 : base ≤ (b : ℝ) * (3 + Real.log b) * x := by
      simp only [base]; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x - 1) hlb]
    have h2 := Real.log_le_log hbase0 h1
    rw [Real.log_mul (by positivity) hx0.ne'] at h2
    linarith
  have hB0 : 0 ≤ Real.log base := Real.log_nonneg hbase1
  have he : 4 * x ^ (0.4 : ℝ) + 5 ≤ 9 * x ^ (0.4 : ℝ) := by linarith
  have hC : Real.log base * (4 * x ^ (0.4 : ℝ) + 5) ≤ 9 * (L0 + 20) * x ^ (0.45 : ℝ) := by
    calc Real.log base * (4 * x ^ (0.4 : ℝ) + 5)
        ≤ (L0 + 20 * x ^ (0.05 : ℝ)) * (9 * x ^ (0.4 : ℝ)) :=
          mul_le_mul hB he (by positivity) (by positivity)
      _ = 9 * L0 * x ^ (0.4 : ℝ) + 180 * (x ^ (0.05 : ℝ) * x ^ (0.4 : ℝ)) := by ring
      _ ≤ 9 * L0 * x ^ (0.45 : ℝ) + 180 * x ^ (0.45 : ℝ) := by
          rw [hmul]; nlinarith
      _ = 9 * (L0 + 20) * x ^ (0.45 : ℝ) := by ring
  have hlhs : (x + 2) * base ^ (4 * x ^ (0.4 : ℝ) + 5) =
      Real.exp (Real.log (x + 2) + Real.log base * (4 * x ^ (0.4 : ℝ) + 5)) := by
    rw [Real.exp_add, Real.exp_log (by linarith), Real.rpow_def_of_pos hbase0]
  rw [hlhs]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- `b^h = exp(h log b)`. -/
lemma natpow_eq_exp {b : ℕ} (hb : 1 ≤ b) (h : ℕ) :
    ((b ^ h : ℕ) : ℝ) = Real.exp (h * Real.log b) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  push_cast
  rw [Real.exp_nat_mul, Real.exp_log hb0]

/-! ## The node -/

set_option maxHeartbeats 1000000 in
/-- **`Node_DigitalConcrete b r0` holds for every base `b ≥ 2`** (eq:eb-digital-base).
(For `b = 1` it is false: `V_g ≡ 1` for `Z = ∅`, `T = 0`.) -/
theorem digitalConcrete {b : ℕ} (hb : 2 ≤ b) (r0 : ℕ) : Node_DigitalConcrete b r0 := by
  rcases Nat.eq_zero_or_pos r0 with hr0 | hr0
  · subst hr0
    refine ⟨1, 0, one_pos, fun n m' _ G _ _ => ?_⟩
    have : BUset b 0 n = ∅ := by
      ext u; simp [BUset]
    simp [BstarFam, this]
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hb0 : (0 : ℝ) < b := by linarith
  set lb := Real.log b with hlbdef
  have hlb : 0 < lb := Real.log_pos hb1
  have hlb2 : 0.69 < lb := by
    have h2 : Real.log 2 ≤ lb := Real.log_le_log (by norm_num) (by exact_mod_cast hb)
    have := Real.log_two_gt_d9; linarith
  set cbb := cb b with hcbdef
  have hcb : 0 < cbb := by
    simp only [hcbdef, cb]
    have : (0 : ℝ) < (b : ℝ) - 1 := by linarith
    positivity
  set η := Real.sqrt (cbb / (32 * lb)) with hηdef
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hη2 : η ^ 2 = cbb / (32 * lb) := Real.sq_sqrt (by positivity)
  have hηlb : 4 * η * lb * η = 0.125 * cbb := by
    have : η ^ 2 * (32 * lb) = cbb := by rw [hη2]; field_simp
    linarith
  set a1 := 0.075 * cbb / η with ha1def
  set a2 := 0.4 * η * lb with ha2def
  set a := min a1 a2 with hadef
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have haa1 : a ≤ a1 := min_le_left _ _
  have haa2 : a ≤ a2 := min_le_right _ _
  obtain ⟨K1, hK1⟩ := absorb045 (8 * cbb) (a / 2) (by positivity) (by positivity)
  obtain ⟨D2, hD2, hgrow⟩ := log_growth hb
  obtain ⟨K2, hK2⟩ := absorb045 D2 (a / 2) hD2 (by positivity)
  set n0 := ⌈1000 + (((r0 : ℝ) + 2) / η) ^ 2 + (20 * η) ^ 2⌉₊ with hn0def
  set crude : ℕ → ℝ := fun n => ∑ u ∈ BUset b r0 n, (u : ℝ) ^ 3 with hcrude
  set Ksm := ∑ n ∈ range n0, crude n * Real.exp (a / 2 * Real.sqrt n) with hKsm
  set Kmain := Real.exp K1 + 8 * Cdiv ^ 2 * Real.exp (0.4 * lb + K2) with hKmain
  have hKm : 0 ≤ Kmain := by positivity
  have hKs : 0 ≤ Ksm := sum_nonneg fun n _ =>
    mul_nonneg (sum_nonneg fun u _ => by positivity) (Real.exp_pos _).le
  refine ⟨a / 2, Kmain + Ksm, by positivity, fun n m' hn G hG hS => ?_⟩
  have hexp0 : 0 < Real.exp (-(a / 2) * Real.sqrt n) := Real.exp_pos _
  by_cases hn0 : n < n0
  · -- small `n`: crude bound
    have hcr : BstarFam b r0 n m' G ≤ crude n :=
      sum_le_sum fun u hu => term_le_cube hb (hG u) hu
    have hle : crude n * Real.exp (a / 2 * Real.sqrt n) ≤ Ksm :=
      single_le_sum (f := fun n => crude n * Real.exp (a / 2 * Real.sqrt n))
        (fun n _ => mul_nonneg (sum_nonneg fun u _ => by positivity) (Real.exp_pos _).le)
        (mem_range.mpr hn0)
    have he : Real.exp (a / 2 * Real.sqrt n) * Real.exp (-(a / 2) * Real.sqrt n) = 1 := by
      rw [← Real.exp_add]; ring_nf; simp
    have h1 : crude n ≤ Ksm * Real.exp (-(a / 2) * Real.sqrt n) := by
      calc crude n = crude n * Real.exp (a / 2 * Real.sqrt n) *
            Real.exp (-(a / 2) * Real.sqrt n) := by rw [mul_assoc, he, mul_one]
        _ ≤ Ksm * Real.exp (-(a / 2) * Real.sqrt n) :=
            mul_le_mul_of_nonneg_right hle hexp0.le
    have := mul_nonneg hKm hexp0.le
    linarith
  push Not at hn0
  -- the main range `n ≥ n0`
  set x : ℝ := (n : ℝ) with hxdef
  have hn0x : ((n0 : ℕ) : ℝ) ≤ x := by rw [hxdef]; exact Nat.cast_le.mpr hn0
  have hxn0 : 1000 + (((r0 : ℝ) + 2) / η) ^ 2 + (20 * η) ^ 2 ≤ x :=
    (Nat.le_ceil _).trans hn0x
  have hq1 := sq_nonneg (((r0 : ℝ) + 2) / η)
  have hq2 := sq_nonneg (20 * η)
  have hx1000 : 1000 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  set sx := Real.sqrt x with hsxdef
  have hsx : sx * sx = x := Real.mul_self_sqrt hx0.le
  have hsx0 : 0 < sx := Real.sqrt_pos.mpr hx0
  have hsx1 : ((r0 : ℝ) + 2) / η ≤ sx :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have hsx2 : 20 * η ≤ sx := (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have hr0η : (r0 : ℝ) + 2 ≤ η * sx := by
    rw [div_le_iff₀ hη] at hsx1; linarith
  set A := ⌈(n : ℝ) / 100⌉₊ with hAdef
  set hh := ⌊η * sx⌋₊ with hhhdef
  set l := hh + r0 + 2 with hldef
  set y2 := x / (2500 * lb) with hy2def
  set M := 2 * hh + 4 + ⌈y2⌉₊ with hMdef
  set y := x / (5000 * Real.log 2) with hydef
  set K := ⌈y⌉₊ + 1 with hKdef
  have hA : (A : ℝ) ≤ x / 100 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hhh : (hh : ℝ) ≤ η * sx := Nat.floor_le (by positivity)
  have hhh' : η * sx - 1 < hh := Nat.sub_one_lt_floor _
  have hl : (l : ℝ) ≤ 2 * η * sx := by
    simp only [hldef]; push_cast; linarith
  have h2η : 2 * η * sx ≤ 0.1 * x := by
    linarith [mul_le_mul_of_nonneg_right hsx2 hsx0.le, hsx]
  have hy2 : y2 ≤ 0.001 * x := by
    rw [hy2def, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hlb2.le hx0.le]
  have hM : (M : ℝ) ≤ 0.101 * x + 5 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ y2 by positivity)
    simp only [hMdef]; push_cast; linarith
  have hm' : (0.48 : ℝ) * x ≤ m' := (hG 0).mlo
  have hfitM : A + M + A ≤ m' := by
    have h' : ((A + M + A : ℕ) : ℝ) ≤ ((m' : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add]; linarith
    exact Nat.cast_le.mp h'
  have hMn : (M : ℝ) ≤ x := by linarith
  set Lint := m' - 2 * A with hLintdef
  set J := Lint / l with hJdef
  have hl1 : 1 ≤ l := by omega
  have hJl : J * l ≤ Lint := Nat.div_mul_le_self Lint l
  have hfitJ : A + J * l + A ≤ m' := by omega
  have h2A : 2 * A ≤ m' := by omega
  have hLint : (0.4 : ℝ) * x ≤ Lint := by
    have : (Lint : ℝ) = (m' : ℝ) - 2 * A := by
      simp only [hLintdef]; push_cast [Nat.cast_sub h2A]; ring
    rw [this]; linarith
  have hJ : 0.2 * sx / η - 1 ≤ (J : ℝ) := by
    have hlt : Lint < J * l + l := Nat.lt_div_mul_add (by omega)
    have hltR : (Lint : ℝ) < J * l + l := by exact_mod_cast hlt
    have hlpos : (0 : ℝ) < l := by exact_mod_cast hl1
    have h1 : 0.4 * x < 2 * η * sx * (J + 1) := by
      have hJ0 : (0 : ℝ) ≤ J + 1 := by positivity
      linarith [mul_le_mul_of_nonneg_right hl hJ0, hltR, hLint]
    have h2 : 0.2 * sx / η ≤ J + 1 := by
      rw [div_le_iff₀ hη]
      by_contra hcon; push Not at hcon
      linarith [mul_lt_mul_of_pos_left hcon (by positivity : (0 : ℝ) < 2 * sx), h1, hsx]
    linarith
  -- denominators below `U0`
  have hlow : ∀ u ∈ BUset b r0 n, u < b ^ hh → Real.logb b ((u : ℝ) * r0) + 2 ≤ l := by
    intro u hu hlt
    have hu1 : 1 ≤ u := by simp only [BUset, mem_filter, mem_Icc] at hu; omega
    have hu0 : (0 : ℝ) < u := by exact_mod_cast hu1
    have hr0' : (0 : ℝ) < r0 := by exact_mod_cast hr0
    rw [Real.logb_mul hu0.ne' hr0'.ne']
    have h1 : Real.logb b u < hh := by
      rw [Real.logb_lt_iff_lt_rpow hb1 hu0, Real.rpow_natCast]; exact_mod_cast hlt
    have h2 : Real.logb b r0 ≤ r0 := by
      rw [Real.logb_le_iff_le_rpow hb1 hr0', Real.rpow_natCast]
      exact_mod_cast (Nat.lt_pow_self (n := r0) (by omega : 1 < b)).le
    simp only [hldef]; push_cast; linarith
  -- the top of the dyadic ranges
  have hy0 : 0 ≤ y := by positivity
  have hey : Real.exp (x / 5000) = (2 : ℝ) ^ y := by
    rw [Real.rpow_def_of_pos (by norm_num), hydef]; congr 1
    field_simp
  have h2y : (2 : ℝ) ^ (⌈y⌉₊ : ℕ) ≤ 2 * Real.exp (x / 5000) := by
    rw [← Real.rpow_natCast, hey]
    calc (2 : ℝ) ^ ((⌈y⌉₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (y + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.ceil_lt_add_one hy0).le
      _ = 2 * (2 : ℝ) ^ y := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  have hE : ∀ u ∈ BUset b r0 n, (u : ℝ) ≤ Real.exp (x / 5000) := by
    intro u hu
    simp only [BUset, mem_filter, mem_Icc] at hu
    have : (u : ℝ) ≤ ⌊Real.exp ((n : ℝ) / 5000)⌋₊ := by exact_mod_cast hu.1.2
    exact this.trans (Nat.floor_le (Real.exp_pos _).le)
  have hU01 : (1 : ℝ) ≤ ((b ^ hh : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hK2y : 2 * Real.exp (x / 5000) ≤ (2 : ℝ) ^ K := by
    rw [hKdef, pow_succ, hey]
    have : (2 : ℝ) ^ y ≤ (2 : ℝ) ^ (⌈y⌉₊ : ℕ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil y)
    linarith
  have htop : ∀ u ∈ BUset b r0 n, (u : ℝ) < ((b ^ hh : ℕ) : ℝ) * 2 ^ K := by
    intro u hu
    have h1 := hE u hu
    have h2 := Real.exp_pos (x / 5000)
    have h3 : (2 : ℝ) ^ K ≤ ((b ^ hh : ℕ) : ℝ) * 2 ^ K :=
      le_mul_of_one_le_left (by positivity) hU01
    linarith
  have hUm : ∀ k < K, 4 * dyU ((b ^ hh : ℕ) : ℝ) k ^ 2 ≤ (b : ℝ) ^ M := by
    intro k hk
    have hk' : k ≤ ⌈y⌉₊ := by omega
    have h2k : (2 : ℝ) ^ k ≤ 2 * Real.exp (x / 5000) :=
      (pow_le_pow_right₀ (by norm_num) hk').trans h2y
    have hbz : Real.exp (x / 5000) ^ 2 ≤ (b : ℝ) ^ (⌈y2⌉₊ : ℕ) := by
      rw [← Real.exp_nat_mul]
      have : Real.exp ((2 : ℕ) * (x / 5000)) = (b : ℝ) ^ y2 := by
        rw [Real.rpow_def_of_pos hb0, hy2def]; congr 1; push_cast; field_simp; ring
      rw [this, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hb1.le (Nat.le_ceil y2)
    have hb4 : (16 : ℝ) ≤ (b : ℝ) ^ 4 := by
      have : (2 : ℝ) ≤ b := by exact_mod_cast hb
      have := pow_le_pow_left₀ (by norm_num) this 4
      norm_num at this ⊢; linarith
    have hE0 := Real.exp_pos (x / 5000)
    unfold dyU
    rw [hMdef, pow_add, pow_add, pow_mul]
    push_cast
    have hbh : (0 : ℝ) ≤ (b : ℝ) ^ hh := by positivity
    have e1 : ((b : ℝ) ^ 2) ^ hh = ((b : ℝ) ^ hh) ^ 2 := by ring
    rw [e1]
    have h2k0 : (0 : ℝ) ≤ 2 ^ k := by positivity
    have hsq : ((2 : ℝ) ^ k) ^ 2 ≤ 4 * Real.exp (x / 5000) ^ 2 := by
      calc ((2 : ℝ) ^ k) ^ 2 ≤ (2 * Real.exp (x / 5000)) ^ 2 := pow_le_pow_left₀ h2k0 h2k 2
        _ = 4 * Real.exp (x / 5000) ^ 2 := by ring
    have hP : (0 : ℝ) ≤ ((b : ℝ) ^ hh) ^ 2 := by positivity
    calc 4 * ((b : ℝ) ^ hh * 2 ^ k) ^ 2 = 4 * ((b : ℝ) ^ hh) ^ 2 * ((2 : ℝ) ^ k) ^ 2 := by ring
      _ ≤ 4 * ((b : ℝ) ^ hh) ^ 2 * (4 * Real.exp (x / 5000) ^ 2) := by gcongr
      _ = ((b : ℝ) ^ hh) ^ 2 * 16 * Real.exp (x / 5000) ^ 2 := by ring
      _ ≤ ((b : ℝ) ^ hh) ^ 2 * (b : ℝ) ^ 4 * (b : ℝ) ^ (⌈y2⌉₊ : ℕ) := by gcongr
  have hcore := core_bound hb hG hS (h := hh) (l := l) (J := J) (M := M) (K := K) hl1 hlow
    hfitJ hfitM htop hUm
  refine hcore.trans ?_
  -- term 1
  have h04 : x ^ (0.4 : ℝ) ≤ x ^ (0.45 : ℝ) := rpow_le_rpow_exp (by linarith) (by norm_num)
  have h45 : 1 ≤ x ^ (0.45 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hT1 : ((b ^ hh : ℕ) : ℝ) ^ 4 * Real.exp (-(cb b) * ((J : ℝ) - (3 * (n : ℝ) ^ (0.4 : ℝ) + 4)))
      ≤ Real.exp K1 * Real.exp (-(a / 2) * Real.sqrt n) := by
    rw [natpow_eq_exp (by omega), ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hK1x := hK1 x (by linarith)
    set P := cbb * sx / η with hPdef
    have e1 : 4 * η * lb * sx = 0.125 * P := by
      have h0 : 0.125 * (cbb * sx / η) = (0.125 * cbb) * sx / η := by ring
      rw [hPdef, h0, ← hηlb]; field_simp
    have e2 : cbb * (0.2 * sx / η) = 0.2 * P := by rw [hPdef]; ring
    have e3 : a1 * sx = 0.075 * P := by rw [ha1def, hPdef]; ring
    have i1 : ((4 : ℕ) : ℝ) * (hh * lb) ≤ 4 * η * lb * sx := by
      push_cast; linarith [mul_le_mul_of_nonneg_right hhh hlb.le]
    have i2 : -cbb * ((J : ℝ) - (3 * x ^ (0.4 : ℝ) + 4)) ≤
        -(cbb * (0.2 * sx / η)) + cbb + cbb * (3 * x ^ (0.4 : ℝ) + 4) := by
      linarith [mul_le_mul_of_nonneg_left hJ hcb.le]
    have i3 : cbb + cbb * (3 * x ^ (0.4 : ℝ) + 4) ≤ 8 * cbb * x ^ (0.45 : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left h04 hcb.le, mul_le_mul_of_nonneg_left h45 hcb.le]
    have i4 : a * sx ≤ a1 * sx := mul_le_mul_of_nonneg_right haa1 hsx0.le
    simp only [← hxdef, ← hsxdef, ← hcbdef, ← hlbdef]
    rw [← hsxdef] at hK1x
    have i5 : 4 * η * lb * sx - cbb * (0.2 * sx / η) + a * sx ≤ 0 := by
      rw [e1, e2]; linarith
    refine le_trans (add_le_add i1 i2) ?_
    linarith
  -- term 2
  have hT2 : (K : ℝ) * (Cdiv ^ 2 / ((b ^ hh : ℕ) : ℝ) ^ (0.4 : ℝ) *
      (8 * ((b : ℝ) * (3 + (M : ℝ) * Real.log b)) ^ (4 * (n : ℝ) ^ (0.4 : ℝ) + 5))) ≤
      8 * Cdiv ^ 2 * Real.exp (0.4 * lb + K2) * Real.exp (-(a / 2) * Real.sqrt n) := by
    have hKx : (K : ℝ) ≤ x + 2 := by
      have hc := Nat.ceil_lt_add_one hy0
      have hl2 : (1 : ℝ) ≤ 5000 * Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have : y ≤ x := by
        rw [hydef, div_le_iff₀ (by positivity)]
        linarith [mul_le_mul_of_nonneg_left hl2 hx0.le]
      simp only [hKdef]; push_cast; linarith
    have hU : Cdiv ^ 2 / ((b ^ hh : ℕ) : ℝ) ^ (0.4 : ℝ) ≤
        Cdiv ^ 2 * Real.exp (0.4 * lb - a2 * sx) := by
      rw [natpow_eq_exp (by omega), ← Real.exp_mul, div_eq_mul_inv, ← Real.exp_neg]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      rw [ha2def]; linarith [mul_le_mul_of_nonneg_right hhh'.le hlb.le]
    set e := 4 * (n : ℝ) ^ (0.4 : ℝ) + 5 with hedef
    have he0 : 0 ≤ e := by positivity
    have hbaseM : ((b : ℝ) * (3 + (M : ℝ) * Real.log b)) ^ e ≤
        ((b : ℝ) * (3 + x * Real.log b)) ^ e := by
      apply Real.rpow_le_rpow (by positivity) _ he0
      have : (M : ℝ) * lb ≤ x * lb := mul_le_mul_of_nonneg_right hMn hlb.le
      exact mul_le_mul_of_nonneg_left (by linarith) hb0.le
    have hg := hgrow x (by linarith)
    have hK2x := hK2 x (by linarith)
    have hgx : (x + 2) * ((b : ℝ) * (3 + x * Real.log b)) ^ e ≤ Real.exp (a / 2 * sx + K2) :=
      hg.trans (Real.exp_le_exp.mpr (by linarith))
    have hpos1 : 0 ≤ ((b : ℝ) * (3 + (M : ℝ) * Real.log b)) ^ e := by positivity
    have hC0 : 0 ≤ Cdiv ^ 2 * Real.exp (0.4 * lb - a2 * sx) := by positivity
    calc (K : ℝ) * (Cdiv ^ 2 / ((b ^ hh : ℕ) : ℝ) ^ (0.4 : ℝ) *
          (8 * ((b : ℝ) * (3 + (M : ℝ) * Real.log b)) ^ e))
        ≤ (x + 2) * (Cdiv ^ 2 * Real.exp (0.4 * lb - a2 * sx) *
          (8 * ((b : ℝ) * (3 + x * Real.log b)) ^ e)) := by
          gcongr
      _ = 8 * Cdiv ^ 2 * Real.exp (0.4 * lb - a2 * sx) *
          ((x + 2) * ((b : ℝ) * (3 + x * Real.log b)) ^ e) := by ring
      _ ≤ 8 * Cdiv ^ 2 * Real.exp (0.4 * lb - a2 * sx) * Real.exp (a / 2 * sx + K2) := by
          gcongr
      _ = 8 * Cdiv ^ 2 * Real.exp (0.4 * lb + K2 + (a / 2 - a2) * sx) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ 8 * Cdiv ^ 2 * Real.exp (0.4 * lb + K2) * Real.exp (-(a / 2) * Real.sqrt n) := by
          rw [mul_assoc (8 * Cdiv ^ 2), ← Real.exp_add]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          have : a * sx ≤ a2 * sx := mul_le_mul_of_nonneg_right haa2 hsx0.le
          simp only [← hxdef, ← hsxdef]
          linarith
  have hsum := add_le_add hT1 hT2
  have hKs' : 0 ≤ Ksm * Real.exp (-(a / 2) * Real.sqrt n) := mul_nonneg hKs hexp0.le
  calc _ ≤ Real.exp K1 * Real.exp (-(a / 2) * Real.sqrt n) +
        8 * Cdiv ^ 2 * Real.exp (0.4 * lb + K2) * Real.exp (-(a / 2) * Real.sqrt n) := hsum
    _ = Kmain * Real.exp (-(a / 2) * Real.sqrt n) := by rw [hKmain]; ring
    _ ≤ (Kmain + Ksm) * Real.exp (-(a / 2) * Real.sqrt n) := by linarith

end D1220.EB
