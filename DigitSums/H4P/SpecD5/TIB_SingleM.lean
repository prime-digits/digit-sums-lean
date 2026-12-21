import DigitSums.H4P.SpecD5.TIB_Nodes

/-!
# H4P.SpecD5.TIB_SingleM — first step of `eq:appJ-single-m` (App. L, l.1592–1596)

`Am_gallagher`: the local `L²` integral of `A_m^w` is bounded by `4/(mH²)` times the `ℓ²` norm of
the length-`H` window sums of `n ↦ w(n) g(P(mn)) 1_{X<mn≤2X}`, over the integer windows
`x ∈ [⌊X/m⌋ + 1 - H, ⌊2X/m⌋ + 1)`. (Paper: the display at l.1594, with `4` for `π²/9`.)
What remains for `SingleMNode` is the interior/boundary split and `thm:short-typeI` at scale `X/m`.
-/

open Finset MeasureTheory

namespace H4P.SpecD5.TIB

open H4P.SpecHL H4P.SpecD5

/-- `hypN X m` as a `Finset ℤ`. -/
noncomputable def hypZ (X : ℝ) (m : ℕ) : Finset ℤ := (hypN X m).map Nat.castEmbedding

/-- The coefficients `z_w(n) = w(n) g(P(mn))` on `ℤ`. -/
noncomputable def zw (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ) (m : ℕ) (w : ℕ → ℂ) (n : ℤ) : ℂ :=
  w n.toNat * gDig b γ (quadZ a₂ a₁ a₀ ((m : ℤ) * n))

lemma Am_eq (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ) (X : ℝ) (m : ℕ) (w : ℕ → ℂ) (α : ℝ) :
    Am b γ a₂ a₁ a₀ X m w α =
      ∑ n ∈ hypZ X m, zw b γ a₂ a₁ a₀ m w n * e (α * ((m : ℝ) * n)) := by
  unfold Am hypZ zw
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  simp only [Nat.castEmbedding_apply, Int.toNat_natCast]
  push_cast; ring_nf

lemma mem_hypZ {X : ℝ} {m : ℕ} (hm : 1 ≤ m) {n : ℤ} (hn : n ∈ hypZ X m) :
    X / m < (n : ℝ) ∧ (n : ℝ) ≤ 2 * X / m := by
  unfold hypZ at hn
  rw [Finset.mem_map] at hn
  obtain ⟨k, hk, rfl⟩ := hn
  unfold hypN at hk
  have hk2 := (Finset.mem_filter.1 hk).2
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [Nat.castEmbedding_apply, Int.cast_natCast]
  constructor
  · rw [div_lt_iff₀ hm0]; linarith [hk2.1]
  · rw [le_div_iff₀ hm0]; linarith [hk2.2]

/-- **Gallagher step for `A_m^w`** (l.1592–1596). -/
theorem Am_gallagher (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ) (X : ℝ) (m H : ℕ) (w : ℕ → ℂ)
    (hm : 1 ≤ m) (hH : 1 ≤ H) (V θ : ℝ) (hV : 3 * (m : ℝ) * H ≤ V) :
    ∫ α in Set.Icc (θ - 1 / (2 * V)) (θ + 1 / (2 * V)), ‖Am b γ a₂ a₁ a₀ X m w α‖ ^ 2
      ≤ 4 / ((m : ℝ) * (H : ℝ) ^ 2) *
          ∑ x ∈ Finset.Ico (⌊X / m⌋ + 1 - H) (⌊2 * X / m⌋ + 1),
            ‖∑ h ∈ range H, zt (hypZ X m) (zw b γ a₂ a₁ a₀ m w) (x + h) * e ((θ * m) * h)‖ ^ 2 := by
  simp_rw [Am_eq]
  apply gallagher _ _ _ m H hm hH V θ hV
  intro n hn h hh
  obtain ⟨h1, h2⟩ := mem_hypZ hm hn
  have hlo : ⌊X / m⌋ < n := Int.floor_lt.2 h1
  have hhi : n ≤ ⌊2 * X / m⌋ := Int.le_floor.2 h2
  have hhH : (h : ℤ) < H := by exact_mod_cast hh
  rw [Finset.mem_Ico]
  constructor <;> omega

lemma mem_hypZ_of {X : ℝ} (hX : 0 ≤ X) {m : ℕ} (hm : 1 ≤ m) {n : ℤ}
    (h1 : ⌊X / m⌋ < n) (h2 : n ≤ ⌊2 * X / m⌋) : n ∈ hypZ X m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hfl0 : 0 ≤ ⌊X / m⌋ := Int.floor_nonneg.2 (by positivity)
  have hn0 : 0 ≤ n := by omega
  have r1 : X / m < (n : ℝ) := Int.floor_lt.1 h1
  have r2 : (n : ℝ) ≤ 2 * X / m := Int.le_floor.1 h2
  have hcast : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn0]
  unfold hypZ hypN
  rw [Finset.mem_map]
  refine ⟨n.toNat, ?_, by simp [Int.toNat_of_nonneg hn0]⟩
  rw [Finset.mem_filter, Finset.mem_range]
  have q1 : X < (m : ℝ) * n := by rw [div_lt_iff₀ hm0] at r1; linarith
  have q2 : (m : ℝ) * n ≤ 2 * X := by rw [le_div_iff₀ hm0] at r2; linarith
  have q3 : (n : ℝ) ≤ 2 * X := by
    have : (n : ℝ) ≤ (m : ℝ) * n := by
      have : (0 : ℝ) ≤ n := by exact_mod_cast hn0
      nlinarith [(by exact_mod_cast hm : (1 : ℝ) ≤ m)]
    linarith
  refine ⟨?_, by rw [hcast]; exact q1, by rw [hcast]; exact q2⟩
  have : n.toNat ≤ ⌊2 * X⌋₊ := Nat.le_floor (by rw [hcast]; exact q3)
  omega

lemma zw_one_eq (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ) (m : ℕ) (y : ℤ) :
    zw b γ a₂ a₁ a₀ m (fun _ => 1) y = gDig b γ (quadZ (a₂ * m ^ 2) (a₁ * m) a₀ y) := by
  unfold zw; rw [one_mul]; unfold quadZ; congr 2; ring

/-- On an interior window (`[x, x+H) ⊂ (X/m, 2X/m]`) the truncation is invisible and the window
sum is the short Type I sum of `Q_m(y) = (a₂m²)y² + (a₁m)y + a₀` (l.1598). -/
lemma interior_window (b : ℕ) (γ : ℝ) (a₂ a₁ a₀ : ℤ) (X : ℝ) (hX : 0 ≤ X) (m H : ℕ) (hm : 1 ≤ m)
    (θ : ℝ) (x : ℤ) (hx1 : ⌊X / m⌋ < x) (hx2 : x + H ≤ ⌊2 * X / m⌋ + 1) :
    ∑ h ∈ range H, zt (hypZ X m) (zw b γ a₂ a₁ a₀ m (fun _ => 1)) (x + h) * e ((θ * m) * h) =
      ∑ h ∈ range H, gDig b γ (quadZ (a₂ * m ^ 2) (a₁ * m) a₀ (x + h)) * e ((θ * m) * h) := by
  refine Finset.sum_congr rfl (fun h hh => ?_)
  have hhH : (h : ℤ) < H := by exact_mod_cast Finset.mem_range.1 hh
  have hmem : x + h ∈ hypZ X m := mem_hypZ_of hX hm (by omega) (by omega)
  unfold zt; rw [if_pos hmem, zw_one_eq]

end H4P.SpecD5.TIB
