-- Duet C2 copy of Duet B's file (origin/duetB/lean-h4-2026-12-17, 139b68a0), fix.patch applied;
-- namespace renamed `H4P.HL.L2` → `H4P.HL.C2.L2`. No other change.
-- UNCOMPILED (no toolchain), Duet B r5
import Mathlib

/-!
# `H4P.HL.L2b`: sub-node L2b of `BLUEPRINT.md` (an interval of length `ℓ`, `ℓQ² ≤ 1/4`, meets at
most 6 Dirichlet arcs of level `Q`)

**UNCOMPILED.** No Lean toolchain here; never compiled. Every place where a compile may fail is
listed in `HL/CHECKLIST.md` (tag `L2b-*`). Duet B, round 5, 17 Dec 2026.

Proof (pen-and-paper in `RESULT.md` r3, checked numerically for `Q ≤ 40` by `arcs_count.py`).
Write `u = 1/Q`, `r = 1/q`, `c = t + ℓ/2`, `v(a,q) = a/q`. Then
* (`near_center`) every meeting arc has `|c - a/q| ≤ r u + ℓ/2`;
* (`sep_val`) two distinct reduced fractions satisfy `|a/q - a'/q'| ≥ r r'`;
* (`ell_le`) `ℓ ≤ u²/4`, and `u ≤ r` since `q ≤ Q`.
Four values `v₁ < v₂ < v₃ < v₄ ≤ c` are impossible (`no_four_left`): the pair `(v₁, v₂)` forces
`r₂ ≤ 9u/8`, so `c - v₂ ≤ 5u²/4`, while `c - v₂ ≥ (v₃ - v₂) + (v₄ - v₃) ≥ 2u²` (`core_contra`).
Symmetrically on the right of `c` (`no_four_right`). So at most `3 + 3` values, and the map
`(a, q) ↦ a/q` is injective on reduced pairs (`val_injOn`).
-/

open Set

namespace H4P.HL.C2.L2

/-- The Dirichlet arcs of level `Q` that meet `[t, t + ℓ]`, as reduced pairs `(a, q)`. -/
def arcsMeeting (Q t ℓ : ℝ) : Set (ℤ × ℕ) :=
  {p | 1 ≤ p.2 ∧ (p.2 : ℝ) ≤ Q ∧ Int.gcd p.1 p.2 = 1 ∧
    ∃ x ∈ Icc t (t + ℓ), |x - (p.1 : ℝ) / (p.2 : ℝ)| ≤ 1 / ((p.2 : ℝ) * Q)}

/-- The value `a/q` of a pair. -/
noncomputable def val (p : ℤ × ℕ) : ℝ := (p.1 : ℝ) / (p.2 : ℝ)

/-- Distinct fractions with denominators `q, q' ≥ 1` are `≥ 1/(qq')` apart. -/
theorem sep_of_ne {a a' : ℤ} {q q' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hne : (a : ℝ) / q ≠ (a' : ℝ) / q') :
    (1 / (q : ℝ)) * (1 / (q' : ℝ)) ≤ |(a : ℝ) / q - (a' : ℝ) / q'| := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0' : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hm0 : (a * q' - a' * q : ℤ) ≠ 0 := by
    intro h
    apply hne
    rw [div_eq_div_iff hq0.ne' hq0'.ne']
    have h' := congrArg (fun z : ℤ => (z : ℝ)) h
    push_cast at h'
    linarith
  have key : (a : ℝ) / q - (a' : ℝ) / q' =
      ((a * q' - a' * q : ℤ) : ℝ) * ((1 / (q : ℝ)) * (1 / (q' : ℝ))) := by
    push_cast
    field_simp [hq0.ne', hq0'.ne'] <;> ring
  have h1 : (1 : ℝ) ≤ |((a * q' - a' * q : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm0
  have hpos : (0 : ℝ) < (1 / (q : ℝ)) * (1 / (q' : ℝ)) :=
    mul_pos (one_div_pos.mpr hq0) (one_div_pos.mpr hq0')
  rw [key, abs_mul, abs_of_pos hpos]
  calc (1 / (q : ℝ)) * (1 / (q' : ℝ)) = 1 * ((1 / (q : ℝ)) * (1 / (q' : ℝ))) := (one_mul _).symm
    _ ≤ |((a * q' - a' * q : ℤ) : ℝ)| * ((1 / (q : ℝ)) * (1 / (q' : ℝ))) :=
        mul_le_mul_of_nonneg_right h1 hpos.le

/-- `sep_of_ne` in terms of `val`, for `val p < val p'`. -/
theorem sep_val {p p' : ℤ × ℕ} (hq : 1 ≤ p.2) (hq' : 1 ≤ p'.2) (hlt : val p < val p') :
    (1 / (p.2 : ℝ)) * (1 / (p'.2 : ℝ)) ≤ val p' - val p := by
  have h := sep_of_ne (a := p'.1) (a' := p.1) hq' hq (ne_of_gt hlt)
  have hpos : (0 : ℝ) < (p'.1 : ℝ) / (p'.2 : ℝ) - (p.1 : ℝ) / (p.2 : ℝ) := sub_pos.mpr hlt
  rw [abs_of_pos hpos] at h
  unfold val
  linarith [mul_comm (1 / (p.2 : ℝ)) (1 / (p'.2 : ℝ))]

/-- A meeting arc's centre is within `1/(qQ) + ℓ/2` of the centre `c = t + ℓ/2` of `J`. -/
theorem near_center {Q t ℓ : ℝ} {p : ℤ × ℕ} (hp : p ∈ arcsMeeting Q t ℓ) :
    |(t + ℓ / 2) - val p| ≤ (1 / (p.2 : ℝ)) * (1 / Q) + ℓ / 2 := by
  obtain ⟨-, -, -, x, hx, hxp⟩ := hp
  have hc : |(t + ℓ / 2) - x| ≤ ℓ / 2 := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have e : 1 / ((p.2 : ℝ) * Q) = (1 / (p.2 : ℝ)) * (1 / Q) := (one_div_mul_one_div _ _).symm
  have hxp' : |x - val p| ≤ (1 / (p.2 : ℝ)) * (1 / Q) := by
    unfold val; rw [← e]; exact hxp
  calc |(t + ℓ / 2) - val p| ≤ |(t + ℓ / 2) - x| + |x - val p| := abs_sub_le _ _ _
    _ ≤ ℓ / 2 + (1 / (p.2 : ℝ)) * (1 / Q) := add_le_add hc hxp'
    _ = (1 / (p.2 : ℝ)) * (1 / Q) + ℓ / 2 := by ring

/-- `u ≤ 1/q` for `1 ≤ q ≤ Q`, `u = 1/Q`. -/
theorem u_le_r {Q : ℝ} {q : ℕ} (hq : 1 ≤ q) (hqQ : (q : ℝ) ≤ Q) : 1 / Q ≤ 1 / (q : ℝ) :=
  one_div_le_one_div_of_le (by exact_mod_cast hq) hqQ

/-- `ℓ ≤ u²/4` from `ℓ Q² ≤ 1/4`. -/
theorem ell_le {Q ℓ : ℝ} (hQ : 1 ≤ Q) (hsmall : ℓ * Q ^ 2 ≤ 1 / 4) :
    ℓ ≤ (1 / Q) * (1 / Q) / 4 := by
  have hQ0 : (0 : ℝ) < Q := by linarith
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), one_div_mul_one_div, ← sq,
    le_div_iff₀ (pow_pos hQ0 2)]
  linarith

/-- The arithmetic core of `no_four_left`/`no_four_right`. -/
theorem core_contra {u ℓ ro rm rx ry : ℝ} (hu0 : 0 < u) (hℓu : ℓ ≤ u * u / 4)
    (hro : u ≤ ro) (hrm : u ≤ rm) (hrx : u ≤ rx) (hry : u ≤ ry)
    (hA : ro * rm ≤ ro * u + ℓ / 2) (hB : rm * rx + rx * ry ≤ rm * u + ℓ / 2) : False := by
  have h1 : u * u ≤ ro * u := mul_le_mul_of_nonneg_right hro hu0.le
  have h2 : ro * rm ≤ ro * (9 / 8 * u) := by linarith
  have h3 : rm ≤ 9 / 8 * u := le_of_mul_le_mul_left h2 (lt_of_lt_of_le hu0 hro)
  have h4 : rm * u ≤ (9 / 8 * u) * u := mul_le_mul_of_nonneg_right h3 hu0.le
  have h5 : u * u ≤ rm * rx := mul_le_mul hrm hrx hu0.le (le_trans hu0.le hrm)
  have h6 : u * u ≤ rx * ry := mul_le_mul hrx hry hu0.le (le_trans hu0.le hrx)
  have h7 : 0 < u * u := mul_pos hu0 hu0
  linarith

/-- No four meeting arcs have values `v₁ < v₂ < v₃ < v₄ ≤ c`. -/
theorem no_four_left {Q t ℓ : ℝ} (hQ : 1 ≤ Q) (hsmall : ℓ * Q ^ 2 ≤ 1 / 4)
    {p₁ p₂ p₃ p₄ : ℤ × ℕ} (h₁ : p₁ ∈ arcsMeeting Q t ℓ) (h₂ : p₂ ∈ arcsMeeting Q t ℓ)
    (h₃ : p₃ ∈ arcsMeeting Q t ℓ) (h₄ : p₄ ∈ arcsMeeting Q t ℓ)
    (h12 : val p₁ < val p₂) (h23 : val p₂ < val p₃) (h34 : val p₃ < val p₄)
    (h4c : val p₄ ≤ t + ℓ / 2) : False := by
  have hu0 : (0 : ℝ) < 1 / Q := one_div_pos.mpr (by linarith)
  have hs12 := sep_val h₁.1 h₂.1 h12
  have hs23 := sep_val h₂.1 h₃.1 h23
  have hs34 := sep_val h₃.1 h₄.1 h34
  have hn1 := near_center h₁
  have hn2 := near_center h₂
  have ha1 := le_abs_self ((t + ℓ / 2) - val p₁)
  have ha2 := le_abs_self ((t + ℓ / 2) - val p₂)
  exact core_contra hu0 (ell_le hQ hsmall)
    (u_le_r h₁.1 h₁.2.1) (u_le_r h₂.1 h₂.2.1) (u_le_r h₃.1 h₃.2.1) (u_le_r h₄.1 h₄.2.1)
    (by linarith) (by linarith)

/-- No four meeting arcs have values `c < v₁ < v₂ < v₃ < v₄`. -/
theorem no_four_right {Q t ℓ : ℝ} (hQ : 1 ≤ Q) (hsmall : ℓ * Q ^ 2 ≤ 1 / 4)
    {p₁ p₂ p₃ p₄ : ℤ × ℕ} (h₁ : p₁ ∈ arcsMeeting Q t ℓ) (h₂ : p₂ ∈ arcsMeeting Q t ℓ)
    (h₃ : p₃ ∈ arcsMeeting Q t ℓ) (h₄ : p₄ ∈ arcsMeeting Q t ℓ)
    (h12 : val p₁ < val p₂) (h23 : val p₂ < val p₃) (h34 : val p₃ < val p₄)
    (hc1 : t + ℓ / 2 < val p₁) : False := by
  have hu0 : (0 : ℝ) < 1 / Q := one_div_pos.mpr (by linarith)
  have hs12 := sep_val h₁.1 h₂.1 h12
  have hs23 := sep_val h₂.1 h₃.1 h23
  have hs34 := sep_val h₃.1 h₄.1 h34
  have hn3 := near_center h₃
  have hn4 := near_center h₄
  have ha3 := neg_le_abs ((t + ℓ / 2) - val p₃)
  have ha4 := neg_le_abs ((t + ℓ / 2) - val p₄)
  -- outer pair `(p₄, p₃)`, middle `p₃`, gaps through `p₂, p₁`
  exact core_contra (ro := 1 / (p₄.2 : ℝ)) (rm := 1 / (p₃.2 : ℝ)) (rx := 1 / (p₂.2 : ℝ))
    (ry := 1 / (p₁.2 : ℝ)) hu0 (ell_le hQ hsmall)
    (u_le_r h₄.1 h₄.2.1) (u_le_r h₃.1 h₃.2.1) (u_le_r h₂.1 h₂.2.1) (u_le_r h₁.1 h₁.2.1)
    (by linarith) (by linarith)

/-- `(a, q) ↦ a/q` is injective on reduced pairs. -/
theorem val_injOn (Q t ℓ : ℝ) : InjOn val (arcsMeeting Q t ℓ) := by
  rintro ⟨a, q⟩ ⟨hq, -, hg, -⟩ ⟨a', q'⟩ ⟨hq', -, hg', -⟩ h
  simp only [val] at h
  try dsimp only at hq hg hq' hg'
  have hq0 : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hq0' : (0 : ℤ) < (q' : ℤ) := by exact_mod_cast hq'
  have hc : Nat.Coprime a.natAbs (q : ℤ).natAbs := by
    first
    | exact hg
    | (rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_eq_natAbs]; exact hg)   -- CHECK NAME
  have hc' : Nat.Coprime a'.natAbs (q' : ℤ).natAbs := by
    first
    | exact hg'
    | (rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_eq_natAbs]; exact hg')
  have hrat : ((a : ℚ) / ((q : ℤ) : ℚ)) = ((a' : ℚ) / ((q' : ℤ) : ℚ)) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact h
  -- CHECK NAME: `Rat.num_div_eq_of_coprime`, `Rat.den_div_eq_of_coprime`
  have hnum := Rat.num_div_eq_of_coprime hq0 hc
  have hnum' := Rat.num_div_eq_of_coprime hq0' hc'
  have hden := Rat.den_div_eq_of_coprime hq0 hc
  have hden' := Rat.den_div_eq_of_coprime hq0' hc'
  rw [hrat] at hnum hden
  have ha : a = a' := hnum.symm.trans hnum'
  have hqq : (q : ℤ) = (q' : ℤ) := hden.symm.trans hden'
  have hqq' : q = q' := by exact_mod_cast hqq
  rw [ha, hqq']

/-- The set of meeting arcs is finite. -/
theorem arcsMeeting_finite (Q t ℓ : ℝ) (hQ : 1 ≤ Q) (hℓ : 0 ≤ ℓ) :
    (arcsMeeting Q t ℓ).Finite := by
  apply Set.Finite.subset
    ((Finset.Icc (-(⌈Q * (|t| + ℓ + 1)⌉₊ : ℤ)) (⌈Q * (|t| + ℓ + 1)⌉₊ : ℤ) ×ˢ
      Finset.Icc 1 ⌊Q⌋₊ : Finset (ℤ × ℕ)).finite_toSet)
  rintro ⟨a, q⟩ ⟨hq, hqQ, -, x, hx, hxp⟩
  try dsimp only at hq hqQ hxp
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hx' : |x| ≤ |t| + ℓ :=
    abs_le.mpr ⟨by linarith [neg_abs_le t, hx.1], by linarith [le_abs_self t, hx.2]⟩
  have hqQ1 : 1 / ((q : ℝ) * Q) ≤ 1 := by
    rw [div_le_one (mul_pos hq0 hQ0)]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hq) hQ
  have h1 : |(a : ℝ) / q| ≤ |t| + ℓ + 1 := by
    have h0 := abs_sub_le ((a : ℝ) / q) x 0
    simp only [sub_zero] at h0
    rw [abs_sub_comm ((a : ℝ) / q) x] at h0
    linarith
  have h2 : |(a : ℝ)| = |(a : ℝ) / q| * q := by
    rw [abs_div, abs_of_pos hq0, div_mul_cancel₀ _ hq0.ne']
  have h3 : |(a : ℝ)| ≤ Q * (|t| + ℓ + 1) := by
    rw [h2, mul_comm Q]
    exact mul_le_mul h1 hqQ hq0.le (by linarith [abs_nonneg t])
  have h4 : ((|a| : ℤ) : ℝ) ≤ (((⌈Q * (|t| + ℓ + 1)⌉₊ : ℕ) : ℤ) : ℝ) := by
    rw [Int.cast_abs, Int.cast_natCast]
    exact h3.trans (Nat.le_ceil _)
  have h5 : |a| ≤ ((⌈Q * (|t| + ℓ + 1)⌉₊ : ℕ) : ℤ) := by exact_mod_cast h4
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc]
  exact ⟨abs_le.mp h5, hq, Nat.le_floor hqQ⟩

/-- A finite set of reals with no strictly increasing 4-chain has at most 3 elements. -/
theorem ncard_le_three_of_no_chain {T : Set ℝ} (hT : T.Finite)
    (h : ∀ x₁ ∈ T, ∀ x₂ ∈ T, ∀ x₃ ∈ T, ∀ x₄ ∈ T, x₁ < x₂ → x₂ < x₃ → x₃ < x₄ → False) :
    T.ncard ≤ 3 := by
  by_contra hc
  push_neg at hc
  have hF : T.ncard = hT.toFinset.card := Set.ncard_eq_toFinset_card T hT
  have h4 : 4 ≤ hT.toFinset.card := by omega
  have mem : ∀ i : Fin hT.toFinset.card, hT.toFinset.orderEmbOfFin rfl i ∈ T := fun i =>
    hT.mem_toFinset.mp (hT.toFinset.orderEmbOfFin_mem rfl i)
  have lt : ∀ i j : Fin hT.toFinset.card, i < j →
      hT.toFinset.orderEmbOfFin rfl i < hT.toFinset.orderEmbOfFin rfl j := fun i j hij =>
    (hT.toFinset.orderEmbOfFin rfl).strictMono hij
  exact h _ (mem ⟨0, by omega⟩) _ (mem ⟨1, by omega⟩) _ (mem ⟨2, by omega⟩) _ (mem ⟨3, by omega⟩)
    (lt _ _ (Fin.mk_lt_mk.mpr (by norm_num))) (lt _ _ (Fin.mk_lt_mk.mpr (by norm_num)))
    (lt _ _ (Fin.mk_lt_mk.mpr (by norm_num)))

/-- **Sub-node L2b.** If `ℓ Q² ≤ 1/4`, at most 6 Dirichlet arcs of level `Q` meet an interval of
length `ℓ`. UNCOMPILED. -/
theorem arcsMeeting_finite_card_le (Q t ℓ : ℝ) (hQ : 1 ≤ Q) (hℓ : 0 ≤ ℓ)
    (hsmall : ℓ * Q ^ 2 ≤ 1 / 4) :
    (arcsMeeting Q t ℓ).Finite ∧ (arcsMeeting Q t ℓ).ncard ≤ 6 := by
  have hfin := arcsMeeting_finite Q t ℓ hQ hℓ
  refine ⟨hfin, ?_⟩
  have hTfin : (val '' arcsMeeting Q t ℓ).Finite := hfin.image val
  rw [← (val_injOn Q t ℓ).ncard_image]
  have hsplit : val '' arcsMeeting Q t ℓ ⊆
      (val '' arcsMeeting Q t ℓ ∩ Iic (t + ℓ / 2)) ∪ (val '' arcsMeeting Q t ℓ ∩ Ioi (t + ℓ / 2)) := by
    intro v hv
    by_cases h : v ≤ t + ℓ / 2
    · exact Or.inl ⟨hv, h⟩
    · exact Or.inr ⟨hv, not_le.mp h⟩
  have hL : (val '' arcsMeeting Q t ℓ ∩ Iic (t + ℓ / 2)).ncard ≤ 3 := by
    apply ncard_le_three_of_no_chain (hTfin.inter_of_left _)
    rintro x₁ ⟨⟨p₁, h₁, rfl⟩, -⟩ x₂ ⟨⟨p₂, h₂, rfl⟩, -⟩ x₃ ⟨⟨p₃, h₃, rfl⟩, -⟩
      x₄ ⟨⟨p₄, h₄, rfl⟩, h4c⟩ h12 h23 h34
    exact no_four_left hQ hsmall h₁ h₂ h₃ h₄ h12 h23 h34 h4c
  have hR : (val '' arcsMeeting Q t ℓ ∩ Ioi (t + ℓ / 2)).ncard ≤ 3 := by
    apply ncard_le_three_of_no_chain (hTfin.inter_of_left _)
    rintro x₁ ⟨⟨p₁, h₁, rfl⟩, hc1⟩ x₂ ⟨⟨p₂, h₂, rfl⟩, -⟩ x₃ ⟨⟨p₃, h₃, rfl⟩, -⟩
      x₄ ⟨⟨p₄, h₄, rfl⟩, -⟩ h12 h23 h34
    exact no_four_right hQ hsmall h₁ h₂ h₃ h₄ h12 h23 h34 hc1
  calc (val '' arcsMeeting Q t ℓ).ncard
      ≤ ((val '' arcsMeeting Q t ℓ ∩ Iic (t + ℓ / 2)) ∪
          (val '' arcsMeeting Q t ℓ ∩ Ioi (t + ℓ / 2))).ncard :=
        Set.ncard_le_ncard hsplit ((hTfin.inter_of_left _).union (hTfin.inter_of_left _))
    _ ≤ (val '' arcsMeeting Q t ℓ ∩ Iic (t + ℓ / 2)).ncard +
          (val '' arcsMeeting Q t ℓ ∩ Ioi (t + ℓ / 2)).ncard := Set.ncard_union_le _ _
    _ ≤ 6 := by omega

end H4P.HL.C2.L2
