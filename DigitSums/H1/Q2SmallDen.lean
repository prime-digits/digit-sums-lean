import Mathlib
import DigitSums.H1.Defs
import DigitSums.H1.TernaryCoreSum
import DigitSums.H1.TernaryCore
import DigitSums.H1.PeriodCount

/-!
# (Q2), step 3: frequencies with small denominators

Source: `/tmp/final/P1.tex` (final text of Paper 1), proof of (Q2) in `thm:quarter`, ll. 2290–2294:
"Separate `T` of denominator `r < K/(20X)` before enlarging the square. Only exact `t = -T` can
occur there since `qt` is integral. Each such `T` has `r > D₀`, and the total variance for these
terms alone is `≪ K W² Σ_{r>D₀} r⁻¹ Σ_{den T = r} M_T² ≪ N^{o(1)} K W²/D₀`."

Setting. After the frequency expansion (node `Q2Frequencies`) and the cutoff (node `Q2Cutoff`),
`S(l, t)` is a sum over reduced frequencies `T = u/r` (`0 ≤ u < r`, `(u,r) = 1`, `r ∈ Rs`) of
`m r u l · G l (T + t)`, where
* `m r u l = Σ_{β-α ≡ u/r} c_β c̄_α e(βl)` is the grouped coefficient, `‖m r u l‖ ≤ M r u`
  (`M r u` is the paper's `M_T`);
* `G l x` is the smooth inner sum times the cutoff to `‖x‖ ≤ η` (`η = 2X/W` in the paper):
  `G l x = 0` when `‖x‖ > η`, and `‖G l x‖ ≤ Bw` (`Bw ≪ W`).

`smallPart` is the part of this sum with `r < R₀` (`R₀ = K/(20X)` in the paper).

Main results.
* `small_den_forces`: if `d ∣ q`, `q r η < 1` and `‖u/r + j/d‖ ≤ η` (both fractions reduced),
  then `r = d` and `d ∣ u + j`, i.e. `t = j/d ≡ -T`. This is the paper's "only exact `t = -T`".
* `q2_small_den`: the variance of `smallPart` over `q ∼ Q`, `0 < |h| ≤ ⌊8W⌋/q`, `d ∣ q`, `d > D₀`,
  `j mod d` reduced (exactly the ranges of `Vsum`) is
  `≤ 48 (W/Q) Bw² / D₀ · Σ_{r ∈ Rs} Σ*_{u mod r} M r u²`, provided `2 Q R₀ η ≤ 1`.
  With `Bw ≪ W` and `Σ M_T² ≤ N^{o(1)}` (`squared_mass`) this is the paper's `≪ N^{o(1)} K W²/D₀`.
* `grid_enlarge`: `Σ_{d∣q, P d} Σ*_{j mod d} F(j/d) ≤ Σ_{k<q} F(k/q)` for `F ≥ 0`, the positive
  enlargement "to the entire frequency grid modulo `q`" used before the diagonal (node 4).

Rigor: proved in Lean (standard axioms).
-/

open Finset
open scoped BigOperators
noncomputable section
namespace DigitSums.H1

/-- The part of the frequency expansion of `S(l,t)` with reduced frequencies `u/r`, `r < R₀`. -/
def smallPart (Rs : Finset ℕ) (R0 : ℝ) (m : ℕ → ℕ → ℤ → ℂ) (G : ℤ → ℝ → ℂ) (l : ℤ) (t : ℝ) : ℂ :=
  ∑ r ∈ Rs.filter (fun r : ℕ => (r : ℝ) < R0),
    ∑ u ∈ (range r).filter (fun u => Nat.Coprime u r), m r u l * G l ((u : ℝ) / r + t)

namespace Q2SmallDenAux

lemma dnint_nonneg (x : ℝ) : 0 ≤ Spec.dnint x := abs_nonneg _

lemma dnint_le_abs_sub (x : ℝ) (n : ℤ) : Spec.dnint x ≤ |x - n| := round_le x n

lemma dnint_le_abs (x : ℝ) : Spec.dnint x ≤ |x| := by
  simpa using dnint_le_abs_sub x 0

lemma dnint_add_int (x : ℝ) (n : ℤ) : Spec.dnint (x + n) = Spec.dnint x := by
  unfold Spec.dnint
  rw [round_add_intCast]; push_cast; ring_nf

lemma dnint_int (n : ℤ) : Spec.dnint (n : ℝ) = 0 := by
  unfold Spec.dnint; rw [round_intCast]; simp

lemma dnint_sub_le (x y : ℝ) : Spec.dnint (x - y) ≤ Spec.dnint x + Spec.dnint y := by
  refine (dnint_le_abs_sub (x - y) (round x - round y)).trans ?_
  unfold Spec.dnint
  push_cast
  calc |x - y - ((round x : ℝ) - round y)| = |(x - round x) - (y - round y)| := by ring_nf
    _ ≤ |x - round x| + |y - round y| := abs_sub _ _

lemma dnint_add_le (x y : ℝ) : Spec.dnint (x + y) ≤ Spec.dnint x + Spec.dnint y := by
  refine (dnint_le_abs_sub (x + y) (round x + round y)).trans ?_
  unfold Spec.dnint
  push_cast
  calc |x + y - ((round x : ℝ) + round y)| = |(x - round x) + (y - round y)| := by ring_nf
    _ ≤ |x - round x| + |y - round y| := abs_add_le _ _

lemma dnint_nat_mul_le (n : ℕ) (x : ℝ) : Spec.dnint (n * x) ≤ n * Spec.dnint x := by
  refine (dnint_le_abs_sub (n * x) (n * round x)).trans ?_
  unfold Spec.dnint
  push_cast
  rw [← mul_sub, abs_mul, Nat.abs_cast]

/-- `‖a/n‖ ≥ 1/n` unless `n ∣ a`. -/
lemma dnint_div_ge (a : ℤ) (n : ℕ) (hn : 1 ≤ n) (h : ¬ (n : ℤ) ∣ a) :
    1 / (n : ℝ) ≤ Spec.dnint ((a : ℝ) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Spec.dnint
  set z := round ((a : ℝ) / n)
  have hne : a - n * z ≠ 0 := by
    intro h0; apply h; exact ⟨z, by linarith⟩
  have h1 : (1 : ℝ) ≤ |((a - n * z : ℤ) : ℝ)| := by
    have : (1 : ℤ) ≤ |a - n * z| := Int.one_le_abs hne
    exact_mod_cast this
  have he : (a : ℝ) / n - z = ((a - n * z : ℤ) : ℝ) / n := by
    push_cast; field_simp
  rw [he, abs_div, abs_of_pos hn0]
  exact div_le_div_of_nonneg_right h1 hn0.le

/-- If `‖a/n‖ < 1/n` then `a/n` is an integer. -/
lemma int_of_dnint_lt (a : ℤ) (n : ℕ) (hn : 1 ≤ n) (h : Spec.dnint ((a : ℝ) / n) < 1 / n) :
    (n : ℤ) ∣ a := by
  by_contra hc
  exact absurd (dnint_div_ge a n hn hc) (not_le.2 h)

/-- At most one `u < d` with `d ∣ u + j`. -/
lemma card_dvd_add_le_one (d j : ℕ) (S : Finset ℕ) (hS : S ⊆ range d) :
    (S.filter (fun u => d ∣ u + j)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  have ha' := Finset.mem_range.1 (hS ha.1)
  have hb' := Finset.mem_range.1 (hS hb.1)
  have h1 : a + j ≡ b + j [MOD d] := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_zero_of_dvd ha.2, Nat.mod_eq_zero_of_dvd hb.2]
  have h2 : a ≡ b [MOD d] := Nat.ModEq.add_right_cancel' j h1
  unfold Nat.ModEq at h2
  rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h2

/-- The key step of node 3. If `d ∣ q`, `q r η < 1` and `‖u/r + j/d‖ ≤ η`
for reduced fractions `u/r`, `j/d`, then `u/r + j/d` is an integer: `r = d` and `d ∣ u + j`. -/
lemma forces (q d j r u : ℕ) (η : ℝ) (hq : 1 ≤ q) (hd : d ∣ q) (hjc : Nat.Coprime j d)
    (hr : 1 ≤ r) (huc : Nat.Coprime u r) (hqr : (q : ℝ) * r * η < 1)
    (hx : Spec.dnint ((u : ℝ) / r + (j : ℝ) / d) ≤ η) : r = d ∧ d ∣ u + j := by
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hq
  obtain ⟨c, hc⟩ := hd
  have hη : 0 ≤ η := (dnint_nonneg _).trans hx
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set x := (u : ℝ) / r + (j : ℝ) / d with hxdef
  have h1 : Spec.dnint ((q : ℝ) * x) ≤ q * η :=
    (dnint_nat_mul_le q x).trans (mul_le_mul_of_nonneg_left hx hq0.le)
  have hqx : (q : ℝ) * x = (((q * u : ℕ) : ℤ) : ℝ) / r + ((c * j : ℕ) : ℤ) := by
    rw [hxdef, hc]; push_cast; field_simp
  rw [hqx, dnint_add_int] at h1
  have hrq : r ∣ q := by
    have hru : r ∣ q * u := by
      by_contra hn
      have hn' : ¬ (r : ℤ) ∣ ((q * u : ℕ) : ℤ) := by exact_mod_cast hn
      have h2 := (dnint_div_ge _ r hr hn').trans h1
      rw [div_le_iff₀ hr0] at h2
      nlinarith
    exact Nat.Coprime.dvd_of_dvd_mul_right huc.symm hru
  obtain ⟨e, he⟩ := hrq
  have hxn : x = (((u * e + c * j : ℕ) : ℤ) : ℝ) / q := by
    rw [hxdef, eq_div_iff hq0.ne']
    have hq' : (q : ℝ) = r * e := by exact_mod_cast he
    have hq'' : (q : ℝ) = d * c := by exact_mod_cast hc
    push_cast
    rw [add_mul]
    congr 1
    · rw [hq']; field_simp
    · rw [hq'']; field_simp
  have hlt : Spec.dnint x < 1 / q := by
    rw [lt_div_iff₀ hq0]
    have : (q : ℝ) * η ≤ q * r * η := by
      have h1r : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have := mul_le_mul_of_nonneg_left h1r (mul_nonneg hq0.le hη)
      linarith
    have := mul_le_mul_of_nonneg_right hx hq0.le
    linarith
  rw [hxn] at hlt
  obtain ⟨k, hk⟩ := int_of_dnint_lt _ q hq hlt
  have hk0 : 0 ≤ k := by
    have : (0 : ℤ) ≤ ((u * e + c * j : ℕ) : ℤ) := Int.natCast_nonneg _
    rw [hk] at this
    have hq1 : (0 : ℤ) < q := by exact_mod_cast hq
    exact nonneg_of_mul_nonneg_right this hq1
  -- `x = k`
  have hxk : (u : ℝ) / r + (j : ℝ) / d = (k.toNat : ℕ) := by
    rw [← hxdef, hxn, hk]
    have : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0
    rw [this]; push_cast; field_simp
  have hnat : u * d + j * r = r * (k.toNat * d) := by
    have : (u : ℝ) * d + j * r = r * (k.toNat * d) := by
      rw [← hxk]; field_simp
    exact_mod_cast this
  have hrd : r ∣ d := by
    have : r ∣ u * d + j * r := ⟨_, hnat⟩
    rw [add_comm] at this
    have := (Nat.dvd_add_right (dvd_mul_left r j)).1 this
    exact Nat.Coprime.dvd_of_dvd_mul_left huc.symm this
  have hdr : d ∣ r := by
    have : d ∣ u * d + j * r := by rw [hnat]; exact Dvd.dvd.mul_left (dvd_mul_left d _) r
    have := (Nat.dvd_add_right (dvd_mul_left d u)).1 this
    exact Nat.Coprime.dvd_of_dvd_mul_left hjc.symm this
  have hrd' : r = d := Nat.dvd_antisymm hrd hdr
  refine ⟨hrd', ?_⟩
  rw [hrd'] at hnat
  refine ⟨k.toNat, ?_⟩
  have : (u + j) * d = (d * k.toNat) * d := by rw [add_mul, hnat]; ring
  exact Nat.eq_of_mul_eq_mul_right hd1 this

/-- Multiples of `r` in `(Q, 2Q]`: at most `3Q/r`. -/
lemma card_dyadic_dvd (Q : ℝ) (hQ : 0 < Q) (r : ℕ) (hr : 1 ≤ r) :
    (((Spec.dyadic Q).filter (fun q => r ∣ q)).card : ℝ) ≤ 3 * Q / r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  set a := ⌊Q⌋₊
  set b := ⌊2 * Q⌋₊
  have hsub : (Spec.dyadic Q).filter (fun q => r ∣ q) ⊆
      (Ioc a b).filter (fun q => q * 1 % r = 0) := by
    intro q hq
    simp only [Spec.dyadic, mem_filter] at hq ⊢
    refine ⟨hq.1, ?_⟩
    rw [mul_one]; exact Nat.mod_eq_zero_of_dvd hq.2
  have h1 := (Finset.card_le_card hsub).trans
    (PeriodCount_aux_fibre a b 1 r hr (Nat.coprime_one_left r) 0)
  have h2 : (((b - a - 1) / r : ℕ) : ℝ) ≤ Q / r := by
    refine le_trans (Nat.cast_div_le) ?_
    apply div_le_div_of_nonneg_right _ hr0.le
    have hb2 : (b : ℝ) ≤ 2 * Q := Nat.floor_le (by linarith)
    have ha2 : Q - 1 < (a : ℝ) := Nat.sub_one_lt_floor Q
    by_cases hh : a + 1 ≤ b
    · have : b - a - 1 = (b - (a + 1)) := by omega
      rw [this, Nat.cast_sub hh]; push_cast; linarith
    · have : b - a - 1 = 0 := by omega
      rw [this]; simp; linarith
  rcases Finset.eq_empty_or_nonempty ((Spec.dyadic Q).filter (fun q => r ∣ q)) with he | ⟨q, hq⟩
  · rw [he, Finset.card_empty, Nat.cast_zero]; positivity
  · simp only [Spec.dyadic, mem_filter, mem_Ioc] at hq
    have hrq : r ≤ q := Nat.le_of_dvd (by omega) hq.2
    have hq2 : (q : ℝ) ≤ 2 * Q := (Nat.cast_le.2 hq.1.2).trans (Nat.floor_le (by linarith))
    have hrQ : (r : ℝ) ≤ 2 * Q := (Nat.cast_le.2 hrq).trans hq2
    have h3 : (1 : ℝ) ≤ 2 * Q / r := by rw [le_div_iff₀ hr0]; linarith
    have h1' : (((Spec.dyadic Q).filter (fun q => r ∣ q)).card : ℝ) ≤
        ((b - a - 1) / r : ℕ) + 1 := by
      exact_mod_cast h1
    calc _ ≤ ((b - a - 1) / r : ℕ) + (1 : ℝ) := h1'
      _ ≤ Q / r + 2 * Q / r := by linarith
      _ = 3 * Q / r := by ring

lemma mem_dyadic (Q : ℝ) (hQ : 0 < Q) (q : ℕ) (hq : q ∈ Spec.dyadic Q) :
    1 ≤ q ∧ Q < q ∧ (q : ℝ) ≤ 2 * Q := by
  simp only [Spec.dyadic, mem_Ioc] at hq
  refine ⟨by omega, (Nat.floor_lt hQ.le).1 hq.1, ?_⟩
  exact (Nat.cast_le.2 hq.2).trans (Nat.floor_le (by linarith))

/-- `(Σ_{r∈R} [r = d] a_r)² = Σ_{r∈R} [r = d] a_r²`. -/
lemma sq_sum_ite_eq (R : Finset ℕ) (d : ℕ) (a : ℕ → ℝ) :
    (∑ r ∈ R, if r = d then a r else 0) ^ 2 = ∑ r ∈ R, if r = d then a r ^ 2 else 0 := by
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  split_ifs <;> simp

/-- `(Σ_{u∈S, d ∣ u+j} a_u)² ≤ Σ_{u∈S, d ∣ u+j} a_u²` for `S ⊆ range d`. -/
lemma sq_sum_dvd_le (d j : ℕ) (S : Finset ℕ) (hS : S ⊆ range d) (a : ℕ → ℝ) :
    (∑ u ∈ S, if d ∣ u + j then a u else 0) ^ 2 ≤ ∑ u ∈ S, if d ∣ u + j then a u ^ 2 else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  have hc := card_dvd_add_le_one d j S hS
  have h0 : 0 ≤ ∑ u ∈ S.filter (fun u => d ∣ u + j), a u ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hc' : ((S.filter (fun u => d ∣ u + j)).card : ℝ) ≤ 1 := by exact_mod_cast hc
  nlinarith

end Q2SmallDenAux

open Q2SmallDenAux in
/-- Pointwise bound (`/tmp/final/P1.tex` l. 2290, "Only exact `t = -T` can occur there"):
for `d ∣ q` and a reduced `j/d`, `smallPart` has at most one nonzero term, the frequency `u/d`
with `d ∣ u + j` (i.e. `T = -t`), so `‖smallPart(l, j/d)‖² ≤ Bw² Σ_{u/d, d ∣ u+j} M d u²`.

Rigor: proved in Lean (standard axioms). -/
theorem smallPart_sq_le (Rs : Finset ℕ) (R0 η Bw : ℝ) (m : ℕ → ℕ → ℤ → ℂ) (M : ℕ → ℕ → ℝ)
    (G : ℤ → ℝ → ℂ) (hRs : ∀ r ∈ Rs, 1 ≤ r)
    (hG0 : ∀ l x, η < Spec.dnint x → G l x = 0) (hGB : ∀ l x, ‖G l x‖ ≤ Bw)
    (hm : ∀ r u l, ‖m r u l‖ ≤ M r u) (q d j : ℕ) (l : ℤ) (hq : 1 ≤ q) (hd : d ∣ q)
    (hjc : Nat.Coprime j d) (hqR : ∀ r : ℕ, (r : ℝ) < R0 → 1 ≤ r → (q : ℝ) * r * η < 1) :
    ‖smallPart Rs R0 m G l ((j : ℝ) / d)‖ ^ 2 ≤
      Bw ^ 2 * ∑ r ∈ Rs, if r = d then
        ∑ u ∈ (range r).filter (fun u => Nat.Coprime u r), (if d ∣ u + j then M r u ^ 2 else 0)
        else 0 := by
  have hBw : 0 ≤ Bw := (norm_nonneg _).trans (hGB 0 0)
  have hM : ∀ r u, 0 ≤ M r u := fun r u => (norm_nonneg _).trans (hm r u 0)
  set U : ℕ → Finset ℕ := fun r => (range r).filter (fun u => Nat.Coprime u r) with hU
  have hstep : ‖smallPart Rs R0 m G l ((j : ℝ) / d)‖ ≤
      Bw * ∑ r ∈ Rs, if r = d then ∑ u ∈ U r, (if d ∣ u + j then M r u else 0) else 0 := by
    unfold smallPart
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    calc _ ≤ ∑ r ∈ Rs.filter (fun r : ℕ => (r : ℝ) < R0),
          Bw * (if r = d then ∑ u ∈ U r, (if d ∣ u + j then M r u else 0) else 0) := by
          apply Finset.sum_le_sum
          intro r hr
          rw [Finset.mem_filter] at hr
          have hr1 := hRs r hr.1
          refine (norm_sum_le _ _).trans ?_
          have key : ∀ u ∈ U r, ‖m r u l * G l ((u : ℝ) / r + (j : ℝ) / d)‖ ≤
              Bw * (if r = d then (if d ∣ u + j then M r u else 0) else 0) := by
            intro u hu
            have huc : Nat.Coprime u r := (Finset.mem_filter.1 hu).2
            rw [norm_mul]
            by_cases hGz : G l ((u : ℝ) / r + (j : ℝ) / d) = 0
            · rw [hGz, norm_zero, mul_zero]
              split_ifs
              · exact mul_nonneg hBw (hM r u)
              all_goals simp
            · have hle : Spec.dnint ((u : ℝ) / r + (j : ℝ) / d) ≤ η := by
                by_contra hlt; exact hGz (hG0 _ _ (not_le.1 hlt))
              obtain ⟨hrd, hdv⟩ := forces q d j r u η hq hd hjc hr1 huc (hqR r hr.2 hr1) hle
              subst hrd
              simp only [hdv, ite_true]
              rw [mul_comm Bw]
              exact mul_le_mul (hm r u l) (hGB _ _) (norm_nonneg _) (hM r u)
          refine (Finset.sum_le_sum key).trans ?_
          rw [← Finset.mul_sum]
          apply le_of_eq
          congr 1
          split_ifs <;> simp
      _ ≤ ∑ r ∈ Rs, Bw * (if r = d then ∑ u ∈ U r, (if d ∣ u + j then M r u else 0) else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro r _ _
          apply mul_nonneg hBw
          split_ifs
          · exact Finset.sum_nonneg (fun u _ => by split_ifs <;> simp [hM])
          · exact le_rfl
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hstep 2
  refine hsq.trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [sq_sum_ite_eq]
  apply Finset.sum_le_sum
  intro r _
  split_ifs with hrd
  · subst hrd
    exact sq_sum_dvd_le r j (U r) (Finset.filter_subset _ _) (M r)
  · exact le_rfl

open Q2SmallDenAux in
/-- **(Q2), small denominators** (`/tmp/final/P1.tex` ll. 2290–2294).
Let `S(l,t)` be expanded over reduced frequencies `u/r`, `r ∈ Rs`, with coefficients
`‖m r u l‖ ≤ M r u` and a kernel `G` that vanishes when `‖x‖ > η` and is bounded by `Bw`.
If `2 Q R₀ η ≤ 1` (the paper's `R₀ = K/(20X)`, `η = 2X/W`), then the part of the variance `V`
of (Q2) coming from frequencies of denominator `r < R₀` is
`Σ_{q∼Q} Σ_{0<|h|≤⌊8W⌋/q} Σ_{d∣q, d>D₀} Σ*_{j mod d} q⁻¹ ‖smallPart(qh, j/d)‖²
  ≤ 48 (W/Q) Bw² / D₀ · Σ_{r∈Rs} Σ*_{u mod r} M r u²`.
Only `t = -T` contributes, which forces `den T = d > D₀`. With `Bw ≪ W` and
`Σ_T M_T² ≤ N^{o(1)}` this is the paper's `≪ N^{o(1)} K W²/D₀`.

Rigor: proved in Lean (standard axioms). -/
theorem q2_small_den (Q W D0 R0 η Bw : ℝ) (Rs : Finset ℕ) (m : ℕ → ℕ → ℤ → ℂ)
    (M : ℕ → ℕ → ℝ) (G : ℤ → ℝ → ℂ) (hQ : 0 < Q) (hW : 0 ≤ W) (hD0 : 0 < D0)
    (hRs : ∀ r ∈ Rs, 1 ≤ r)
    (hG0 : ∀ l x, η < Spec.dnint x → G l x = 0) (hGB : ∀ l x, ‖G l x‖ ≤ Bw)
    (hm : ∀ r u l, ‖m r u l‖ ≤ M r u) (hR : 2 * Q * R0 * η ≤ 1) :
    ∑ q ∈ Spec.dyadic Q, ∑ h ∈ hRange W q,
      ∑ d ∈ q.divisors.filter (fun d : ℕ => ¬ (d : ℝ) ≤ D0),
        ∑ j ∈ (range d).filter (fun j => Nat.Coprime j d),
          (1 / (q : ℝ)) * ‖smallPart Rs R0 m G ((q : ℤ) * h) ((j : ℝ) / d)‖ ^ 2
      ≤ 48 * W * Bw ^ 2 / (Q * D0) *
          ∑ r ∈ Rs, ∑ u ∈ (range r).filter (fun u => Nat.Coprime u r), M r u ^ 2 := by
  have hBw : 0 ≤ Bw := (norm_nonneg _).trans (hGB 0 0)
  have hM : ∀ r u, 0 ≤ M r u := fun r u => (norm_nonneg _).trans (hm r u 0)
  set U : ℕ → Finset ℕ := fun r => (range r).filter (fun u => Nat.Coprime u r) with hU
  set G2 : ℕ → ℝ := fun r => ∑ u ∈ U r, M r u ^ 2 with hG2
  have hG2n : ∀ r, 0 ≤ G2 r := fun r => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  set Dq : ℕ → Finset ℕ := fun q => q.divisors.filter (fun d : ℕ => ¬ (d : ℝ) ≤ D0) with hDq
  set F : ℕ → ℝ := fun d => ∑ r ∈ Rs, if r = d then G2 r else 0 with hF
  have hFn : ∀ d, 0 ≤ F d := fun d =>
    Finset.sum_nonneg (fun r _ => by split_ifs; exacts [hG2n r, le_rfl])
  -- step 1: fixed `q, h, d`
  have step1 : ∀ q ∈ Spec.dyadic Q, ∀ h : ℤ, ∀ d ∈ Dq q,
      ∑ j ∈ U d, (1 / (q : ℝ)) * ‖smallPart Rs R0 m G ((q : ℤ) * h) ((j : ℝ) / d)‖ ^ 2
        ≤ (1 / (q : ℝ)) * (Bw ^ 2 * F d) := by
    intro q hq h d hd
    obtain ⟨hq1, -, hq2⟩ := mem_dyadic Q hQ q hq
    have hdq : d ∣ q := (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).1
    have hqR : ∀ r : ℕ, (r : ℝ) < R0 → 1 ≤ r → (q : ℝ) * r * η < 1 := by
      intro r hr hr1
      rcases le_or_gt η 0 with hη | hη
      · have : (q : ℝ) * r * η ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hη
        linarith
      · have h1 : (q : ℝ) * r * η ≤ 2 * Q * r * η := by
          have := mul_le_mul_of_nonneg_right hq2 (by positivity : (0 : ℝ) ≤ r * η)
          linarith
        have h2 : 2 * Q * r * η < 2 * Q * R0 * η := by
          have := mul_lt_mul_of_pos_left hr (by positivity : (0 : ℝ) < 2 * Q)
          nlinarith
        linarith
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ∑ j ∈ U d, ‖smallPart Rs R0 m G ((q : ℤ) * h) ((j : ℝ) / d)‖ ^ 2
        ≤ ∑ j ∈ U d, Bw ^ 2 * ∑ r ∈ Rs, if r = d then
            ∑ u ∈ U r, (if d ∣ u + j then M r u ^ 2 else 0) else 0 := by
          apply Finset.sum_le_sum
          intro j hj
          exact smallPart_sq_le Rs R0 η Bw m M G hRs hG0 hGB hm q d j _ hq1 hdq
            (Finset.mem_filter.1 hj).2 hqR
      _ = Bw ^ 2 * ∑ r ∈ Rs, if r = d then
            ∑ u ∈ U r, ∑ j ∈ U d, (if d ∣ u + j then M r u ^ 2 else 0) else 0 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro r _
          split_ifs
          · exact Finset.sum_comm
          · simp
      _ ≤ Bw ^ 2 * F d := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          apply Finset.sum_le_sum
          intro r _
          split_ifs with hrd
          · subst hrd
            apply Finset.sum_le_sum
            intro u _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            have hc : ((U r).filter (fun j => r ∣ u + j)).card ≤ 1 := by
              have := card_dvd_add_le_one r u (U r) (Finset.filter_subset _ _)
              simpa only [add_comm] using this
            have hc' : (((U r).filter (fun j => r ∣ u + j)).card : ℝ) ≤ 1 := by exact_mod_cast hc
            have := sq_nonneg (M r u)
            nlinarith
          · exact le_rfl
  set c : ℕ → ℝ := fun q => 16 * W * Bw ^ 2 / (q : ℝ) ^ 2 with hc
  calc _ ≤ ∑ q ∈ Spec.dyadic Q, ∑ h ∈ hRange W q, ∑ d ∈ Dq q, (1 / (q : ℝ)) * (Bw ^ 2 * F d) := by
        apply Finset.sum_le_sum; intro q hq
        apply Finset.sum_le_sum; intro h _
        apply Finset.sum_le_sum; intro d hd
        exact step1 q hq h d hd
    _ ≤ ∑ q ∈ Spec.dyadic Q, (16 * W / q) * ∑ d ∈ Dq q, (1 / (q : ℝ)) * (Bw ^ 2 * F d) := by
        apply Finset.sum_le_sum; intro q hq
        obtain ⟨hq1, -, -⟩ := mem_dyadic Q hQ q hq
        rw [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right (TernaryCoreAux.hRange_card W hW q hq1)
        exact Finset.sum_nonneg (fun d _ => by have := hFn d; positivity)
    _ = ∑ q ∈ Spec.dyadic Q, ∑ d ∈ Dq q, ∑ r ∈ Rs, if r = d then c q * G2 r else 0 := by
        apply Finset.sum_congr rfl; intro q _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d _
        rw [hF, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _
        split_ifs
        · rw [hc]; field_simp
        · simp
    _ = ∑ r ∈ Rs, ∑ q ∈ Spec.dyadic Q, if r ∈ Dq q then c q * G2 r else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro q _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r _
        exact Finset.sum_ite_eq _ _ _
    _ ≤ ∑ r ∈ Rs, 48 * W * Bw ^ 2 / (Q * D0) * G2 r := by
        apply Finset.sum_le_sum; intro r hr
        have hr1 := hRs r hr
        have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
        by_cases hrD : (r : ℝ) ≤ D0
        · have h0 : ∀ q ∈ Spec.dyadic Q, (if r ∈ Dq q then c q * G2 r else 0) = 0 := by
            intro q _
            split_ifs with hm'
            · exact absurd hrD (Finset.mem_filter.1 hm').2
            · rfl
          rw [Finset.sum_congr rfl h0, Finset.sum_const_zero]
          have := hG2n r
          positivity
        · have hrD' : D0 < r := not_le.1 hrD
          calc _ ≤ ∑ q ∈ Spec.dyadic Q, if r ∣ q then 16 * W * Bw ^ 2 / Q ^ 2 * G2 r else 0 := by
                apply Finset.sum_le_sum; intro q hq
                obtain ⟨hq1, hQq, -⟩ := mem_dyadic Q hQ q hq
                split_ifs with h1 h2 h2
                · rw [hc]
                  apply mul_le_mul_of_nonneg_right _ (hG2n r)
                  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
                  exact pow_le_pow_left₀ hQ.le hQq.le 2
                · exact absurd (Nat.mem_divisors.1 (Finset.mem_filter.1 h1).1).1 h2
                · have := hG2n r; positivity
                · exact le_rfl
            _ = ((Spec.dyadic Q).filter (fun q => r ∣ q)).card *
                  (16 * W * Bw ^ 2 / Q ^ 2 * G2 r) := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            _ ≤ (3 * Q / r) * (16 * W * Bw ^ 2 / Q ^ 2 * G2 r) :=
                mul_le_mul_of_nonneg_right (card_dyadic_dvd Q hQ r hr1)
                  (by have := hG2n r; positivity)
            _ ≤ (3 * Q / D0) * (16 * W * Bw ^ 2 / Q ^ 2 * G2 r) := by
                apply mul_le_mul_of_nonneg_right _ (by have := hG2n r; positivity)
                exact div_le_div_of_nonneg_left (by positivity) hD0 hrD'.le
            _ = 48 * W * Bw ^ 2 / (Q * D0) * G2 r := by field_simp; ring
    _ = _ := by rw [Finset.mul_sum]

/-- **Enlargement to the full grid modulo `q`** (`/tmp/final/P1.tex` l. 2295, "enlarge to the entire
frequency grid modulo `q` including zero"): for `F ≥ 0` and any condition `P` on the conductor,
`Σ_{d ∣ q, P d} Σ*_{j mod d} F(j/d) ≤ Σ_{k<q} F(k/q)`.

Rigor: proved in Lean (standard axioms). -/
theorem grid_enlarge (q : ℕ) (hq : 1 ≤ q) (P : ℕ → Prop) [DecidablePred P] (F : ℝ → ℝ)
    (hF : ∀ x, 0 ≤ F x) :
    ∑ d ∈ q.divisors.filter P, ∑ j ∈ (range d).filter (fun j => Nat.Coprime j d), F ((j : ℝ) / d)
      ≤ ∑ k ∈ range q, F ((k : ℝ) / q) := by
  rw [TernaryLargeAux.sum_range_den_real q hq F]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro d _ _
  exact Finset.sum_nonneg (fun j _ => hF _)

/-- `q2_small_den` in the paper's scales (`/tmp/final/P1.tex` ll. 2290–2294):
`R₀ = K/(20X) = W/(20QX)`, `η = 2X/W`. Then
`2QR₀η = 1/5 ≤ 1`, and the small-denominator variance is `≤ 48 (W/Q) Bw²/D₀ Σ M r u²`.

Rigor: proved in Lean (standard axioms). -/
theorem q2_small_den_scaled (Q W X D0 Bw : ℝ) (Rs : Finset ℕ) (m : ℕ → ℕ → ℤ → ℂ)
    (M : ℕ → ℕ → ℝ) (G : ℤ → ℝ → ℂ) (hQ : 0 < Q) (hW : 0 < W) (hX : 0 < X) (hD0 : 0 < D0)
    (hRs : ∀ r ∈ Rs, 1 ≤ r)
    (hG0 : ∀ l x, 2 * X / W < Spec.dnint x → G l x = 0) (hGB : ∀ l x, ‖G l x‖ ≤ Bw)
    (hm : ∀ r u l, ‖m r u l‖ ≤ M r u) :
    ∑ q ∈ Spec.dyadic Q, ∑ h ∈ hRange W q,
      ∑ d ∈ q.divisors.filter (fun d : ℕ => ¬ (d : ℝ) ≤ D0),
        ∑ j ∈ (range d).filter (fun j => Nat.Coprime j d),
          (1 / (q : ℝ)) * ‖smallPart Rs (W / (20 * Q * X)) m G ((q : ℤ) * h) ((j : ℝ) / d)‖ ^ 2
      ≤ 48 * W * Bw ^ 2 / (Q * D0) *
          ∑ r ∈ Rs, ∑ u ∈ (range r).filter (fun u => Nat.Coprime u r), M r u ^ 2 := by
  refine q2_small_den Q W D0 (W / (20 * Q * X)) (2 * X / W) Bw Rs m M G hQ hW.le hD0 hRs hG0 hGB
    hm ?_
  have : 2 * Q * (W / (20 * Q * X)) * (2 * X / W) = 1 / 5 := by field_simp; ring
  rw [this]; norm_num

end DigitSums.H1
