import Mathlib
import DigitSums.H1.P1B1.SegBlocks

/-!
# Windows with few blocks, and the digital savings bound with no geometric hypothesis
(Duet E, thread p1b1, 20 Dec 2026)

Paper 1 (v4.2, proof of eq:eb-digital-base): "For dyadic `U ∈ (U0, P²]`, an interior window of
length `m'' = ⌈log_b(4U²)⌉` ... has `≤ p'` prescribed positions and segment ends, so
Lemma lem:base-digits(ii) bounds the dyadic range by `8 b^{p'} (3 + n log b)^{p'+1}`."

* `clip b a c i bs`: the blocks of `bs` (starting at `i`) cut to the window `[a, c)`; for a twisted
  cylinder it is again a compatible block list (`clip_tcompat`), of total length `c − a`.
* `length_clip_le`: its length is at most `1 + #(block starts strictly inside the window)`.
* `exists_good_window`: among `J` consecutive windows of length `m''` filling `[s, s + J m'')`,
  one meets at most `1 + N/J` blocks, `N` = number of block starts strictly inside `(s, s + J m'')`
  (prescribed positions and segment starts in the interior), so its factor in
  lem:base-digits(ii) is `8 b^{p'} ∏_{J'}(3+|J'| log b) ≤ 8 (b (3 + m'' log b))^{1 + N/J}`.
* `digital_savings_explicit`: `digital_savings_of_segments` with the window hypothesis
  discharged: the bound on `∑_{u} wt(u) ∑*_a |V_g(a/u)|` now depends only on the cylinder's block
  list `bs` and on parameters (`l`, `U0`, the window lengths `m_k` and counts `J_k`).

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace DigitSums.H1.P1B1.WindowClip

open scoped BigOperators
open Real Finset
open DigitSums.H1.EndBlock DigitSums.H1.P1B1.TermFullDigital DigitSums.H1.P1B1.SegBlocks

/-- The piece of block `B` (occupying `[i, i + |B|)`) inside the window `[a, c)`. -/
noncomputable def piece (b : ℕ) (a c i : ℕ) : Blk → Blk
  | .pres => .pres
  | .seg L φ => .seg (min (i + L) c - max i a) ((b : ℝ) ^ (max i a - i) * φ)

/-- The blocks of `bs` (starting at `i`) cut to `[a, c)`. -/
noncomputable def clip (b : ℕ) (a c : ℕ) : ℕ → List Blk → List Blk
  | _, [] => []
  | i, B :: bs =>
      if max i a < min (i + B.len) c then piece b a c i B :: clip b a c (i + B.len) bs
      else clip b a c (i + B.len) bs

lemma clip_nil_of_le (b a c : ℕ) : ∀ (bs : List Blk) (i : ℕ), c ≤ i → clip b a c i bs = []
  | [], _, _ => rfl
  | B :: bs, i, h => by
      have hif : ¬ (max i a < min (i + B.len) c) := by
        intro h'; have := lt_of_lt_of_le h' (min_le_right _ _); have := le_max_left i a; omega
      simp only [clip, if_neg hif]
      exact clip_nil_of_le b a c bs (i + B.len) (by omega)

/-- Cutting a compatible block list to a window gives a compatible block list of the window. -/
theorem clip_tcompat (C : TwCyl) {b a c : ℕ} (hac : a ≤ c) :
    ∀ (bs : List Blk) (i : ℕ), C.TCompat b i bs → c ≤ i + totLen bs →
      C.TCompat b (max i a) (clip b a c i bs) ∧ totLen (clip b a c i bs) = c - max i a
  | [], i, _, hc => by
      simp only [totLen] at hc
      refine ⟨trivial, ?_⟩; simp only [clip, totLen]; omega
  | B :: bs, i, h, hc => by
      by_cases hic : c ≤ i
      · rw [clip_nil_of_le b a c _ i hic]; exact ⟨trivial, by simp only [totLen]; omega⟩
      push Not at hic
      have hcj : c ≤ (i + B.len) + totLen bs := by simp only [totLen] at hc; omega
      by_cases hcond : max i a < min (i + B.len) c
      · simp only [clip, if_pos hcond]
        cases B with
        | pres =>
            obtain ⟨hiZ, hbs⟩ := h
            simp only [Blk.len] at hcond hcj ⊢
            have hai : max i a = i := by
              have := lt_of_lt_of_le hcond (min_le_left _ _); omega
            have ih := clip_tcompat C hac bs (i + 1) hbs hcj
            have hj : max (i + 1) a = i + 1 := by omega
            rw [hj] at ih
            refine ⟨?_, ?_⟩
            · simp only [piece, TwCyl.TCompat]; rw [hai]; exact ⟨hiZ, ih.1⟩
            · simp only [piece, totLen, Blk.len]; rw [ih.2]; omega
        | seg L φ =>
            obtain ⟨hL, hfree, hcase, hbs⟩ := h
            simp only [Blk.len] at hcond hcj ⊢
            have hi' : i ≤ max i a := le_max_left _ _
            set i' := max i a with hi'def
            set L' := min (i + L) c - i' with hL'def
            clear_value i' L'
            have hL'1 : 1 ≤ L' := by omega
            have hiL : i' + L' = min (i + L) c := by omega
            -- the piece is compatible
            have hpiece : 1 ≤ L' ∧ (∀ k < L', i' + k ∉ C.Z) ∧
                ((∃ t : Fin C.T, C.st t ≤ i' ∧ i' + L' ≤ C.st t + C.len t ∧
                    (b : ℝ) ^ (i' - i) * φ = (C.u t : ℝ) * (b : ℝ) ^ (i' - C.st t) / C.r0) ∨
                  ((∀ t : Fin C.T, ∀ k < L', ¬ C.inR t (i' + k)) ∧ (b : ℝ) ^ (i' - i) * φ = 0)) := by
              refine ⟨hL'1, fun k hk => ?_, ?_⟩
              · have := hfree (i' - i + k) (by omega)
                rwa [show i + (i' - i + k) = i' + k by omega] at this
              · rcases hcase with ⟨t, ht1, ht2, hφ⟩ | ⟨hnone, hφ⟩
                · refine Or.inl ⟨t, by omega, by omega, ?_⟩
                  rw [hφ, show i' - C.st t = (i' - i) + (i - C.st t) by omega, pow_add]; ring
                · refine Or.inr ⟨fun t k hk => ?_, by rw [hφ, mul_zero]⟩
                  have := hnone t (i' - i + k) (by omega)
                  rwa [show i + (i' - i + k) = i' + k by omega] at this
            by_cases hjc : i + L ≤ c
            · have hmin : min (i + L) c = i + L := min_eq_left hjc
              have hj : max (i + L) a = i + L := by
                have := lt_of_lt_of_le hcond (min_le_left _ _); omega
              have ih := clip_tcompat C hac bs (i + L) hbs hcj
              rw [hj] at ih
              refine ⟨?_, ?_⟩
              · simp only [piece, TwCyl.TCompat]
                rw [← hi'def, ← hL'def]
                refine ⟨hpiece.1, hpiece.2.1, hpiece.2.2, ?_⟩
                rw [hiL, hmin]; exact ih.1
              · simp only [piece, totLen, Blk.len]; rw [ih.2, ← hi'def]; omega
            · push Not at hjc
              have hnil := clip_nil_of_le b a c bs (i + L) hjc.le
              rw [hnil]
              refine ⟨?_, ?_⟩
              · simp only [piece, TwCyl.TCompat]
                rw [← hi'def, ← hL'def]
                exact ⟨hpiece.1, hpiece.2.1, hpiece.2.2, trivial⟩
              · simp only [piece, totLen, Blk.len]; rw [← hi'def, min_eq_right hjc.le, add_zero]
      · simp only [clip, if_neg hcond]
        have hbs : C.TCompat b (i + B.len) bs := by
          cases B with
          | pres => exact h.2
          | seg L φ => exact h.2.2.2
        by_cases hjc : i + B.len ≤ c
        · have hmax : max i a = max (i + B.len) a := by
            have : min (i + B.len) c = i + B.len := min_eq_left hjc
            rw [this] at hcond; push Not at hcond; omega
          rw [hmax]; exact clip_tcompat C hac bs (i + B.len) hbs hcj
        · push Not at hjc
          rw [clip_nil_of_le b a c bs (i + B.len) hjc.le]
          have : min (i + B.len) c = c := min_eq_right hjc.le
          rw [this] at hcond; push Not at hcond
          exact ⟨trivial, by simp only [totLen]; omega⟩

/-- Number of block starts strictly inside `(a, c)`. -/
def startsIn (a c : ℕ) : ℕ → List Blk → ℕ
  | _, [] => 0
  | i, B :: bs => (if a < i ∧ i < c then 1 else 0) + startsIn a c (i + B.len) bs

theorem length_clip_le (b a c : ℕ) : ∀ (bs : List Blk) (i : ℕ),
    (clip b a c i bs).length ≤ startsIn a c i bs + (if i ≤ a then 1 else 0)
  | [], i => by simp [clip, startsIn]
  | B :: bs, i => by
      have ih := length_clip_le b a c bs (i + B.len)
      by_cases hcond : max i a < min (i + B.len) c
      · simp only [clip, if_pos hcond, List.length_cons, startsIn]
        have h1 : max i a < i + B.len := lt_of_lt_of_le hcond (min_le_left _ _)
        have h2 : max i a < c := lt_of_lt_of_le hcond (min_le_right _ _)
        have hj : ¬ (i + B.len ≤ a) := by omega
        rw [if_neg hj] at ih
        by_cases hia : i ≤ a
        · rw [if_pos hia, if_neg (by omega)]; omega
        · rw [if_neg hia, if_pos ⟨by omega, by omega⟩]; omega
      · simp only [clip, if_neg hcond, startsIn]
        by_cases hia : i ≤ a
        · rw [if_pos hia, if_neg (by omega)]
          split_ifs at ih <;> omega
        · rw [if_neg hia]
          have hj : ¬ (i + B.len ≤ a) := by omega
          rw [if_neg hj] at ih
          split_ifs <;> omega

/-- Disjoint consecutive windows `(s + j m, s + (j+1) m)` share no block start; all their starts
lie strictly inside `(s, s + J m)`. -/
theorem sum_startsIn_le (s m J : ℕ) : ∀ (bs : List Blk) (i : ℕ),
    ∑ j ∈ range J, startsIn (s + j * m) (s + (j + 1) * m) i bs ≤ startsIn s (s + J * m) i bs
  | [], i => by simp [startsIn]
  | B :: bs, i => by
      simp only [startsIn, sum_add_distrib]
      have ih := sum_startsIn_le s m J bs (i + B.len)
      have hone : ∑ j ∈ range J, (if s + j * m < i ∧ i < s + (j + 1) * m then 1 else 0) ≤
          (if s < i ∧ i < s + J * m then 1 else 0) := by
        rw [sum_boole]
        by_cases hin : s < i ∧ i < s + J * m
        · rw [if_pos hin]
          apply card_le_one.2
          intro j1 hj1 j2 hj2
          simp only [mem_filter] at hj1 hj2
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with h | h
          · have : (j1 + 1) * m ≤ j2 * m := Nat.mul_le_mul_right m h
            omega
          · have : (j2 + 1) * m ≤ j1 * m := Nat.mul_le_mul_right m h
            omega
        · rw [if_neg hin]
          have hemp : (range J).filter (fun j => s + j * m < i ∧ i < s + (j + 1) * m) = ∅ := by
            rw [filter_eq_empty_iff]
            intro j hj hji
            apply hin
            have : (j + 1) * m ≤ J * m := Nat.mul_le_mul_right m (mem_range.mp hj)
            constructor <;> nlinarith [Nat.zero_le (j * m)]
          simp [hemp]
      omega

theorem startsIn_le_length (a c : ℕ) : ∀ (bs : List Blk) (i : ℕ), startsIn a c i bs ≤ bs.length
  | [], _ => le_refl _
  | B :: bs, i => by
      simp only [startsIn, List.length_cons]
      have := startsIn_le_length a c bs (i + B.len)
      split_ifs <;> omega

/-- `segW` of every block of a list of total length `M` is at most `3 + M log b`. -/
theorem prod_segW_le {b : ℕ} (hb : 1 ≤ b) (M : ℕ) : ∀ bs : List Blk, totLen bs ≤ M →
    (bs.map (segW b)).prod ≤ (3 + (M : ℝ) * Real.log b) ^ bs.length
  | [], _ => by simp
  | B :: bs, h => by
      simp only [totLen] at h
      have hlog : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb)
      have hM : 1 ≤ 3 + (M : ℝ) * Real.log b := by nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
      have ih := prod_segW_le hb M bs (by omega)
      have hB : segW b B ≤ 3 + (M : ℝ) * Real.log b := by
        cases B with
        | pres => simp only [segW]; linarith
        | seg L φ =>
            simp only [segW]; simp only [Blk.len] at h
            have : (L : ℝ) ≤ M := by exact_mod_cast (by omega : L ≤ M)
            nlinarith
      have hB0 : 0 ≤ segW b B := by
        cases B with
        | pres => simp [segW]
        | seg L φ => simp only [segW]; positivity
      have hprod0 : 0 ≤ (bs.map (segW b)).prod := segW_prod_nonneg hb bs
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
      calc segW b B * (bs.map (segW b)).prod
          ≤ (3 + (M : ℝ) * Real.log b) * (3 + (M : ℝ) * Real.log b) ^ bs.length :=
            mul_le_mul hB ih hprod0 (by linarith)
        _ = _ := by ring

theorem npres_le_length : ∀ bs : List Blk, npres bs ≤ bs.length
  | [] => le_refl _
  | .pres :: bs => by simp only [npres, List.length_cons]; have := npres_le_length bs; omega
  | .seg _ _ :: bs => by simp only [npres, List.length_cons]; have := npres_le_length bs; omega

/-- The prescribed positions of a window are the `pres` blocks of a compatible window list. -/
theorem card_winZ_le (C : TwCyl) {b : ℕ} (hd : C.Disj) (s0 : ℕ) (bs : List Blk)
    (hbs : C.TCompat b s0 bs) :
    (winZ C.Z s0 (totLen bs)).card ≤ npres bs := by
  have hP := C.pcompat_of_tcompat hd bs s0 hbs
  have hc := card_Z_eq_npres b C.Z (C.θ b) bs s0 hP
  rw [← hc]
  have himg : (winZ C.Z s0 (totLen bs)).image (fun k => s0 + k) =
      (Ico s0 (s0 + totLen bs)).filter (· ∈ C.Z) := by
    ext x; simp only [winZ, mem_image, mem_filter, mem_range, mem_Ico]
    constructor
    · rintro ⟨k, ⟨hk, hkZ⟩, rfl⟩; exact ⟨⟨by omega, by omega⟩, hkZ⟩
    · rintro ⟨⟨h1, h2⟩, hx⟩; exact ⟨x - s0, ⟨by omega, by rwa [Nat.add_sub_cancel' h1]⟩, by omega⟩
  rw [← himg, card_image_of_injective _ (fun x y h => by simpa using h)]

/-- **A window meeting few blocks.** Among the `J` windows `[s + j m'', s + (j+1) m'')` inside
`[0, m)`, one has a compatible window list whose factor in lem:base-digits(ii) is at most
`8 (b (3 + m'' log b))^{1 + N/J}`, `N` the number of block starts strictly inside
`(s, s + J m'')`. -/
theorem exists_good_window (C : TwCyl) {b m : ℕ} (hb : 1 ≤ b) (hd : C.Disj) (bs : List Blk)
    (hbs : C.TCompat b 0 bs) (hlen : totLen bs = m) {s m'' J : ℕ} (hJ : 1 ≤ J)
    (hfit : s + J * m'' ≤ m) :
    ∃ (s0 : ℕ) (bs' : List Blk), s0 + m'' ≤ m ∧ C.TCompat b s0 bs' ∧ totLen bs' = m'' ∧
      8 * (b : ℝ) ^ (winZ C.Z s0 m'').card * (bs'.map (segW b)).prod ≤
        8 * ((b : ℝ) * (3 + (m'' : ℝ) * Real.log b)) ^ (1 + startsIn s (s + J * m'') 0 bs / J) := by
  -- pigeonhole on block starts
  have hsum := sum_startsIn_le s m'' J bs 0
  set Nint := startsIn s (s + J * m'') 0 bs with hNint
  obtain ⟨j, hjJ, hj⟩ : ∃ j < J, startsIn (s + j * m'') (s + (j + 1) * m'') 0 bs ≤ Nint / J := by
    by_contra hall
    push Not at hall
    have : ∑ j ∈ range J, (Nint / J + 1) ≤
        ∑ j ∈ range J, startsIn (s + j * m'') (s + (j + 1) * m'') 0 bs :=
      sum_le_sum fun j hj => hall j (mem_range.mp hj)
    rw [sum_const, card_range, smul_eq_mul] at this
    have h2 : Nint < J * (Nint / J + 1) := by
      have := Nat.lt_div_mul_add (a := Nint) (by omega : 0 < J)
      nlinarith [Nat.mul_comm (Nint / J) J]
    omega
  set a := s + j * m'' with ha
  set c := s + (j + 1) * m'' with hc
  clear_value a c
  have hac : a ≤ c := by rw [ha, hc]; nlinarith
  have hcm : c ≤ m := by
    rw [hc]; have : (j + 1) * m'' ≤ J * m'' := Nat.mul_le_mul_right m'' hjJ; omega
  have hcl := clip_tcompat C (b := b) hac bs 0 hbs (by omega)
  rw [show max 0 a = a by simp] at hcl
  have hca : c - a = m'' := by rw [hc, ha]; rw [add_mul, one_mul]; omega
  rw [hca] at hcl
  have h1 := length_clip_le b a c bs 0
  rw [if_pos (Nat.zero_le a)] at h1
  refine ⟨a, clip b a c 0 bs, by omega, hcl.1, hcl.2, ?_⟩
  set bs' := clip b a c 0 bs
  have hlen' : bs'.length ≤ 1 + Nint / J := by omega
  have hZ := card_winZ_le C hd a bs' hcl.1
  rw [hcl.2] at hZ
  have hnp := npres_le_length bs'
  have hW := prod_segW_le hb m'' bs' hcl.2.le
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hlog : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hM : 1 ≤ 3 + (m'' : ℝ) * Real.log b := by nlinarith [(Nat.cast_nonneg m'' : (0 : ℝ) ≤ m'')]
  have hbM : 1 ≤ (b : ℝ) * (3 + (m'' : ℝ) * Real.log b) := by nlinarith
  calc 8 * (b : ℝ) ^ (winZ C.Z a m'').card * (bs'.map (segW b)).prod
      ≤ 8 * (b : ℝ) ^ bs'.length * (3 + (m'' : ℝ) * Real.log b) ^ bs'.length := by
        apply mul_le_mul _ hW (segW_prod_nonneg hb bs') (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (hZ.trans hnp)) (by norm_num)
    _ = 8 * ((b : ℝ) * (3 + (m'' : ℝ) * Real.log b)) ^ bs'.length := by rw [mul_pow]; ring
    _ ≤ 8 * ((b : ℝ) * (3 + (m'' : ℝ) * Real.log b)) ^ (1 + Nint / J) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbM hlen') (by norm_num)

/-- **Digital savings over reduced denominators, explicit form.** For a twisted cylinder with a
compatible block list `bs` covering `[0, m)`, a weight `wt ≥ 0` bounded by `w_k` on the `k`-th
dyadic range, block length `l` with `l ≥ log_b(u r0) + 2` below `U0`, and for each dyadic range
`J_k ≥ 1` windows of length `m_k` (with `4 U_k² ≤ b^{m_k}`) placed in `[s_k, s_k + J_k m_k) ⊆ [0,m)`:
`∑_u wt(u) ∑*_a |V_g(a/u)| ≤ (1-c_b)^ν ∑_{u<U0} wt(u) φ(u) + ∑_k w_k 8 (b(3+m_k log b))^{1+N_k/J_k}`, `N_k` the block starts inside `(s_k, s_k + J_k m_k)`,
with `ν = nblocks l bs` and `l (ν + nsegs bs) + npres bs ≥ m`. -/
theorem digital_savings_explicit (C : TwCyl) {b m : ℕ} (hb : 2 ≤ b) (hZ : C.Z ⊆ range m)
    (hd : C.Disj) {l : ℕ} (hl : 1 ≤ l) (bs : List Blk) (hbs : C.TCompat b 0 bs)
    (hlen : totLen bs = m)
    (wt : ℕ → ℝ) (hwt : ∀ u, 0 ≤ wt u) (Uset : Finset ℕ) {U0 : ℝ} (hU0 : 1 ≤ U0) (K : ℕ)
    (hUset : ∀ u ∈ Uset, 1 < u ∧ Nat.Coprime u b ∧ ¬ (u ∣ C.r0))
    (hlow : ∀ u ∈ Uset, (u : ℝ) < U0 → Real.logb b ((u : ℝ) * (C.r0 : ℝ)) + 2 ≤ (l : ℝ))
    (htop : ∀ u ∈ Uset, (u : ℝ) < U0 * 2 ^ K)
    (w : ℕ → ℝ) (hw0 : ∀ k, 0 ≤ w k)
    (hw : ∀ k < K, ∀ u ∈ Uset, dyU U0 k ≤ u → (u : ℝ) < 2 * dyU U0 k → wt u ≤ w k)
    (sk mk Jk : ℕ → ℕ) (hJ : ∀ k < K, 1 ≤ Jk k) (hfit : ∀ k < K, sk k + Jk k * mk k ≤ m)
    (hUm : ∀ k < K, 4 * dyU U0 k ^ 2 ≤ (b : ℝ) ^ mk k) :
    m ≤ l * (nblocks l bs + nsegs bs) + npres bs ∧
    ∑ u ∈ Uset, wt u * redSum C b m u ≤
      (1 - cb b) ^ nblocks l bs *
          ∑ u ∈ Uset.filter (fun u : ℕ => (u : ℝ) < U0), wt u * (u.totient : ℝ) +
        ∑ k ∈ range K, w k *
          (8 * ((b : ℝ) * (3 + (mk k : ℝ) * Real.log b)) ^
            (1 + startsIn (sk k) (sk k + Jk k * mk k) 0 bs / Jk k)) := by
  refine digital_savings_of_segments C hb hZ hd hl bs hbs hlen wt hwt Uset hU0 K hUset hlow htop
    w _ hw0 hw (fun k hk => ?_)
  obtain ⟨s0, bs', h1, h2, h3, h4⟩ :=
    exists_good_window C (by omega) hd bs hbs hlen (hJ k hk) (hfit k hk)
  exact ⟨s0, mk k, bs', h1, h3 ▸ hUm k hk, h2, h3, h4⟩

end DigitSums.H1.P1B1.WindowClip

#print axioms DigitSums.H1.P1B1.WindowClip.clip_tcompat
#print axioms DigitSums.H1.P1B1.WindowClip.length_clip_le
#print axioms DigitSums.H1.P1B1.WindowClip.sum_startsIn_le
#print axioms DigitSums.H1.P1B1.WindowClip.card_winZ_le
#print axioms DigitSums.H1.P1B1.WindowClip.exists_good_window
#print axioms DigitSums.H1.P1B1.WindowClip.digital_savings_explicit
#print axioms DigitSums.H1.P1B1.WindowClip.startsIn_le_length
