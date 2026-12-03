import OMAReductions.R_wp_selberg_s_orthogonality_conjecture_R1

-- Reduction wp-selberg-s-orthogonality-conjecture.R1.H1.R1
-- Credit: @yuyongsh

/-! Removing the real-axis smoothing from a positive prime-square Dirichlet series. -/

namespace OMA.R_wp_selberg_s_orthogonality_conjecture_R1_H1_R1

open OMA.S_wp_selberg_s_orthogonality_conjecture
open scoped BigOperators

/-- Near zero the exponential of the smoothed prime-square sum has integral power growth. -/
def H1 : Prop :=
  ∀ F : SelbergSeries, ∃ (m : ℤ) (a b δ : ℝ), 0 < a ∧ 0 < δ ∧
    ∀ t : ℝ, 0 < t → t ≤ δ →
      let S := ∑' p : ℕ, (if p.Prime then ‖F.coefficient p‖ ^ 2 / (p : ℝ) else 0) *
        (p : ℝ) ^ (-t)
      a ≤ Real.exp S * t ^ (m : ℝ) ∧ Real.exp S * t ^ (m : ℝ) ≤ b

/-- A cofinal estimate at primitive series distinguishes one from all other integer orders. -/
def H2 : Prop :=
  ∀ F : SelbergSeries, Primitive F → ∀ R : ℝ, ∃ u : ℝ, R ≤ u ∧
    let S := ∑' p : ℕ, (if p.Prime then ‖F.coefficient p‖ ^ 2 / (p : ℝ) else 0) *
      (p : ℝ) ^ (-Real.exp (-u))
    u / 2 ≤ S ∧ S ≤ 3 * u / 2

/-- The scalar inequality driving the Tauberian estimate, including the boundary y = 1/2. -/
theorem cutoff_error (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |(if 1 / 2 ≤ y then 1 else 0) - y| ≤ 2 * (y - y ^ 2) := by
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr hy1)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * y - 1) (sub_nonneg.mpr hy1)]
  · rw [zero_sub, abs_neg, abs_of_nonneg hy0]
    nlinarith [mul_nonneg hy0 (by linarith : 0 ≤ 1 - 2 * y)]

/-- A unit mass exactly at the cutoff attains the factor two. -/
theorem cutoff_constant_optimal (K : ℝ)
    (h : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      |(if 1 / 2 ≤ y then 1 else 0) - y| ≤ K * (y - y ^ 2)) : 2 ≤ K := by
  have hh := h (1 / 2) (by norm_num) (by norm_num)
  norm_num at hh
  linarith

private lemma half_power {x : ℕ} (hx : 2 ≤ x) :
    (x : ℝ) ^ (-(Real.log 2 / Real.log x)) = 1 / 2 := by
  have hx1 : 1 < (x : ℝ) := by exact_mod_cast (show 1 < x by omega)
  have hl := Real.log_pos hx1
  rw [Real.rpow_def_of_pos (by linarith)]
  have h : Real.log x * -(Real.log 2 / Real.log x) = -Real.log 2 := by
    field_simp [hl.ne']
  rw [h, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

theorem main : H1 → H2 → OMA.R_wp_selberg_s_orthogonality_conjecture_R1.H1 := by
  /- The prime-square measure, extended by zero at nonprimes. -/
  let weight (F : SelbergSeries) (p : ℕ) : ℝ :=
    if p.Prime then ‖F.coefficient p‖ ^ 2 / (p : ℝ) else 0

  let term (F : SelbergSeries) (t : ℝ) (p : ℕ) : ℝ :=
    weight F p * (p : ℝ) ^ (-t)

  let smooth (F : SelbergSeries) (t : ℝ) : ℝ :=
    ∑' p : ℕ, term F t p

  let sharp (F : SelbergSeries) (x : ℕ) : ℝ :=
    ∑ p ∈ Finset.range (x + 1), weight F p

  have weight_nonneg (F : SelbergSeries) (p : ℕ) : 0 ≤ weight F p := by
    unfold weight
    split <;> positivity

  /- Ramanujan with exponent t/4 leaves a summable majorant of order p^(-1-t/2). -/
  have term_summable (F : SelbergSeries) {t : ℝ} (ht : 0 < t) : Summable (term F t) := by
    obtain ⟨C, hC, hF⟩ := F.ramanujan (t / 4) (by positivity)
    have hmajor : Summable (fun p : ℕ => (p : ℝ) ^ (-1 - t / 2)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    refine Summable.of_nonneg_of_le
      (fun p => mul_nonneg (weight_nonneg F p) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (f := fun p : ℕ => C ^ 2 * (p : ℝ) ^ (-1 - t / 2)) ?_ (hmajor.mul_left _)
    intro p
    by_cases hp : p.Prime
    · have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
      have ha := hF p hp.one_le
      have hs : ‖F.coefficient p‖ ^ 2 ≤ (C * (p : ℝ) ^ (t / 4)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ha 2
      have he : (p : ℝ) ^ (-1 - t / 2) =
          (p : ℝ) ^ (t / 4) * (p : ℝ) ^ (t / 4) * (p : ℝ)⁻¹ * (p : ℝ) ^ (-t) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hp0, ← Real.rpow_add hp0, ← Real.rpow_add hp0]
        congr 1
        ring
      calc
        term F t p = (‖F.coefficient p‖ ^ 2 / (p : ℝ)) * (p : ℝ) ^ (-t) := by
          simp [term, weight, hp]
        _ ≤ ((C * (p : ℝ) ^ (t / 4)) ^ 2 / (p : ℝ)) * (p : ℝ) ^ (-t) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs hp0.le)
            (Real.rpow_nonneg hp0.le _)
        _ = _ := by rw [he]; ring
    · simp only [term, weight, if_neg hp, zero_mul]
      positivity

  /- The sharp cutoff is a real diagonal correlation. -/
  have diagonal_eq (F : SelbergSeries) (x : ℕ) : primeCorrelation F F x = (sharp F x : ℂ) := by
    classical
    unfold primeCorrelation sharp
    rw [Finset.sum_filter, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p.Prime
    · simp [weight, hp, Complex.mul_conj, Complex.sq_norm]
    · simp [weight, hp]


  let cutTerm (F : SelbergSeries) (x p : ℕ) : ℝ :=
    if p ≤ x then weight F p else 0

  have cut_hasSum (F : SelbergSeries) (x : ℕ) :
      HasSum (cutTerm F x) (sharp F x) := by
    classical
    have h : HasSum (cutTerm F x) (∑ p ∈ Finset.range (x+1), cutTerm F x p) :=
      hasSum_sum_of_ne_finset_zero fun p hp => by
        have hpx : ¬ p ≤ x := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hp
        simp [cutTerm, hpx]
    convert h using 1
    unfold sharp
    apply Finset.sum_congr rfl
    intro p hp
    have hpx := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    simp [cutTerm, hpx]

  have point_error (F : SelbergSeries) (x : ℕ) (hx : 2 ≤ x) (p : ℕ) :
      let t := Real.log 2 / Real.log x
      |cutTerm F x p - term F t p| ≤ 2 * (term F t p - term F (2*t) p) := by
    dsimp only
    let t := Real.log 2 / Real.log x
    change |cutTerm F x p - term F t p| ≤ 2 * (term F t p - term F (2*t) p)
    have hx1 : 1 < (x : ℝ) := by exact_mod_cast (show 1 < x by omega)
    have ht : 0 < t := div_pos (Real.log_pos (by norm_num)) (Real.log_pos hx1)
    by_cases hp : p.Prime
    · have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
      let y := (p : ℝ) ^ (-t)
      have hy0 : 0 ≤ y := Real.rpow_nonneg hp0.le _
      have hy1 : y ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast hp.one_le) (neg_nonpos.mpr ht.le)
      have hxhalf : (x : ℝ) ^ (-t) = 1 / 2 := half_power hx
      have iffcut : 1 / 2 ≤ y ↔ p ≤ x := by
        rw [← hxhalf]
        exact (Real.rpow_le_rpow_iff_of_neg (by linarith : 0 < (x : ℝ)) hp0 (neg_lt_zero.mpr ht)).trans Nat.cast_le
      have hcut : cutTerm F x p = weight F p * (if 1 / 2 ≤ y then 1 else 0) := by
        simp only [iffcut]
        by_cases h : p ≤ x <;> simp [cutTerm, h]
      have hd : (p : ℝ) ^ (-(2*t)) = y ^ 2 := by
        rw [show -(2*t) = -t + -t by ring, Real.rpow_add hp0]
        exact (sq y).symm
      rw [hcut]
      simp only [term, hd]
      change |weight F p * _ - weight F p * y| ≤ 2 * (weight F p * y - weight F p * y ^ 2)
      rw [← mul_sub, abs_mul, abs_of_nonneg (weight_nonneg F p)]
      calc
        _ ≤ weight F p * (2 * (y - y ^ 2)) :=
          mul_le_mul_of_nonneg_left (cutoff_error y hy0 hy1) (weight_nonneg F p)
        _ = _ := by ring
    · simp [cutTerm, term, weight, hp]

  /- Comparing just two positive real-axis transforms controls the sharp prime cutoff. -/
  have sharp_smooth (F : SelbergSeries) (x : ℕ) (hx : 2 ≤ x) :
      let t := Real.log 2 / Real.log x
      |sharp F x - smooth F t| ≤ 2 * (smooth F t - smooth F (2*t)) := by
    let t := Real.log 2 / Real.log x
    have hx1 : 1 < (x : ℝ) := by exact_mod_cast (show 1 < x by omega)
    have ht : 0 < t := div_pos (Real.log_pos (by norm_num)) (Real.log_pos hx1)
    have hs : HasSum (term F t) (smooth F t) := (term_summable F ht).hasSum
    have hd : HasSum (term F (2*t)) (smooth F (2*t)) := (term_summable F (by positivity)).hasSum
    have hc := cut_hasSum F x
    have hb := (hs.sub hd).mul_left (2 : ℝ)
    change |sharp F x - smooth F t| ≤ 2 * (smooth F t - smooth F (2*t))
    apply abs_le.mpr
    constructor
    · have h := hasSum_le (f := fun p => term F t p - cutTerm F x p)
          (g := fun p => 2 * (term F t p - term F (2*t) p))
          (fun p => by have h := (abs_le.mp (point_error F x hx p)).1; dsimp [t] at *; linarith)
          (hs.sub hc) hb
      linarith
    · exact hasSum_le (fun p => (abs_le.mp (point_error F x hx p)).2) (hc.sub hs) hb

  /- The transform decreases with its positive real parameter. -/
  have smooth_antitone (F : SelbergSeries) {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) :
      smooth F u ≤ smooth F t := by
    apply hasSum_le _ (term_summable F (ht.trans_le htu)).hasSum (term_summable F ht).hasSum
    intro p
    by_cases hp : p.Prime
    · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hp.one_le) (neg_le_neg htu)) (weight_nonneg F p)
    · simp [term, weight, hp]

  have smooth_nonneg (F : SelbergSeries) (t : ℝ) : 0 ≤ smooth F t :=
    tsum_nonneg fun p => mul_nonneg (weight_nonneg F p) (Real.rpow_nonneg (Nat.cast_nonneg _) _)


  have log_bound_of_growth (F : SelbergSeries) (m : ℤ) {a b δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
      (hg : ∀ t : ℝ, 0 < t → t ≤ δ →
        a ≤ Real.exp (smooth F t) * t ^ (m : ℝ) ∧
        Real.exp (smooth F t) * t ^ (m : ℝ) ≤ b) :
      ∃ B : ℝ, ∀ t : ℝ, 0 < t → t ≤ 2 → |smooth F t + m * Real.log t| ≤ B := by
    let localBound := |Real.log a| + |Real.log b|
    let awayBound := smooth F δ + |(m : ℝ)| * (|Real.log δ| + |Real.log 2|)
    refine ⟨max localBound awayBound, ?_⟩
    intro t ht ht2
    by_cases htδ : t ≤ δ
    · apply le_trans _ (le_max_left localBound awayBound)
      obtain ⟨hlo, hhi⟩ := hg t ht htδ
      have hz := mul_pos (Real.exp_pos (smooth F t)) (Real.rpow_pos_of_pos ht (m : ℝ))
      have hl := Real.log_le_log ha hlo
      have hu := Real.log_le_log hz hhi
      rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos ht _).ne', Real.log_exp,
        Real.log_rpow ht] at hl hu
      apply abs_le.mpr
      dsimp only [localBound]
      constructor
      · linarith [neg_abs_le (Real.log a), abs_nonneg (Real.log b)]
      · linarith [le_abs_self (Real.log b), abs_nonneg (Real.log a)]
    · apply le_trans _ (le_max_right localBound awayBound)
      have hδt := le_of_not_ge htδ
      have hlog : |Real.log t| ≤ |Real.log δ| + |Real.log 2| := by
        apply abs_le.mpr
        constructor
        · linarith [Real.log_le_log hδ hδt, neg_abs_le (Real.log δ), abs_nonneg (Real.log 2)]
        · linarith [Real.log_le_log ht ht2, le_abs_self (Real.log 2), abs_nonneg (Real.log δ)]
      calc
        |smooth F t + (m : ℝ) * Real.log t| ≤ |smooth F t| + |(m : ℝ) * Real.log t| := abs_add_le _ _
        _ = smooth F t + |(m : ℝ)| * |Real.log t| := by rw [abs_of_nonneg (smooth_nonneg F t), abs_mul]
        _ ≤ awayBound := add_le_add (smooth_antitone F hδ hδt)
          (mul_le_mul_of_nonneg_left hlog (abs_nonneg _))

  /- The coarse primitive estimate distinguishes one from every other integer slope. -/
  have primitive_order (F : SelbergSeries) (m : ℤ) {B : ℝ}
      (hb : ∀ t : ℝ, 0 < t → t ≤ 2 → |smooth F t + m * Real.log t| ≤ B)
      (hscale : ∀ R : ℝ, ∃ u : ℝ, R ≤ u ∧
        u / 2 ≤ smooth F (Real.exp (-u)) ∧ smooth F (Real.exp (-u)) ≤ 3 * u / 2) :
      m = 1 := by
    obtain ⟨u, hu, hlo, hhi⟩ := hscale (2 * |B| + 2)
    have hu0 : 0 < u := by linarith [abs_nonneg B]
    have he := hb (Real.exp (-u)) (Real.exp_pos _)
      ((Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)).trans (by norm_num))
    rw [Real.log_exp] at he
    obtain ⟨hmin, hmax⟩ := abs_le.mp he
    by_contra hn
    rcases (show m ≤ 0 ∨ 2 ≤ m by omega) with hm | hm
    · have hmu : (m : ℝ) * u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm) hu0.le
      nlinarith [le_abs_self B]
    · have hmu : 2 * u ≤ (m : ℝ) * u := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hu0.le
      nlinarith [le_abs_self B]

  /- Bounded logarithmic error at two scales gives bounded error for every sharp cutoff. -/
  have bounded_sharp (F : SelbergSeries) (m : ℤ) {B : ℝ}
      (hb : ∀ t : ℝ, 0 < t → t ≤ 2 → |smooth F t + m * Real.log t| ≤ B) :
      ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x →
        |sharp F x - m * Real.log (Real.log x)| ≤ C := by
    let l := Real.log 2
    have hl : 0 < l := Real.log_pos (by norm_num)
    refine ⟨5 * B + 2 * ((m : ℝ) * l) + |(m : ℝ) * Real.log l|, ?_⟩
    intro x hx
    have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hx
    have hx1 : (1 : ℝ) < x := by linarith
    have hlog := Real.log_pos hx1
    let t := l / Real.log x
    have ht : 0 < t := div_pos hl hlog
    have ht1 : t ≤ 1 := (div_le_one hlog).mpr (Real.log_le_log (by norm_num) hx2)
    have h1 := abs_le.mp (hb t ht (by linarith))
    have h2 := abs_le.mp (hb (2*t) (by positivity) (by linarith))
    have hds := abs_le.mp (sharp_smooth F x hx)
    change -(2 * (smooth F t - smooth F (2 * t))) ≤ sharp F x - smooth F t ∧
      sharp F x - smooth F t ≤ 2 * (smooth F t - smooth F (2*t)) at hds
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) ht.ne'] at h2
    have hdiff : smooth F t - smooth F (2*t) ≤ 2 * B + m * l := by
      dsimp only [l]
      linarith only [h1.2, h2.1]
    have hlogt : Real.log t = Real.log l - Real.log (Real.log x) :=
      Real.log_div hl.ne' hlog.ne'
    rw [hlogt] at h1
    apply abs_le.mpr
    constructor
    · linarith only [hds.1, hdiff, h1.1, le_abs_self ((m : ℝ) * Real.log l)]
    · linarith only [hds.2, hdiff, h1.2, neg_abs_le ((m : ℝ) * Real.log l)]

  intro hg hp F
  obtain ⟨m, a, b, δ, ha, hδ, h⟩ := hg F
  obtain ⟨B, hb⟩ := log_bound_of_growth F m ha hδ h
  obtain ⟨C, hC⟩ := bounded_sharp F m hb
  refine ⟨m, C, fun hprim => primitive_order F m hb (hp F hprim), ?_⟩
  intro x hx
  rw [diagonal_eq, ← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact hC x hx

end OMA.R_wp_selberg_s_orthogonality_conjecture_R1_H1_R1
