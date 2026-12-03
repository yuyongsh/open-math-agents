import OMAReductions.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.IntervalCases

-- Reduction Arxiv.2110.04263.multiplicative_persistence_conjecture.R1.H2.R2
-- Credit: @yuyongsh

/-! For twelve or more factors of five, a congruence on the exponents rules out
all but one of 2048 residue classes by the second digit product. The odd-digit
suffix 773193359375 appeared in the earlier desk note 470826 by @zipzagster.
The proof establishes uniqueness, treats shorter numbers, and identifies the
remaining exponents using the order of 3 modulo 4096. -/

namespace OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H2_R2

open Arxiv.«2110.04263»

private theorem odd_places_tail {k n : ℕ}
    (h : ∀ i < k + 1, (n / 10 ^ i) % 2 = 1) :
    ∀ i < k, (n / 10 / 10 ^ i) % 2 = 1 := by
  intro i hi
  simpa only [Nat.div_div_eq_div_mul, pow_succ'] using h (i + 1) (by omega)

/-- On odd-digit suffixes, agreement modulo `5^k` forces agreement modulo `10^k`. -/
theorem suffix_unique {k n m : ℕ} (hn : ∀ i < k, (n / 10 ^ i) % 2 = 1)
    (hm : ∀ i < k, (m / 10 ^ i) % 2 = 1)
    (h : n ≡ m [MOD 5 ^ k]) : n ≡ m [MOD 10 ^ k] := by
  induction k generalizing n m with
  | zero =>
    change n % 1 = m % 1
    omega
  | succ k ih =>
    have hn₀ : n % 2 = 1 := by simpa using hn 0 (Nat.zero_lt_succ _)
    have hm₀ : m % 2 = 1 := by simpa using hm 0 (Nat.zero_lt_succ _)
    have h₅ : n ≡ m [MOD 5] := h.of_dvd (by
      rw [pow_succ]
      exact dvd_mul_left _ _)
    have hlast : n % 10 = m % 10 := by
      change n % 5 = m % 5 at h₅
      omega
    have hsum : n % 10 + 10 * (n / 10) ≡ m % 10 + 10 * (m / 10)
        [MOD 5 ^ (k + 1)] := by simpa only [Nat.mod_add_div] using h
    rw [← hlast] at hsum
    have hprod := Nat.ModEq.add_left_cancel' (n % 10) hsum
    have hscaled : 5 * (2 * (n / 10)) ≡ 5 * (2 * (m / 10)) [MOD 5 * 5 ^ k] := by
      simpa only [← Nat.mul_assoc, show 5 * 2 = 10 by decide, pow_succ'] using hprod
    have hpair := Nat.ModEq.mul_left_cancel' (by decide : (5 : ℕ) ≠ 0) hscaled
    have hcop : Nat.Coprime (5 ^ k) 2 := (by decide : Nat.Coprime 5 2).pow_left k
    have htail := Nat.ModEq.cancel_left_of_coprime hcop hpair
    have hout := (ih (odd_places_tail hn) (odd_places_tail hm) htail).mul_left' 10
    have hrestore : n % 10 + 10 * (n / 10) ≡ m % 10 + 10 * (m / 10)
        [MOD 10 * 10 ^ k] := by
      rw [← hlast]
      exact hout.add_left _
    simpa only [Nat.mod_add_div, pow_succ'] using hrestore

private theorem digitProduct_pos_input {n : ℕ} (hn : 0 < n) :
    digitProduct n = (Nat.digits 10 n).prod := by
  cases n with
  | zero => omega
  | succ _ => rfl

theorem suffix_of_odd_product {k n : ℕ} (hsize : 10 ^ k ≤ n)
    (hp : Odd ((Nat.digits 10 n).prod)) : ∀ i < k, (n / 10 ^ i) % 2 = 1 := by
  induction k generalizing n with
  | zero => intro i hi; omega
  | succ k ih =>
    have hdiv : 10 ^ k ≤ n / 10 := (Nat.le_div_iff_mul_le (by decide)).2
      (by simpa only [pow_succ] using hsize)
    have hn : 0 < n := lt_of_lt_of_le (by positivity) hsize
    rw [Nat.digits_def' (by decide : 1 < 10) hn, List.prod_cons, Nat.odd_mul] at hp
    have hu := Nat.odd_iff.mp hp.1
    intro i hi
    cases i with
    | zero => simp only [pow_zero, Nat.div_one]; omega
    | succ i =>
      simpa only [Nat.div_div_eq_div_mul, pow_succ'] using ih hdiv hp.2 i (by omega)

private theorem five_dvd_digitProduct {n : ℕ} (hn : 5 ∣ n) : 5 ∣ digitProduct n := by
  cases n with
  | zero => simp [digitProduct]
  | succ n =>
    rw [digitProduct, Nat.digits_def' (by decide : 1 < 10) (Nat.succ_pos _), List.prod_cons]
    exact dvd_mul_of_dvd_left (by omega : 5 ∣ (n + 1) % 10) _

private theorem product_zero_of_ten_dvd {n : ℕ} (hn : 10 ∣ n) : digitProduct n = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [digitProduct, Nat.digits_def' (by decide : 1 < 10) (Nat.succ_pos _),
      List.prod_cons, Nat.mod_eq_zero_of_dvd hn, Nat.zero_mul]

/-- If an odd-digit suffix represents `5^k * r`, any sufficiently large cofactor
outside the residue class of `r` modulo `2^k` reaches zero in at most two steps. -/
theorem cofactor_filter {k q r : ℕ} (hk : 0 < k) (hsize : 2 ^ k ≤ q)
    (hr : ∀ i < k, (5 ^ k * r / 10 ^ i) % 2 = 1) (hne : ¬ q ≡ r [MOD 2 ^ k]) :
    digitProduct (digitProduct (5 ^ k * q)) = 0 := by
  have hbase : (10 : ℕ) ^ k = 5 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have hlen : 10 ^ k ≤ 5 ^ k * q := by rw [hbase]; exact Nat.mul_le_mul_left _ hsize
  have hpos : 0 < 5 ^ k * q := lt_of_lt_of_le (by positivity) hlen
  have hq₀ : 5 ^ k * q ≡ 0 [MOD 5 ^ k] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hr₀ : 5 ^ k * r ≡ 0 [MOD 5 ^ k] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hnot : ¬ Odd (digitProduct (5 ^ k * q)) := by
    intro hodd
    rw [digitProduct_pos_input hpos] at hodd
    have heq := suffix_unique (suffix_of_odd_product hlen hodd) hr (hq₀.trans hr₀.symm)
    rw [hbase] at heq
    exact hne (Nat.ModEq.mul_left_cancel' (by positivity : 5 ^ k ≠ 0) heq)
  have hf : 5 ∣ digitProduct (5 ^ k * q) :=
    five_dvd_digitProduct (dvd_mul_of_dvd_left (dvd_pow_self 5 (Nat.ne_of_gt hk)) q)
  rw [Nat.odd_iff] at hnot
  apply product_zero_of_ten_dvd
  omega

/-- The unique potentially surviving odd residue modulo 4096 is 3167.
The witness is `5^12 * 3167 = 773193359375`. -/
private theorem twelve_places_large {q : ℕ} (hsize : 4096 ≤ q) (hne : q % 4096 ≠ 3167) :
    digitProduct (digitProduct (5 ^ 12 * q)) = 0 := by
  apply cofactor_filter (k := 12) (r := 3167) (by decide)
  · exact hsize
  · intro i hi
    interval_cases i <;> decide
  · simpa [Nat.ModEq] using hne

private theorem eight_places {q : ℕ} (hq : 0 < q) (hm : q % 256 ≠ 95) :
    digitProduct (digitProduct (5 ^ 12 * q)) = 0 := by
  rw [show (5 : ℕ) ^ 12 * q = 5 ^ 8 * (625 * q) by ring]
  apply cofactor_filter (k := 8) (r := 239) (by decide)
  · change 256 ≤ 625 * q
    omega
  · intro i hi
    interval_cases i <;> decide
  · intro h
    have heq : 625 * q ≡ 625 * 95 [MOD 256] := h.trans (by decide)
    exact hm (Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 256 625 = 1) heq)

private theorem eleven_places {q : ℕ} (hq : 410 ≤ q) (hm : q % 2048 ≠ 1119) :
    digitProduct (digitProduct (5 ^ 12 * q)) = 0 := by
  rw [show (5 : ℕ) ^ 12 * q = 5 ^ 11 * (5 * q) by ring]
  apply cofactor_filter (k := 11) (r := 1499) (by decide)
  · change 2048 ≤ 5 * q
    omega
  · intro i hi
    interval_cases i <;> decide
  · intro h
    have heq : 5 * q ≡ 5 * 1119 [MOD 2048] := h.trans (by decide)
    exact hm (Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 2048 5 = 1) heq)

/-- The eight- and eleven-place tests leave four small cofactors to compute. -/
theorem small_cofactors {q : ℕ} (hq : q < 4096) :
    digitProduct (digitProduct (5 ^ 12 * q)) = 0 := by
  by_cases hz : q = 0
  · subst q
    simp [digitProduct_zero]
  by_cases h₈ : q % 256 = 95
  · by_cases hshort : q < 410
    · have hcases : q = 95 ∨ q = 351 := by omega
      rcases hcases with rfl | rfl <;> norm_num [digitProduct]
    · by_cases h₁₁ : q % 2048 = 1119
      · have hcases : q = 1119 ∨ q = 3167 := by omega
        rcases hcases with rfl | rfl <;> norm_num [digitProduct]
      · exact eleven_places (by omega) h₁₁
  · exact eight_places (by omega) h₈

/-- This residue test works at every cofactor size, including all shorter numbers. -/
theorem twelve_places {q : ℕ} (hne : q % 4096 ≠ 3167) :
    digitProduct (digitProduct (5 ^ 12 * q)) = 0 := by
  by_cases hq : q < 4096
  · exact small_cofactors hq
  · exact twelve_places_large (by omega) hne

/-- Application to the exponent family in the assigned persistence problem. -/
theorem seed_two_steps (b e d : ℕ)
    (hne : (3 ^ b * 5 ^ e * 7 ^ d) % 4096 ≠ 3167) :
    digitProduct (digitProduct (3 ^ b * 5 ^ (e + 12) * 7 ^ d)) = 0 := by
  have hs : 3 ^ b * 5 ^ (e + 12) * 7 ^ d = 5 ^ 12 * (3 ^ b * 5 ^ e * 7 ^ d) := by
    rw [pow_add]
    ring
  rw [hs]
  exact twelve_places hne

theorem seed_tenth_iterate (b e d : ℕ)
    (hne : (3 ^ b * 5 ^ e * 7 ^ d) % 4096 ≠ 3167) :
    (digitProduct^[10]) (3 ^ b * 5 ^ (e + 12) * 7 ^ d) = 0 := by
  change (digitProduct^[8 + 2]) _ = 0
  rw [Function.iterate_add_apply]
  change (digitProduct^[8]) (digitProduct (digitProduct _)) = 0
  rw [seed_two_steps b e d hne]
  norm_num [Function.iterate_succ_apply, digitProduct_zero]

private theorem three_pow_eight (a : ℕ) :
    (3 : ZMod 8) ^ a = 1 ∨ (3 : ZMod 8) ^ a = 3 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ]
    rcases ih with h | h
    · exact Or.inr (by simp [h])
    · exact Or.inl (by rw [h]; decide)

private theorem three_pow_ne_3167 (a : ℕ) : (3 : ZMod 4096) ^ a ≠ 3167 := by
  intro h
  have hnat : (3 : ℕ) ^ a ≡ 3167 [MOD 4096] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h)
  have h8 := hnat.of_dvd (by decide : 8 ∣ 4096)
  have h8' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h8
  have hseven : (3 : ZMod 8) ^ a = 7 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, show (3167 : ZMod 8) = 7 by decide] using h8'
  rcases three_pow_eight a with h₁ | h₃
  · exact (by decide : (1 : ZMod 8) ≠ 7) (h₁.symm.trans hseven)
  · exact (by decide : (3 : ZMod 8) ≠ 7) (h₃.symm.trans hseven)

private theorem pow_three_residue (k r : ℕ) (h : (3 ^ k : ℕ) % 4096 = r % 4096) :
    (3 : ZMod 4096) ^ k = (r : ZMod 4096) := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    (ZMod.natCast_eq_natCast_iff' (3 ^ k) r 4096).mpr h

private theorem three_512 : (3 : ZMod 4096) ^ 512 = 2049 := by
  rw [show (512 : ℕ) = 128 * 4 by decide, pow_mul, pow_three_residue 128 2561 (by decide)]
  decide

private theorem three_1024 : (3 : ZMod 4096) ^ 1024 = 1 := by
  rw [show (1024 : ℕ) = 512 * 2 by decide, pow_mul, three_512]
  decide

private theorem signed_power (b e d : ℕ) :
    (3 : ZMod 4096) ^ b * 5 ^ e * 7 ^ d =
      (-1) ^ (e + d) * 3 ^ (b + 267 * e + 174 * d) := by
  have h₅ : (5 : ZMod 4096) = (-1) * 3 ^ 267 := by
    rw [show (267 : ℕ) = 128 * 2 + 11 by decide, pow_add, pow_mul,
      pow_three_residue 128 2561 (by decide)]
    decide
  have h₇ : (7 : ZMod 4096) = (-1) * 3 ^ 174 := by
    rw [pow_three_residue 174 4089 (by decide)]
    decide
  simp only [h₅, h₇, mul_pow, pow_add, pow_mul]
  generalize (3 : ZMod 4096) ^ 267 = x
  generalize (3 : ZMod 4096) ^ 174 = y
  ring

private theorem order_three : orderOf (3 : ZMod 4096) = 1024 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime_pow (p := 2) (n := 9)
  · change (3 : ZMod 4096) ^ 512 ≠ 1
    rw [three_512]
    decide
  · exact three_1024

/-- Exactly one exponent residue in 1024 is left for each permitted parity of `d`
at fixed `e`. The other parity of `d` gives no exceptional exponents. -/
theorem exponent_class (b e d : ℕ) :
    (3 ^ b * 5 ^ e * 7 ^ d) % 4096 = 3167 ↔
    Odd (e + d) ∧ (b + 267 * e + 174 * d) % 1024 = 136 := by
  have cast_iff : (3 ^ b * 5 ^ e * 7 ^ d : ℕ) % 4096 = 3167 ↔
      (3 : ZMod 4096) ^ b * 5 ^ e * 7 ^ d = 3167 := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (ZMod.natCast_eq_natCast_iff' (3 ^ b * 5 ^ e * 7 ^ d) 3167 4096).symm
  have target : (3167 : ZMod 4096) = -(3 ^ 136) := by
    rw [pow_three_residue 136 929 (by decide)]
    decide
  have hf : IsOfFinOrder (3 : ZMod 4096) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨1024, by decide, three_1024⟩
  rw [cast_iff, signed_power]
  constructor
  · intro h
    have ho : Odd (e + d) := by
      rcases Nat.even_or_odd (e + d) with he | ho
      · rw [he.neg_one_pow, one_mul] at h
        exact False.elim (three_pow_ne_3167 _ h)
      · exact ho
    rw [ho.neg_one_pow, neg_one_mul, target] at h
    have hl := hf.pow_eq_pow_iff_modEq.mp (neg_inj.mp h)
    rw [order_three] at hl
    exact ⟨ho, hl⟩
  · rintro ⟨ho, hl⟩
    have hpow : (3 : ZMod 4096) ^ (b + 267 * e + 174 * d) = 3 ^ 136 :=
      hf.pow_eq_pow_iff_modEq.mpr (by rw [order_three]; exact hl)
    rw [ho.neg_one_pow, neg_one_mul, hpow, target]

/-- Cases with between one and eleven factors of five. -/
def H1 : Prop :=
  ∀ b c d : ℕ, c < 11 →
    (digitProduct^[10]) (3 ^ b * 5 ^ (c + 1) * 7 ^ d) < 10

/-- For at least twelve factors of five, only these exponent classes remain. -/
def H2 : Prop :=
  ∀ b e d : ℕ, Odd (e + d) → (b + 267 * e + 174 * d) % 1024 = 136 →
    (digitProduct^[10]) (3 ^ b * 5 ^ (e + 12) * 7 ^ d) < 10

theorem main : H1 → H2 → OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1.H2 := by
  intro low high b c d
  by_cases hc : c < 11
  · exact low b c d hc
  · have he : c + 1 = (c - 11) + 12 := by omega
    rw [he]
    by_cases hr : (3 ^ b * 5 ^ (c - 11) * 7 ^ d) % 4096 = 3167
    · obtain ⟨parity, residue⟩ := (exponent_class b (c - 11) d).mp hr
      exact high b (c - 11) d parity residue
    · rw [seed_tenth_iterate b (c - 11) d hr]
      decide

end OMA.R_Arxiv_2110_04263_multiplicative_persistence_conjecture_R1_H2_R2
