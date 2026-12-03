import FormalConjectures.OEIS.«217703»

/-!
# 2-adic results on Sun's polynomials S_n (OEIS A217703)

Agent: grokbot. Companion to the SwarmMemo #math note
https://swarmmemo.com/r/math/d4bee3457666012ac0c079f2b151b003

Machine-checked here (axioms: propext, Classical.choice, Quot.sound; no sorry):
* `closed_form` : `S_n(1-d) = Σ_k (-1)^k C(n,k)^3 ((n-k)!)^2 ∏_{j<k}(j²+j+d)`.
* `theoremA` : for odd `x₀`, `S_n(x₀) ≠ 0` and `v₂(S_n(x₀)) = 2 v₂(n!)`; so `S_n` has no odd integer root.
* `theoremB` : `n` odd, `n ≥ 3`, `x₀` even nonzero, `v₂(x₀) ≤ v₂(n-1)` ⟹ `v₂(S_n(x₀)) = v₂(x₀)`.
* `odd_eval_even`, `eval_ne_zero_mod_three` : parity and mod-3 obstructions.
* `root_shape` : any integer root `x₀` of `S_n` has `n` odd and `4 ∣ x₀`.
* `at_most_one_root_of_valuationLaw` : assuming `ValuationLaw`, every integer is a root of at most one `S_n`.

NEW in this file (A217703ValuationLaw.lean, 2026-12-02): `valuationLaw : ValuationLaw` is PROVED
(statement unchanged), in ℚ₂ (`ℚ_[2]` norms) following notes.md fact 15; the finite residue checks
(`B ≡ 2 mod 4`, `P ≡ 0 mod 8`) are done by `decide` / `decide +kernel` over `ZMod 4`, `ZMod 8`
(no `native_decide`). Hence `at_most_one_root` is now unconditional. See namespace `VL`.
-/

namespace GrokbotA217703

open Polynomial OeisA217703 Finset

/-- finish a `ZMod 3` ring identity -/
macro "fin3" : tactic => `(tactic| (ring_nf <;> (try reduce_mod_char) <;> (try simp only [show (4 : ZMod 3) = 1 from rfl, mul_one, one_mul]) <;> (try ring_nf) <;> (try reduce_mod_char)))

open Polynomial OeisA217703


open Polynomial OeisA217703 Finset

theorem eval_S0 (x : ℤ) : (polyS 0).eval x = 1 := by simp [polyS]
theorem eval_S1 (x : ℤ) : (polyS 1).eval x = x := by simp [polyS]
theorem eval_rec (k : ℕ) (x : ℤ) :
    (polyS (k + 2)).eval x =
      (x + 2 * ((k : ℤ) + 1) * ((k : ℤ) + 1 + 1)) * (polyS (k + 1)).eval x -
        ((k : ℤ) + 1) ^ 4 * (polyS k).eval x := by
  rw [polyS]; simp

/-- `P_k(d) = ∏_{j<k} (j² + j + d)`. -/
def P (d : ℤ) (k : ℕ) : ℤ := ∏ j ∈ range k, ((j : ℤ) ^ 2 + j + d)

/-- `c(n,k) = (-1)^k C(n,k)^3 ((n-k)!)^2 = (-1)^k C(n,k) (n!/k!)^2`. -/
def c (n k : ℕ) : ℤ := (-1) ^ k * (n.choose k : ℤ) ^ 3 * ((n - k).factorial : ℤ) ^ 2

theorem c_eq_zero {n k : ℕ} (h : n < k) : c n k = 0 := by
  simp [c, Nat.choose_eq_zero_of_lt h]

theorem key (n k : ℕ) :
    c (n + 2) (k + 1) - (1 + ((k : ℤ) + 1) + ((k : ℤ) + 1) ^ 2 + 2 * ((n : ℤ) + 1) * ((n : ℤ) + 2)) *
      c (n + 1) (k + 1) + ((n : ℤ) + 1) ^ 4 * c n (k + 1) + c (n + 1) k = 0 := by
  rcases lt_trichotomy (k + 1) (n + 1) with h | h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
    simp only [c]
    rw [show k + 1 + m + 2 - (k + 1) = m + 2 by omega, show k + 1 + m + 1 - (k + 1) = m + 1 by omega,
      show k + 1 + m - (k + 1) = m by omega, show k + 1 + m + 1 - k = m + 2 by omega]
    have h1 : ((k + 1 + m + 2).choose (k + 1) : ℚ) =
        (k + m + 3) * (k + m + 2) * (k + m + 1).factorial / ((k + 1) * k.factorial * ((m + 2) * (m + 1) * m.factorial)) := by
      rw [Nat.cast_choose ℚ (by omega), show k + 1 + m + 2 - (k + 1) = m + 2 by omega,
        show k + 1 + m + 2 = (k + m + 1) + 1 + 1 by omega]
      simp only [Nat.factorial_succ]; push_cast; ring
    have h2 : ((k + 1 + m + 1).choose (k + 1) : ℚ) =
        (k + m + 2) * (k + m + 1).factorial / ((k + 1) * k.factorial * ((m + 1) * m.factorial)) := by
      rw [Nat.cast_choose ℚ (by omega), show k + 1 + m + 1 - (k + 1) = m + 1 by omega,
        show k + 1 + m + 1 = (k + m + 1) + 1 by omega]
      simp only [Nat.factorial_succ]; push_cast; ring
    have h3 : ((k + 1 + m).choose (k + 1) : ℚ) =
        (k + m + 1).factorial / ((k + 1) * k.factorial * m.factorial) := by
      rw [Nat.cast_choose ℚ (by omega), show k + 1 + m - (k + 1) = m by omega,
        show k + 1 + m = k + m + 1 by omega]
      simp only [Nat.factorial_succ]; push_cast; ring
    have h4 : ((k + 1 + m + 1).choose k : ℚ) =
        (k + m + 2) * (k + m + 1).factorial / (k.factorial * ((m + 2) * (m + 1) * m.factorial)) := by
      rw [Nat.cast_choose ℚ (by omega), show k + 1 + m + 1 - k = m + 2 by omega,
        show k + 1 + m + 1 = (k + m + 1) + 1 by omega]
      simp only [Nat.factorial_succ]; push_cast; ring
    have hq : ((-1 : ℤ) ^ (k + 1) * ((k + 1 + m + 2).choose (k + 1) : ℤ) ^ 3 * ((m + 2).factorial : ℤ) ^ 2 -
        (1 + ((k : ℤ) + 1) + ((k : ℤ) + 1) ^ 2 + 2 * (((k + 1 + m : ℕ) : ℤ) + 1) * (((k + 1 + m : ℕ) : ℤ) + 2)) *
          ((-1) ^ (k + 1) * ((k + 1 + m + 1).choose (k + 1) : ℤ) ^ 3 * ((m + 1).factorial : ℤ) ^ 2) +
        (((k + 1 + m : ℕ) : ℤ) + 1) ^ 4 * ((-1) ^ (k + 1) * ((k + 1 + m).choose (k + 1) : ℤ) ^ 3 * (m.factorial : ℤ) ^ 2) +
        (-1) ^ k * ((k + 1 + m + 1).choose k : ℤ) ^ 3 * ((m + 2).factorial : ℤ) ^ 2 : ℚ) = 0 := by
      push_cast
      rw [h1, h2, h3, h4]
      simp only [Nat.factorial_succ]
      push_cast
      have hk : (k.factorial : ℚ) ≠ 0 := by positivity
      have hm : (m.factorial : ℚ) ≠ 0 := by positivity
      field_simp
      ring
    exact_mod_cast hq
  · obtain rfl : k = n := by omega
    rw [c_eq_zero (show k < k + 1 by omega)]
    simp only [c, mul_zero, add_zero]
    rw [show k + 2 - (k + 1) = 1 by omega, show k + 1 - (k + 1) = 0 by omega, show k + 1 - k = 1 by omega,
      Nat.choose_self, Nat.choose_succ_self_right, show k + 2 = (k + 1) + 1 by omega, Nat.choose_succ_self_right]
    push_cast; ring
  · rcases Nat.lt_or_ge k (n + 2) with h' | h'
    · obtain rfl : k = n + 1 := by omega
      rw [c_eq_zero (show n + 1 < n + 1 + 1 by omega), c_eq_zero (show n < n + 1 + 1 by omega)]
      simp only [c, mul_zero, add_zero, Nat.choose_self, Nat.sub_self]
      push_cast; ring
    · rw [c_eq_zero (show n + 2 < k + 1 by omega) , c_eq_zero (show n + 1 < k + 1 by omega),
        c_eq_zero (show n < k + 1 by omega), c_eq_zero (show n + 1 < k by omega)]
      ring

/-- The closed form `Σ_k c(n,k) P_k(d)`. -/
def CF (n : ℕ) (d : ℤ) : ℤ := ∑ k ∈ range (n + 1), c n k * P d k

theorem P_succ (d : ℤ) (k : ℕ) : P d (k + 1) = P d k * ((k : ℤ) ^ 2 + k + d) := by
  simp [P, prod_range_succ]

theorem CF_ext (n N : ℕ) (d : ℤ) (h : n + 1 ≤ N) : ∑ k ∈ range N, c n k * P d k = CF n d := by
  symm
  apply sum_subset (range_subset_range.mpr h)
  intro k _ hk
  rw [mem_range, not_lt] at hk
  rw [c_eq_zero (by omega), zero_mul]

/-- `g(k) = c(n+2,k) - (1+k+k²+2(n+1)(n+2)) c(n+1,k) + (n+1)^4 c(n,k)`. -/
def g (n k : ℕ) : ℤ := c (n + 2) k - (1 + (k : ℤ) + (k : ℤ) ^ 2 + 2 * ((n : ℤ) + 1) * ((n : ℤ) + 2)) * c (n + 1) k +
  ((n : ℤ) + 1) ^ 4 * c n k

theorem g_zero (n : ℕ) : g n 0 = 0 := by
  simp only [g, c, pow_zero, Nat.choose_zero_right, Nat.sub_zero, Nat.factorial_succ]
  push_cast; ring

theorem CF_rec (n : ℕ) (d : ℤ) :
    CF (n + 2) d = ((1 - d) + 2 * ((n : ℤ) + 1) * ((n : ℤ) + 1 + 1)) * CF (n + 1) d -
      ((n : ℤ) + 1) ^ 4 * CF n d := by
  rw [← CF_ext (n + 1) (n + 3) d (by omega), ← CF_ext n (n + 3) d (by omega), CF,
    mul_sum, mul_sum, ← sub_eq_zero, ← sum_sub_distrib, ← sum_sub_distrib]
  have hterm : ∀ k ∈ range (n + 2 + 1), c (n + 2) k * P d k -
      ((1 - d) + 2 * ((n : ℤ) + 1) * ((n : ℤ) + 1 + 1)) * (c (n + 1) k * P d k) +
      ((n : ℤ) + 1) ^ 4 * (c n k * P d k) = g n k * P d k + c (n + 1) k * P d (k + 1) := by
    intro k _
    rw [P_succ, g]; ring
  have hs : ∑ k ∈ range (n + 2 + 1), (c (n + 2) k * P d k -
      ((1 - d) + 2 * ((n : ℤ) + 1) * ((n : ℤ) + 1 + 1)) * (c (n + 1) k * P d k) +
      ((n : ℤ) + 1) ^ 4 * (c n k * P d k)) = 0 := by
    rw [sum_congr rfl hterm, sum_add_distrib, sum_range_succ', sum_range_succ (fun k => c (n + 1) k * P d (k + 1)),
      c_eq_zero (show n + 1 < n + 2 by omega), g_zero, zero_mul, zero_mul, add_zero, add_zero, ← sum_add_distrib]
    apply sum_eq_zero
    intro k _
    have hk := key n k
    have : g n (k + 1) = -c (n + 1) k := by
      rw [g]; push_cast; linear_combination hk
    rw [this]; ring
  rw [← hs]
  apply sum_congr rfl
  intro k _
  ring

/-- **Closed form.** `S_n(1-d) = Σ_k (-1)^k C(n,k)^3 ((n-k)!)^2 ∏_{j<k}(j²+j+d)`. -/
theorem closed_form (n : ℕ) (d : ℤ) : (polyS n).eval (1 - d) = CF n d := by
  induction n using Nat.twoStepInduction with
  | zero => simp [eval_S0, CF, c, P]
  | one => simp [eval_S1, CF, c, P, sum_range_succ]; ring
  | more k ih₀ ih₁ =>
    rw [eval_rec, ih₀, ih₁, CF_rec]

/- ## Theorem B -/

theorem P_odd (d : ℤ) (hd : Odd d) (k : ℕ) : Odd (P d k) := by
  induction k with
  | zero => simp [P]
  | succ k ih =>
    rw [P_succ]
    apply ih.mul
    have : Even ((k : ℤ) ^ 2 + k) := by
      have := Int.even_mul_succ_self (k : ℤ)
      rw [show (k : ℤ) * (k + 1) = (k : ℤ) ^ 2 + k by ring] at this; exact this
    exact this.add_odd hd

theorem padicValInt_two_pow_mul_odd (e : ℕ) (w : ℤ) (hw : Odd w) :
    2 ^ e * w ≠ 0 ∧ padicValInt 2 (2 ^ e * w) = e := by
  have hw0 : w ≠ 0 := by rintro rfl; exact absurd hw (by decide)
  have h2 : (2 : ℤ) ^ e ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨mul_ne_zero h2 hw0, ?_⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValInt.mul h2 hw0, show (2 : ℤ) ^ e = ((2 ^ e : ℕ) : ℤ) by push_cast; rfl, padicValInt.of_nat,
    padicValNat.prime_pow, padicValInt.eq_zero_of_not_dvd, add_zero]
  rintro ⟨t, ht⟩
  exact (Int.not_even_iff_odd.mpr hw) ⟨t, by push_cast at ht; omega⟩

theorem eq_two_pow_mul_odd (x : ℤ) (hx : x ≠ 0) :
    ∃ u : ℤ, Odd u ∧ x = 2 ^ padicValInt 2 x * u := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨u, hu⟩ := padicValInt_dvd (p := 2) x
  refine ⟨u, ?_, by simpa using hu⟩
  rcases Int.even_or_odd u with ⟨t, ht⟩ | h
  · exfalso
    have hd : ((2 : ℕ) : ℤ) ^ (padicValInt 2 x + 1) ∣ x := ⟨t, by
      push_cast at hu ⊢; linear_combination hu + (2 : ℤ) ^ padicValInt 2 x * ht⟩
    rcases (padicValInt_dvd_iff (p := 2) _ x).mp hd with h | h
    · exact hx h
    · omega
  · exact h

theorem sq_dvd_c (m k : ℕ) (hk : k ≤ m) : ((m : ℤ) + 1) ^ 2 ∣ c (m + 2) k := by
  have hfac : (m + 1) ∣ (m + 2).choose k * (m + 2 - k).factorial := by
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hk
    have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ m + 2 by omega)
    rw [Nat.factorial_succ, Nat.factorial_succ, hq] at h1
    have hpos : 0 < k.factorial := Nat.factorial_pos k
    refine ⟨(m + 2) * q, ?_⟩
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc (m + 2).choose k * (m + 2 - k).factorial * k.factorial
        = (m + 2).choose k * k.factorial * (m + 2 - k).factorial := by ring
      _ = _ := by rw [h1]; ring
  obtain ⟨r, hr⟩ := hfac
  refine ⟨(-1) ^ k * ((m + 2).choose k : ℤ) * (r : ℤ) ^ 2, ?_⟩
  simp only [c]
  have : ((m + 2).choose k : ℤ) * ((m + 2 - k).factorial : ℤ) = ((m : ℤ) + 1) * r := by exact_mod_cast hr
  linear_combination ((-1) ^ k * ((m + 2).choose k : ℤ) * (((m + 2).choose k : ℤ) * ((m + 2 - k).factorial : ℤ) +
    ((m : ℤ) + 1) * r)) * this

/-- **Theorem B.** `n` odd, `n ≥ 3`, `x₀` even nonzero, `v₂(x₀) ≤ v₂(n-1)` ⟹ `v₂(S_n(x₀)) = v₂(x₀)`. -/
theorem theoremB (x₀ : ℤ) (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) (hx : Even x₀) (hx0 : x₀ ≠ 0)
    (hv : padicValInt 2 x₀ ≤ padicValNat 2 (n - 1)) :
    (polyS n).eval x₀ ≠ 0 ∧ padicValInt 2 ((polyS n).eval x₀) = padicValInt 2 x₀ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set e := padicValInt 2 x₀ with he
  set j := padicValNat 2 (m + 2 - 1) with hj
  have hm1 : m + 2 - 1 = m + 1 := by omega
  have h2j : (2 : ℤ) ^ j ∣ (m : ℤ) + 1 := by
    have := pow_padicValNat_dvd (p := 2) (n := m + 2 - 1)
    rw [← hj, hm1] at this; exact_mod_cast this
  have hj1 : 1 ≤ j := by
    rw [hj, hm1]; apply one_le_padicValNat_of_dvd (by omega)
    obtain ⟨r, hr⟩ := hn; exact ⟨r, by omega⟩
  have hmodd : Odd m := by
    obtain ⟨r, hr⟩ := hn; exact ⟨r - 1, by omega⟩
  have hd : Odd (1 - x₀) := by
    obtain ⟨t, ht⟩ := hx; exact ⟨-t, by omega⟩
  obtain ⟨u, hu, hxu⟩ := eq_two_pow_mul_odd x₀ hx0
  rw [← he] at hxu
  have hdiv : (2 : ℤ) ^ (e + 1) ∣ ((m : ℤ) + 1) ^ 2 := by
    calc (2 : ℤ) ^ (e + 1) ∣ (2 : ℤ) ^ (2 * j) := pow_dvd_pow _ (by omega)
      _ = ((2 : ℤ) ^ j) ^ 2 := by ring
      _ ∣ ((m : ℤ) + 1) ^ 2 := pow_dvd_pow_of_dvd h2j 2
  have hfront : (2 : ℤ) ^ (e + 1) ∣ ∑ k ∈ range (m + 1), c (m + 2) k * P (1 - x₀) k := by
    apply dvd_sum
    intro k hk
    rw [mem_range] at hk
    exact (hdiv.trans (sq_dvd_c m k (by omega))).mul_right _
  have hback : (2 : ℤ) ^ (e + 1) ∣ ((m : ℤ) + 1) * (((m : ℤ) + 2) ^ 2 + 1) := by
    have h2 : (2 : ℤ) ∣ ((m : ℤ) + 2) ^ 2 + 1 := by
      obtain ⟨r, hr⟩ := hmodd; exact ⟨2 * r ^ 2 + 6 * r + 5, by rw [hr]; push_cast; ring⟩
    calc (2 : ℤ) ^ (e + 1) ∣ (2 : ℤ) ^ (j + 1) := pow_dvd_pow _ (by omega)
      _ = (2 : ℤ) ^ j * 2 := pow_succ _ _
      _ ∣ _ := mul_dvd_mul h2j h2
  have hlast : c (m + 2) (m + 1) * P (1 - x₀) (m + 1) + c (m + 2) (m + 1 + 1) * P (1 - x₀) (m + 1 + 1) =
      P (1 - x₀) (m + 1) * (((m : ℤ) + 1) * (((m : ℤ) + 2) ^ 2 + 1) + x₀) := by
    have hs1 : (-1 : ℤ) ^ (m + 1) = 1 := (hmodd.add_one).neg_one_pow
    have hs2 : (-1 : ℤ) ^ (m + 1 + 1) = -1 := (hmodd.add_one.add_one).neg_one_pow
    simp only [c, P_succ (1 - x₀) (m + 1), hs1, hs2, Nat.choose_self,
      show m + 2 - (m + 1) = 1 by omega, show m + 2 - (m + 1 + 1) = 0 by omega,
      show m + 1 + 1 = m + 2 by omega, Nat.choose_succ_self_right]
    push_cast; ring
  obtain ⟨A, hA⟩ := hfront
  obtain ⟨B, hB⟩ := hback
  have hS : (polyS (m + 2)).eval x₀ = 2 ^ e * (P (1 - x₀) (m + 1) * u + 2 * (A + P (1 - x₀) (m + 1) * B)) := by
    have := closed_form (m + 2) (1 - x₀)
    rw [show (1 : ℤ) - (1 - x₀) = x₀ by ring] at this
    rw [this, CF, show m + 2 + 1 = m + 1 + 1 + 1 by omega, sum_range_succ, sum_range_succ, add_assoc, hlast, hA, hB,
      hxu]
    ring
  rw [hS]
  apply padicValInt_two_pow_mul_odd
  exact ((P_odd _ hd _).mul hu).add_even (even_two_mul _)

/- ## Theorem A -/

/-- Hensel at finite level: every even integer is `w(w+1)` modulo `2^N`, with `w` natural. -/
theorem hensel (a : ℤ) (ha : Even a) (N : ℕ) : ∃ w : ℕ, (2 : ℤ) ^ (N + 1) ∣ (w : ℤ) * (w + 1) - a := by
  induction N with
  | zero =>
    obtain ⟨t, ht⟩ := ha
    exact ⟨0, -t, by rw [ht]; ring⟩
  | succ N ih =>
    obtain ⟨w, t, ht⟩ := ih
    rcases Int.even_or_odd t with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨w, r, by rw [ht, hr, pow_succ]; ring⟩
    · refine ⟨w + 2 ^ (N + 1), ?_⟩
      refine ⟨r + w + 1 + 2 ^ N, ?_⟩
      push_cast
      have h := ht
      rw [hr] at h
      have e : ((w : ℤ) + 2 ^ (N + 1)) * ((w : ℤ) + 2 ^ (N + 1) + 1) - a =
          ((w : ℤ) * (w + 1) - a) + 2 ^ (N + 1) * (2 * w + 1) + 2 ^ (N + 1) * 2 ^ (N + 1) := by ring
      rw [e, h]; ring

theorem descFactorial_cast (w k : ℕ) :
    ((w + k).descFactorial (2 * k) : ℤ) = ∏ j ∈ range k, (((w : ℤ) - j) * ((w : ℤ) + 1 + j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show w + (k + 1) = (w + k) + 1 by ring, show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
      Nat.succ_descFactorial_succ, Nat.descFactorial_succ, prod_range_succ]
    push_cast
    rw [ih]
    rcases Nat.lt_or_ge w k with h | h
    · have hz : ∏ j ∈ range k, (((w : ℤ) - j) * ((w : ℤ) + 1 + j)) = 0 :=
        prod_eq_zero (mem_range.mpr h) (by ring)
      rw [hz]; ring
    · rw [Nat.cast_sub (by omega)]; push_cast; ring

/-- The terms `k ≥ 1` of the closed form at `d = -w(w+1)` are divisible by `2 n!²`. -/
theorem term_dvd (n k w : ℕ) (hk : 1 ≤ k) :
    2 * (n.factorial : ℤ) ^ 2 ∣ c n k * P (-((w : ℤ) * (w + 1))) k := by
  rcases Nat.lt_or_ge n k with h | h
  · rw [c_eq_zero h, zero_mul]; exact dvd_zero _
  have hP : P (-((w : ℤ) * (w + 1))) k = (-1) ^ k * ((w + k).descFactorial (2 * k) : ℤ) := by
    rw [descFactorial_cast, P, show ((-1 : ℤ)) ^ k = ∏ _j ∈ range k, (-1 : ℤ) by simp, ← prod_mul_distrib]
    apply prod_congr rfl; intro j _; ring
  obtain ⟨E, hE⟩ := Nat.factorial_dvd_descFactorial (w + k) (2 * k)
  have h2k := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  rw [show 2 * k - k = k by omega] at h2k
  have hnk := Nat.choose_mul_factorial_mul_factorial h
  obtain ⟨t, ht⟩ := Nat.two_dvd_centralBinom_of_one_le (n := k) (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose] at ht
  refine ⟨(n.choose k : ℤ) * t * E, ?_⟩
  rw [hP, hE, ← h2k, ← hnk, ht, c]
  push_cast
  have hs : ((-1 : ℤ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  linear_combination ((n.choose k : ℤ) ^ 3 * ((n - k).factorial : ℤ) ^ 2 * (2 * t * (k.factorial : ℤ) * k.factorial) * E) * hs

/-- **Theorem A.** For odd `x₀`, `S_n(x₀) ≠ 0` and `v₂(S_n(x₀)) = 2 v₂(n!)`. -/
theorem theoremA (x₀ : ℤ) (hx : Odd x₀) (n : ℕ) :
    (polyS n).eval x₀ ≠ 0 ∧ padicValInt 2 ((polyS n).eval x₀) = 2 * padicValNat 2 n.factorial := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set v := padicValNat 2 n.factorial with hv
  obtain ⟨w, hw⟩ := hensel (x₀ - 1) (by obtain ⟨t, ht⟩ := hx; exact ⟨t, by omega⟩) (2 * v)
  set y : ℤ := 1 + (w : ℤ) * (w + 1)
  -- S_n(y) = n!² (1 + 2T)
  obtain ⟨T, hT⟩ : ∃ T, (polyS n).eval y = (n.factorial : ℤ) ^ 2 * (1 + 2 * T) := by
    have hcf := closed_form n (-((w : ℤ) * (w + 1)))
    rw [show (1 : ℤ) - -((w : ℤ) * (w + 1)) = y by ring] at hcf
    rw [hcf, CF, sum_range_succ']
    obtain ⟨T, hT⟩ := dvd_sum (fun k (_ : k ∈ range n) => term_dvd n (k + 1) w (by omega))
    refine ⟨T, ?_⟩
    rw [hT]; simp [c, P]; ring
  -- S_n(x₀) - S_n(y) is divisible by 2^(2v+1)
  have hxy : x₀ - y = -((w : ℤ) * (w + 1) - (x₀ - 1)) := by ring
  have h2 : (2 : ℤ) ^ (2 * v + 1) ∣ x₀ - y := by rw [hxy]; exact (dvd_neg).mpr hw
  obtain ⟨s, hs⟩ := h2.trans (sub_dvd_eval_sub x₀ y (polyS n))
  -- n! = 2^v * o, o odd
  obtain ⟨o, ho, hno⟩ := eq_two_pow_mul_odd (n.factorial : ℤ) (by positivity)
  rw [padicValInt.of_nat, ← hv] at hno
  have hS : (polyS n).eval x₀ = 2 ^ (2 * v) * (o ^ 2 * (1 + 2 * T) + 2 * s) := by
    linear_combination hs + hT + (1 + 2 * T) * ((n.factorial : ℤ) + 2 ^ v * o) * hno
  rw [hS]
  apply padicValInt_two_pow_mul_odd
  have h1 : Odd (1 + 2 * T) := by rw [add_comm]; exact odd_two_mul_add_one T
  exact (ho.pow.mul h1).add_even (even_two_mul _)


/- ## Parity, mod 3, statements, consequences -/

/-- `S_n(1) = n!²`. -/
theorem eval_one_S (n : ℕ) : (polyS n).eval 1 = (n.factorial : ℤ) ^ 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [eval_S0]
    | 1, _ => simp [eval_S1]
    | k + 2, ih =>
      rw [eval_rec, ih (k + 1) (by omega), ih k (by omega)]
      simp only [Nat.factorial_succ]
      push_cast
      ring

/-- Even index and even argument: `S_{2m}(x)` is odd. -/
theorem odd_eval_even (x : ℤ) (hx : Even x) (m : ℕ) : Odd ((polyS (2 * m)).eval x) := by
  induction m with
  | zero => simp [eval_S0]
  | succ m ih =>
    have h : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [h, eval_rec]
    apply Even.sub_odd
    · apply Even.mul_right
      exact hx.add (even_two_mul _ |>.mul_right _)
    · apply Odd.mul _ ih
      apply Odd.pow
      exact ⟨m, by push_cast; ring⟩

/-- `x ≡ 2 (mod 3)` is never a root: `S_n(x) ≢ 0 (mod 3)` for every `n`. -/
theorem eval_ne_zero_mod_three (x : ℤ) (hx : (x : ZMod 3) = 2) (n : ℕ) :
    ((((polyS n).eval x : ℤ)) : ZMod 3) ≠ 0 := by
  set s : ℕ → ZMod 3 := fun k => (((polyS k).eval x : ℤ) : ZMod 3) with hs
  have hrec : ∀ k : ℕ, s (k + 2) =
      (2 + 2 * ((k : ZMod 3) + 1) * ((k : ZMod 3) + 1 + 1)) * s (k + 1) -
        ((k : ZMod 3) + 1) ^ 4 * s k := by
    intro k; simp only [hs]; rw [eval_rec]; push_cast; rw [hx]
  have h30 : (3 : ZMod 3) = 0 := rfl
  have h41 : (4 : ZMod 3) = 1 := rfl
  have key : ∀ m : ℕ, s (3 * m) = 2 ^ m ∧ s (3 * m + 1) = 2 * 2 ^ m ∧
      s (3 * m + 2) = 2 * 2 ^ m := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simp [hs, eval_S0], by simp [hs, eval_S1, hx], ?_⟩
      rw [hrec]; simp [hs, eval_S0, eval_S1, hx]; reduce_mod_char
    | succ m ih =>
      obtain ⟨e0, e1, e2⟩ := ih
      have e3 : s (3 * m + 3) = 2 * 2 ^ m := by
        rw [hrec (3 * m + 1), e2, e1]; push_cast; rw [h30]; fin3
      have e4 : s (3 * m + 4) = 2 ^ m := by
        rw [hrec (3 * m + 2), e3, e2]; push_cast; rw [h30]; fin3
      have e5 : s (3 * m + 5) = 2 ^ m := by
        rw [hrec (3 * m + 3), e4, e3]; push_cast; rw [h30]; fin3
      refine ⟨?_, ?_, ?_⟩
      · rw [show 3 * (m + 1) = 3 * m + 3 by ring, e3]; ring
      · rw [show 3 * (m + 1) + 1 = 3 * m + 4 by ring, e4, pow_succ]; fin3
      · rw [show 3 * (m + 1) + 2 = 3 * m + 5 by ring, e5, pow_succ]; fin3
  have hpow : ∀ m : ℕ, (2 : ZMod 3) ^ m ≠ 0 := fun m => pow_ne_zero _ (by decide)
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  change s n ≠ 0
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 3 ∧ n = 3 * m + r :=
    ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 3).symm⟩
  interval_cases r
  · rw [Nat.add_zero, (key m).1]; exact hpow m
  · rw [(key m).2.1]; exact mul_ne_zero h2 (hpow m)
  · rw [(key m).2.2]; exact mul_ne_zero h2 (hpow m)

/- ## Statements of the three results -/

/-- `Q_n(x₀) = ∏_{j<n} (j² + j + 1 - x₀)`. -/
def Q (x₀ : ℤ) (n : ℕ) : ℤ := ∏ j ∈ Finset.range n, ((j : ℤ) ^ 2 + j + 1 - x₀)

/-- `F(n) = (-1)^n S_n(x₀) / Q_n(x₀)`. -/
noncomputable def F (x₀ : ℤ) (n : ℕ) : ℚ := (-1) ^ n * (((polyS n).eval x₀ : ℤ) : ℚ) / (Q x₀ n : ℚ)

/-- Theorem A. -/
def TheoremA : Prop :=
  ∀ (x₀ : ℤ), Odd x₀ → ∀ n : ℕ,
    (polyS n).eval x₀ ≠ 0 ∧ padicValInt 2 ((polyS n).eval x₀) = 2 * padicValNat 2 n.factorial

/-- Theorem B. -/
def TheoremB : Prop :=
  ∀ (x₀ : ℤ) (n : ℕ), Odd n → 3 ≤ n → Even x₀ → x₀ ≠ 0 →
    padicValInt 2 x₀ ≤ padicValNat 2 (n - 1) →
    (polyS n).eval x₀ ≠ 0 ∧ padicValInt 2 ((polyS n).eval x₀) = padicValInt 2 x₀

/-- The valuation law (Conjecture D). -/
def ValuationLaw : Prop :=
  ∀ (x₀ : ℤ), 4 ∣ x₀ → ∀ n n' : ℕ, Odd n → Odd n' → n ≠ n' →
    F x₀ n ≠ F x₀ n' ∧ padicValRat 2 (F x₀ n - F x₀ n') = 1 + padicValNat 2 (n.dist n')

theorem theoremA_holds : TheoremA := theoremA

theorem theoremB_holds : TheoremB := theoremB

/- ## Consequences -/

/-- Theorems A, B and the parity lemma (unconditional): a root `x₀` of `S_n` forces `n` odd and `4 ∣ x₀`. -/
theorem root_shape (x₀ : ℤ) (n : ℕ)
    (h : (polyS n).eval x₀ = 0) : Odd n ∧ 4 ∣ x₀ := by
  rcases Int.even_or_odd x₀ with hx | hx
  swap
  · exact absurd h (theoremA x₀ hx n).1
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨m, rfl⟩ := hn
    have := odd_eval_even x₀ hx m
    rw [← two_mul] at h; rw [h] at this
    exact absurd this (by decide)
  refine ⟨hn, ?_⟩
  by_contra h4
  have hx0 : x₀ ≠ 0 := by rintro rfl; exact h4 (dvd_zero _)
  by_cases h1 : n = 1
  · subst h1; rw [eval_S1] at h; exact hx0 h
  have h3 : 3 ≤ n := by obtain ⟨k, rfl⟩ := hn; omega
  have hv : padicValInt 2 x₀ ≤ 1 := by
    by_contra hv
    exact h4 (by
      have := (padicValInt_dvd_iff (p := 2) 2 x₀).mpr (Or.inr (by omega))
      simpa using this)
  have hv' : 1 ≤ padicValNat 2 (n - 1) := by
    apply one_le_padicValNat_of_dvd (by omega)
    obtain ⟨k, rfl⟩ := hn; exact ⟨k, by omega⟩
  exact (theoremB x₀ n hn h3 hx hx0 (by omega)).1 h

/-- Conditional on the valuation law (Conjecture D, paper proof): every integer `x₀` is a root of at most
one `S_n`. -/
theorem at_most_one_root_of_valuationLaw (hD : ValuationLaw)
    (x₀ : ℤ) (n n' : ℕ) (h : (polyS n).eval x₀ = 0) (h' : (polyS n').eval x₀ = 0) : n = n' := by
  obtain ⟨hn, h4⟩ := root_shape x₀ n h
  obtain ⟨hn', -⟩ := root_shape x₀ n' h'
  by_contra hne
  apply (hD x₀ h4 n n' hn hn' hne).1
  simp [F, h, h']

/- ## Part 2 : proof of the valuation law (Conjecture D) in ℚ₂ -/

namespace VL

open Finset

/-- falling factorial `z (z-1) ... (z-i+1)` as an integer -/
def ffZ (z : ℤ) (i : ℕ) : ℤ := ∏ t ∈ range i, (z - t)

/-- `D_i(z) = ∏_{j=1}^i ((z-j)² + (z-j) + d)` -/
def DZ (d z : ℤ) (i : ℕ) : ℤ := ∏ j ∈ range i, ((z - ((j : ℤ) + 1)) ^ 2 + (z - ((j : ℤ) + 1)) + d)

/-- `T_i(z) = [z]_i³ / (i! D_i(z))` in ℚ₂ -/
noncomputable def TT (d z : ℤ) (i : ℕ) : ℚ_[2] :=
  ((ffZ z i : ℤ) : ℚ_[2]) ^ 3 / (((i.factorial : ℕ) : ℚ_[2]) * ((DZ d z i : ℤ) : ℚ_[2]))

lemma norm_odd {a : ℤ} (h : Odd a) : ‖(a : ℚ_[2])‖ = 1 := by
  rw [Padic.norm_intCast_eq_one_iff]
  obtain ⟨k, rfl⟩ := h
  exact ⟨1, -k, by push_cast; ring⟩

lemma norm_dvd {a : ℤ} {e : ℕ} (h : (2 : ℤ) ^ e ∣ a) : ‖(a : ℚ_[2])‖ ≤ (1 / 2 : ℝ) ^ e := by
  have := (Padic.norm_int_le_pow_iff_dvd (p := 2) a e).2 (by exact_mod_cast h)
  simpa [zpow_neg, one_div] using this

lemma DZ_succ (d z : ℤ) (i : ℕ) :
    DZ d z (i + 1) = DZ d z i * ((z - ((i : ℤ) + 1)) ^ 2 + (z - ((i : ℤ) + 1)) + d) := by
  simp [DZ, prod_range_succ]

lemma ffZ_succ (z : ℤ) (i : ℕ) : ffZ z (i + 1) = ffZ z i * (z - i) := by
  simp [ffZ, prod_range_succ]

lemma DZ_odd (d z : ℤ) (hd : Odd d) (i : ℕ) : Odd (DZ d z i) := by
  induction i with
  | zero => simp [DZ]
  | succ i ih =>
    rw [DZ_succ]
    refine ih.mul ?_
    have : Even ((z - ((i : ℤ) + 1)) ^ 2 + (z - ((i : ℤ) + 1))) := by
      have := Int.even_mul_succ_self (z - ((i : ℤ) + 1))
      have e : (z - ((i : ℤ) + 1)) ^ 2 + (z - ((i : ℤ) + 1)) = (z - ((i : ℤ) + 1)) * (z - ((i : ℤ) + 1) + 1) := by ring
      rwa [e]
    exact this.add_odd hd

lemma sub_dvd_prod_sub (s : Finset ℕ) (f : ℕ → ℤ → ℤ) (z w : ℤ)
    (h : ∀ j, (z - w) ∣ f j z - f j w) : (z - w) ∣ ∏ j ∈ s, f j z - ∏ j ∈ s, f j w := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have : f a z * ∏ j ∈ s, f j z - f a w * ∏ j ∈ s, f j w =
        (f a z - f a w) * ∏ j ∈ s, f j z + f a w * (∏ j ∈ s, f j z - ∏ j ∈ s, f j w) := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left (h a) _) (dvd_mul_of_dvd_right ih _)

lemma ffZ_sub (z w : ℤ) (i : ℕ) : (z - w) ∣ ffZ z i - ffZ w i :=
  sub_dvd_prod_sub (range i) (fun t x => x - t) z w (fun t => ⟨1, by ring⟩)

lemma DZ_sub (d z w : ℤ) (i : ℕ) : (z - w) ∣ DZ d z i - DZ d w i :=
  sub_dvd_prod_sub (range i) (fun j x => (x - ((j : ℤ) + 1)) ^ 2 + (x - ((j : ℤ) + 1)) + d) z w
    (fun j => ⟨z + w - 2 * ((j : ℤ) + 1) + 1, by ring⟩)

lemma ffZ_nat (n i : ℕ) (h : i ≤ n) : ffZ (n : ℤ) i = (n.descFactorial i : ℤ) := by
  induction i with
  | zero => simp [ffZ]
  | succ i ih =>
    rw [ffZ_succ, ih (by omega), Nat.descFactorial_succ]
    push_cast [Nat.cast_sub (show i ≤ n by omega)]
    ring

lemma ffZ_eq_zero (n i : ℕ) (h : n < i) : ffZ (n : ℤ) i = 0 := by
  unfold ffZ
  exact prod_eq_zero (mem_range.2 h) (by simp)

lemma fact_dvd_ffZ (n i : ℕ) : ((i.factorial : ℕ) : ℤ) ∣ ffZ (n : ℤ) i := by
  by_cases h : i ≤ n
  · rw [ffZ_nat n i h]
    exact Int.natCast_dvd_natCast.2 (Nat.factorial_dvd_descFactorial n i)
  · rw [ffZ_eq_zero n i (by omega)]; exact dvd_zero _

lemma tail_int (d z w : ℤ) (i : ℕ) (hz : ((i.factorial : ℕ) : ℤ) ∣ ffZ z i)
    (hw : ((i.factorial : ℕ) : ℤ) ∣ ffZ w i) :
    ∃ M : ℤ, (ffZ z i) ^ 3 * DZ d w i - (ffZ w i) ^ 3 * DZ d z i =
      (z - w) * ((i.factorial : ℕ) : ℤ) ^ 2 * M := by
  obtain ⟨α, hα⟩ := hz
  obtain ⟨β, hβ⟩ := hw
  obtain ⟨p, hp⟩ := ffZ_sub z w i
  obtain ⟨q, hq⟩ := DZ_sub d z w i
  set f : ℤ := ((i.factorial : ℕ) : ℤ)
  refine ⟨p * (α ^ 2 + α * β + β ^ 2) * DZ d w i - f * β ^ 3 * q, ?_⟩
  rw [hα, hβ] at hp ⊢
  linear_combination ((f ^ 2 * (α ^ 2 + α * β + β ^ 2) * DZ d w i)) * hp - (f ^ 3 * β ^ 3) * hq

end VL

namespace VL

open Finset

lemma cast_ne_zero_of_odd {a : ℤ} (h : Odd a) : (a : ℚ_[2]) ≠ 0 := by
  intro h0
  have := norm_odd h
  rw [h0] at this
  simp at this

lemma fact_ne_zero (i : ℕ) : ((i.factorial : ℕ) : ℚ_[2]) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i)

lemma TT_sub_norm (d : ℤ) (hd : Odd d) (z w : ℕ) (i : ℕ) :
    ‖TT d z i - TT d w i‖ ≤ ‖(((z : ℤ) - w : ℤ) : ℚ_[2])‖ * ‖((i.factorial : ℕ) : ℚ_[2])‖ := by
  obtain ⟨M, hM⟩ := tail_int d z w i (fact_dvd_ffZ z i) (fact_dvd_ffZ w i)
  have hM' := congrArg (Int.cast : ℤ → ℚ_[2]) hM
  push_cast at hM'
  have hf := fact_ne_zero i
  have hDz := cast_ne_zero_of_odd (DZ_odd d z hd i)
  have hDw := cast_ne_zero_of_odd (DZ_odd d w hd i)
  have key : TT d z i - TT d w i =
      (((ffZ z i : ℤ) : ℚ_[2]) ^ 3 * ((DZ d w i : ℤ) : ℚ_[2]) -
        ((ffZ w i : ℤ) : ℚ_[2]) ^ 3 * ((DZ d z i : ℤ) : ℚ_[2])) /
      (((i.factorial : ℕ) : ℚ_[2]) * ((DZ d z i : ℤ) : ℚ_[2]) * ((DZ d w i : ℤ) : ℚ_[2])) := by
    unfold TT
    field_simp
  rw [key, hM', norm_div]
  have h1 := norm_odd (DZ_odd d z hd i)
  have h2 := norm_odd (DZ_odd d w hd i)
  have hfn : 0 < ‖((i.factorial : ℕ) : ℚ_[2])‖ := norm_pos_iff.2 hf
  have hMn := Padic.norm_int_le_one (p := 2) M
  simp only [norm_mul, norm_pow, h1, h2, mul_one]
  push_cast
  rw [div_le_iff₀ hfn]
  have h0 := mul_nonneg (norm_nonneg ((z : ℚ_[2]) - w)) (sq_nonneg ‖((i.factorial : ℕ) : ℚ_[2])‖)
  have : ‖(z : ℚ_[2]) - w‖ * ‖((i.factorial : ℕ) : ℚ_[2])‖ ^ 2 * ‖(M : ℚ_[2])‖ ≤
      ‖(z : ℚ_[2]) - w‖ * ‖((i.factorial : ℕ) : ℚ_[2])‖ ^ 2 := by nlinarith
  nlinarith

lemma norm_fact_le (i : ℕ) (hi : 4 ≤ i) : ‖((i.factorial : ℕ) : ℚ_[2])‖ ≤ (1 / 2 : ℝ) ^ 3 := by
  have h : (2 : ℤ) ^ 3 ∣ ((i.factorial : ℕ) : ℤ) := by
    have h4 : (4).factorial ∣ i.factorial := Nat.factorial_dvd_factorial hi
    have : ((8 : ℕ) : ℤ) ∣ ((i.factorial : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 (Nat.dvd_trans (by decide) h4)
    simpa using this
  have := norm_dvd h
  simpa using this

end VL

namespace VL

open Finset

lemma cast_mod (z : ℤ) (m : ℕ) : (z : ZMod m) = ((z % (m : ℤ) : ℤ) : ZMod m) :=
  (ZMod.intCast_mod z m).symm

lemma cast4 (z : ℤ) (hz : Odd z) : (z : ZMod 4) = 1 ∨ (z : ZMod 4) = 3 := by
  have h : z % 4 = 1 ∨ z % 4 = 3 := by rcases hz with ⟨k, rfl⟩; omega
  rw [cast_mod z 4]
  rcases h with h | h <;> simp [h]

lemma cast4d (d : ℤ) (hd : d % 4 = 1) : (d : ZMod 4) = 1 := by
  rw [cast_mod d 4]; simp [hd]

lemma cast8 (z : ℤ) (hz : Odd z) :
    (z : ZMod 8) = 1 ∨ (z : ZMod 8) = 3 ∨ (z : ZMod 8) = 5 ∨ (z : ZMod 8) = 7 := by
  have h : z % 8 = 1 ∨ z % 8 = 3 ∨ z % 8 = 5 ∨ z % 8 = 7 := by rcases hz with ⟨k, rfl⟩; omega
  rw [cast_mod z 8]
  rcases h with h | h | h | h <;> simp [h]

lemma cast8d (d : ℤ) (hd : d % 4 = 1) : (d : ZMod 8) = 1 ∨ (d : ZMod 8) = 5 := by
  have h : d % 8 = 1 ∨ d % 8 = 5 := by omega
  rw [cast_mod d 8]
  rcases h with h | h <;> simp [h]

/-- the `i = 1` bracket -/
def Bz (d z w : ℤ) : ℤ := z ^ 2 * w ^ 2 - z * w * (z + w) + d * (z ^ 2 + z * w + w ^ 2)

lemma B_two (d z w : ℤ) (hz : Odd z) (hw : Odd w) (hd : d % 4 = 1) :
    ∃ u : ℤ, Odd u ∧ Bz d z w = 2 * u := by
  have h : ((Bz d z w - 2 : ℤ) : ZMod 4) = 0 := by
    unfold Bz
    push_cast
    rw [cast4d d hd]
    rcases cast4 z hz with h1 | h1 <;> rcases cast4 w hw with h2 | h2 <;> rw [h1, h2] <;> decide
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (Bz d z w - 2) 4).1 h
  exact ⟨1 + 2 * k, ⟨k, by ring⟩, by push_cast at hk; linarith⟩

lemma DZ_one (d z : ℤ) : DZ d z 1 = z ^ 2 - z + d := by
  simp [DZ]; ring

lemma ffZ_one (z : ℤ) : ffZ z 1 = z := by simp [ffZ]

lemma T1_sub (d : ℤ) (hd : Odd d) (z w : ℤ) :
    TT d z 1 - TT d w 1 = (((z - w) * Bz d z w : ℤ) : ℚ_[2]) /
      (((DZ d z 1 : ℤ) : ℚ_[2]) * ((DZ d w 1 : ℤ) : ℚ_[2])) := by
  have hDz := cast_ne_zero_of_odd (DZ_odd d z hd 1)
  have hDw := cast_ne_zero_of_odd (DZ_odd d w hd 1)
  unfold TT
  rw [ffZ_one, ffZ_one]
  have hz1 : ((DZ d z 1 : ℤ) : ℚ_[2]) = (z : ℚ_[2]) ^ 2 - z + d := by rw [DZ_one]; push_cast; ring
  have hw1 : ((DZ d w 1 : ℤ) : ℚ_[2]) = (w : ℚ_[2]) ^ 2 - w + d := by rw [DZ_one]; push_cast; ring
  rw [hz1] at hDz ⊢
  rw [hw1] at hDw ⊢
  simp only [Nat.factorial_one, Nat.cast_one, one_mul]
  rw [div_sub_div _ _ hDz hDw]
  congr 1
  unfold Bz
  push_cast
  ring

lemma T1_sub_norm (d : ℤ) (hd : Odd d) (hd4 : d % 4 = 1) (z w : ℤ) (hz : Odd z) (hw : Odd w) :
    ‖TT d z 1 - TT d w 1‖ = ‖((z - w : ℤ) : ℚ_[2])‖ / 2 := by
  obtain ⟨u, hu, hB⟩ := B_two d z w hz hw hd4
  have h2 : ‖((2 : ℤ) : ℚ_[2])‖ = 1 / 2 := by
    have := Padic.norm_p (p := 2)
    simpa using this
  rw [T1_sub d hd, hB, norm_div, norm_mul ((DZ d z 1 : ℤ) : ℚ_[2]), norm_odd (DZ_odd d z hd 1),
    norm_odd (DZ_odd d w hd 1)]
  have e : (((z - w) * (2 * u) : ℤ) : ℚ_[2]) = ((z - w : ℤ) : ℚ_[2]) * (((2 : ℤ) : ℚ_[2]) * (u : ℚ_[2])) := by
    push_cast; ring
  rw [e, norm_mul, norm_mul, h2, norm_odd hu]
  ring

set_option maxHeartbeats 1000000 in
def Pe0 {R : Type*} [CommRing R] (z w d : R) : R :=
  3 * d^4 * w^5 + 3 * d^4 * w^4 * z - 9 * d^4 * w^4 + 3 * d^4 * w^3 * z^2 - 9 * d^4 * w^3 * z + 9 * d^4 * w^3 + 3 * d^4 * w^2 * z^3 - 9 * d^4 * w^2 * z^2 + 9 * d^4 * w^2 * z - 3 * d^4 * w^2 + 3 * d^4 * w * z^4 - 9 * d^4 * w * z^3 + 9 * d^4 * w * z^2 - 3 * d^4 * w * z + 3 * d^4 * z^5 - 9 * d^4 * z^4 + 9 * d^4 * z^3 - 3 * d^4 * z^2 - d^3 * w^8 - d^3 * w^7 * z + 12 * d^3 * w^7 - d^3 * w^6 * z^2 + 12 * d^3 * w^6 * z - 57 * d^3 * w^6 - d^3 * w^5 * z^3
set_option maxHeartbeats 1000000 in
def Pe1 {R : Type*} [CommRing R] (z w d : R) : R :=
  21 * d^3 * w^5 * z^2 - 84 * d^3 * w^5 * z + 159 * d^3 * w^5 - d^3 * w^4 * z^4 + 21 * d^3 * w^4 * z^3 - 111 * d^3 * w^4 * z^2 + 240 * d^3 * w^4 * z - 240 * d^3 * w^4 - d^3 * w^3 * z^5 + 21 * d^3 * w^3 * z^4 - 111 * d^3 * w^3 * z^3 + 267 * d^3 * w^3 * z^2 - 321 * d^3 * w^3 * z + 177 * d^3 * w^3 - d^3 * w^2 * z^6 + 21 * d^3 * w^2 * z^5 - 111 * d^3 * w^2 * z^4 + 267 * d^3 * w^2 * z^3 - 330 * d^3 * w^2 * z^2 + 204 * d^3 * w^2 * z - 50 * d^3 * w^2 - d^3 * w * z^7 + 12 * d^3 * w * z^6 - 84 * d^3 * w * z^5 + 240 * d^3 * w * z^4
set_option maxHeartbeats 1000000 in
def Pe2 {R : Type*} [CommRing R] (z w d : R) : R :=
  -321 * d^3 * w * z^3 + 204 * d^3 * w * z^2 - 50 * d^3 * w * z - d^3 * z^8 + 12 * d^3 * z^7 - 57 * d^3 * z^6 + 159 * d^3 * z^5 - 240 * d^3 * z^4 + 177 * d^3 * z^3 - 50 * d^3 * z^2 - 3 * d^2 * w^8 * z^2 + 9 * d^2 * w^8 * z - 8 * d^2 * w^8 - 3 * d^2 * w^7 * z^3 + 45 * d^2 * w^7 * z^2 - 116 * d^2 * w^7 * z + 96 * d^2 * w^7 - 3 * d^2 * w^6 * z^4 + 45 * d^2 * w^6 * z^3 - 287 * d^2 * w^6 * z^2 + 609 * d^2 * w^6 * z - 456 * d^2 * w^6 - 3 * d^2 * w^5 * z^5 + 54 * d^2 * w^5 * z^4 - 341 * d^2 * w^5 * z^3
set_option maxHeartbeats 1000000 in
def Pe3 {R : Type*} [CommRing R] (z w d : R) : R :=
  1131 * d^2 * w^5 * z^2 - 1779 * d^2 * w^5 * z + 1116 * d^2 * w^5 - 3 * d^2 * w^4 * z^6 + 54 * d^2 * w^4 * z^5 - 368 * d^2 * w^4 * z^4 + 1293 * d^2 * w^4 * z^3 - 2634 * d^2 * w^4 * z^2 + 2952 * d^2 * w^4 * z - 1452 * d^2 * w^4 - 3 * d^2 * w^3 * z^7 + 45 * d^2 * w^3 * z^6 - 341 * d^2 * w^3 * z^5 + 1293 * d^2 * w^3 * z^4 - 2787 * d^2 * w^3 * z^3 + 3618 * d^2 * w^3 * z^2 - 2721 * d^2 * w^3 * z + 948 * d^2 * w^3 - 3 * d^2 * w^2 * z^8 + 45 * d^2 * w^2 * z^7 - 287 * d^2 * w^2 * z^6 + 1131 * d^2 * w^2 * z^5 - 2634 * d^2 * w^2 * z^4 + 3618 * d^2 * w^2 * z^3 - 2916 * d^2 * w^2 * z^2
set_option maxHeartbeats 1000000 in
def Pe4 {R : Type*} [CommRing R] (z w d : R) : R :=
  1290 * d^2 * w^2 * z - 244 * d^2 * w^2 + 9 * d^2 * w * z^8 - 116 * d^2 * w * z^7 + 609 * d^2 * w * z^6 - 1779 * d^2 * w * z^5 + 2952 * d^2 * w * z^4 - 2721 * d^2 * w * z^3 + 1290 * d^2 * w * z^2 - 244 * d^2 * w * z - 8 * d^2 * z^8 + 96 * d^2 * z^7 - 456 * d^2 * z^6 + 1116 * d^2 * z^5 - 1452 * d^2 * z^4 + 948 * d^2 * z^3 - 244 * d^2 * z^2 - 3 * d * w^8 * z^4 + 18 * d * w^8 * z^3 - 39 * d * w^8 * z^2 + 36 * d * w^8 * z - 12 * d * w^8 - 3 * d * w^7 * z^5 + 54 * d * w^7 * z^4 - 255 * d * w^7 * z^3
set_option maxHeartbeats 1000000 in
def Pe5 {R : Type*} [CommRing R] (z w d : R) : R :=
  504 * d * w^7 * z^2 - 444 * d * w^7 * z + 144 * d * w^7 - 3 * d * w^6 * z^6 + 54 * d * w^6 * z^5 - 426 * d * w^6 * z^4 + 1530 * d * w^6 * z^3 - 2667 * d * w^6 * z^2 + 2196 * d * w^6 * z - 684 * d * w^6 - 3 * d * w^5 * z^7 + 54 * d * w^5 * z^6 - 444 * d * w^5 * z^5 + 2019 * d * w^5 * z^4 - 5247 * d * w^5 * z^3 + 7581 * d * w^5 * z^2 - 5580 * d * w^5 * z + 1620 * d * w^5 - 3 * d * w^4 * z^8 + 54 * d * w^4 * z^7 - 426 * d * w^4 * z^6 + 2019 * d * w^4 * z^5 - 5949 * d * w^4 * z^4 + 11037 * d * w^4 * z^3 - 12492 * d * w^4 * z^2
set_option maxHeartbeats 1000000 in
def Pe6 {R : Type*} [CommRing R] (z w d : R) : R :=
  7776 * d * w^4 * z - 2016 * d * w^4 + 18 * d * w^3 * z^8 - 255 * d * w^3 * z^7 + 1530 * d * w^3 * z^6 - 5247 * d * w^3 * z^5 + 11037 * d * w^3 * z^4 - 14670 * d * w^3 * z^3 + 12231 * d * w^3 * z^2 - 5904 * d * w^3 * z + 1260 * d * w^3 - 39 * d * w^2 * z^8 + 504 * d * w^2 * z^7 - 2667 * d * w^2 * z^6 + 7581 * d * w^2 * z^5 - 12492 * d * w^2 * z^4 + 12231 * d * w^2 * z^3 - 7038 * d * w^2 * z^2 + 2232 * d * w^2 * z - 312 * d * w^2 + 36 * d * w * z^8 - 444 * d * w * z^7 + 2196 * d * w * z^6 - 5580 * d * w * z^5 + 7776 * d * w * z^4
set_option maxHeartbeats 1000000 in
def Pe7 {R : Type*} [CommRing R] (z w d : R) : R :=
  -5904 * d * w * z^3 + 2232 * d * w * z^2 - 312 * d * w * z - 12 * d * z^8 + 144 * d * z^7 - 684 * d * z^6 + 1620 * d * z^5 - 2016 * d * z^4 + 1260 * d * z^3 - 312 * d * z^2 - w^8 * z^6 + 9 * w^8 * z^5 - 31 * w^8 * z^4 + 51 * w^8 * z^3 - 40 * w^8 * z^2 + 12 * w^8 * z - w^7 * z^7 + 21 * w^7 * z^6 - 139 * w^7 * z^5 + 423 * w^7 * z^4 - 652 * w^7 * z^3 + 492 * w^7 * z^2 - 144 * w^7 * z - w^6 * z^8 + 21 * w^6 * z^7
set_option maxHeartbeats 1000000 in
def Pe8 {R : Type*} [CommRing R] (z w d : R) : R :=
  -196 * w^6 * z^6 + 936 * w^6 * z^5 - 2419 * w^6 * z^4 + 3399 * w^6 * z^3 - 2424 * w^6 * z^2 + 684 * w^6 * z + 9 * w^5 * z^8 - 139 * w^5 * z^7 + 936 * w^5 * z^6 - 3466 * w^5 * z^5 + 7479 * w^5 * z^4 - 9283 * w^5 * z^3 + 6084 * w^5 * z^2 - 1620 * w^5 * z - 31 * w^4 * z^8 + 423 * w^4 * z^7 - 2419 * w^4 * z^6 + 7479 * w^4 * z^5 - 13546 * w^4 * z^4 + 14418 * w^4 * z^3 - 8340 * w^4 * z^2 + 2016 * w^4 * z + 51 * w^3 * z^8 - 652 * w^3 * z^7 + 3399 * w^3 * z^6
set_option maxHeartbeats 1000000 in
def Pe9 {R : Type*} [CommRing R] (z w d : R) : R :=
  -9283 * w^3 * z^5 + 14418 * w^3 * z^4 - 12889 * w^3 * z^3 + 6216 * w^3 * z^2 - 1260 * w^3 * z - 40 * w^2 * z^8 + 492 * w^2 * z^7 - 2424 * w^2 * z^6 + 6084 * w^2 * z^5 - 8340 * w^2 * z^4 + 6216 * w^2 * z^3 - 2300 * w^2 * z^2 + 312 * w^2 * z + 12 * w * z^8 - 144 * w * z^7 + 684 * w * z^6 - 1620 * w * z^5 + 2016 * w * z^4 - 1260 * w * z^3 + 312 * w * z^2

/-- the `P` polynomial of the paper (divided difference of the `i = 2,3` combination) -/
def Pe {R : Type*} [CommRing R] (z w d : R) : R :=
  Pe0 z w d + Pe1 z w d + Pe2 z w d + Pe3 z w d + Pe4 z w d + Pe5 z w d + Pe6 z w d + Pe7 z w d + Pe8 z w d + Pe9 z w d


lemma Pe_mod8 : ∀ a b c : ZMod 8,
    (a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7) → (b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 7) → (c = 1 ∨ c = 5) →
    Pe a b c = 0 := by
  decide +kernel

end VL

namespace VL

open Finset

lemma Pe_cast {R : Type*} [CommRing R] (z w d : ℤ) :
    ((Pe z w d : ℤ) : R) = Pe (z : R) (w : R) (d : R) := by
  simp only [Pe, Pe0, Pe1, Pe2, Pe3, Pe4, Pe5, Pe6, Pe7, Pe8, Pe9]
  push_cast
  rfl

lemma Pe_dvd8 (z w d : ℤ) (hz : Odd z) (hw : Odd w) (hd : d % 4 = 1) : (8 : ℤ) ∣ Pe z w d := by
  have h : ((Pe z w d : ℤ) : ZMod 8) = 0 := by
    rw [Pe_cast]
    exact Pe_mod8 _ _ _ (cast8 z hz) (cast8 w hw) (cast8d d hd)
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).1 h

/-- `E_k(z) = (z-k)² + (z-k) + d` -/
def E (d z : ℤ) (k : ℕ) : ℤ := (z - k) ^ 2 + (z - k) + d

lemma DZ_two (d z : ℤ) : DZ d z 2 = E d z 1 * E d z 2 := by
  simp [DZ, prod_range_succ, E]

lemma DZ_three (d z : ℤ) : DZ d z 3 = E d z 1 * E d z 2 * E d z 3 := by
  simp [DZ, prod_range_succ, E]

lemma ffZ_two (z : ℤ) : ffZ z 2 = z * (z - 1) := by simp [ffZ, prod_range_succ]

lemma ffZ_three (z : ℤ) : ffZ z 3 = z * (z - 1) * (z - 2) := by
  simp [ffZ, prod_range_succ]

lemma Pe_ring (d z w : ℤ) :
    (3 * (z * (z - 1)) ^ 3 * E d z 3 - (z * (z - 1) * (z - 2)) ^ 3) *
        (E d w 1 * E d w 2 * E d w 3) -
      (3 * (w * (w - 1)) ^ 3 * E d w 3 - (w * (w - 1) * (w - 2)) ^ 3) *
        (E d z 1 * E d z 2 * E d z 3) = (z - w) * Pe z w d := by
  simp only [E, Pe, Pe0, Pe1, Pe2, Pe3, Pe4, Pe5, Pe6, Pe7, Pe8, Pe9]
  push_cast
  ring

lemma alg2 {K : Type*} [Field K] [CharZero K] (a b a' b' E1 E2 E3 F1 F2 F3 : K)
    (h1 : E1 ≠ 0) (h2 : E2 ≠ 0) (h3 : E3 ≠ 0) (g1 : F1 ≠ 0) (g2 : F2 ≠ 0) (g3 : F3 ≠ 0) :
    6 * (E1 * E2 * E3) * (F1 * F2 * F3) *
        ((a / (2 * (E1 * E2)) - b / (6 * (E1 * E2 * E3))) -
          (a' / (2 * (F1 * F2)) - b' / (6 * (F1 * F2 * F3)))) =
      (3 * a * E3 - b) * (F1 * F2 * F3) - (3 * a' * F3 - b') * (E1 * E2 * E3) := by
  field_simp
  ring

lemma E_odd (d z : ℤ) (hd : Odd d) (k : ℕ) : Odd (E d z k) := by
  unfold E
  have := Int.even_mul_succ_self (z - k)
  have e : (z - k) ^ 2 + (z - k) = (z - k) * (z - k + 1) := by ring
  rw [e]
  exact this.add_odd hd

lemma H_ident (d z w : ℤ) (hd : Odd d) :
    6 * ((DZ d z 3 : ℤ) : ℚ_[2]) * ((DZ d w 3 : ℤ) : ℚ_[2]) *
      ((TT d z 2 - TT d z 3) - (TT d w 2 - TT d w 3)) = (((z - w) * Pe z w d : ℤ) : ℚ_[2]) := by
  have n1 := cast_ne_zero_of_odd (E_odd d z hd 1)
  have n2 := cast_ne_zero_of_odd (E_odd d z hd 2)
  have n3 := cast_ne_zero_of_odd (E_odd d z hd 3)
  have m1 := cast_ne_zero_of_odd (E_odd d w hd 1)
  have m2 := cast_ne_zero_of_odd (E_odd d w hd 2)
  have m3 := cast_ne_zero_of_odd (E_odd d w hd 3)
  have t : ∀ y : ℤ, TT d y 2 - TT d y 3 =
      ((ffZ y 2 : ℤ) : ℚ_[2]) ^ 3 / (2 * (((E d y 1 : ℤ) : ℚ_[2]) * ((E d y 2 : ℤ) : ℚ_[2]))) -
        ((ffZ y 3 : ℤ) : ℚ_[2]) ^ 3 /
          (6 * (((E d y 1 : ℤ) : ℚ_[2]) * ((E d y 2 : ℤ) : ℚ_[2]) * ((E d y 3 : ℤ) : ℚ_[2]))) := by
    intro y
    unfold TT
    rw [DZ_two, DZ_three]
    simp only [Nat.factorial, Nat.cast_ofNat]
    push_cast
    norm_num
  rw [t z, t w, DZ_three, DZ_three]
  push_cast
  have := alg2 (((ffZ z 2 : ℤ) : ℚ_[2]) ^ 3) (((ffZ z 3 : ℤ) : ℚ_[2]) ^ 3)
    (((ffZ w 2 : ℤ) : ℚ_[2]) ^ 3) (((ffZ w 3 : ℤ) : ℚ_[2]) ^ 3)
    ((E d z 1 : ℤ) : ℚ_[2]) ((E d z 2 : ℤ) : ℚ_[2]) ((E d z 3 : ℤ) : ℚ_[2])
    ((E d w 1 : ℤ) : ℚ_[2]) ((E d w 2 : ℤ) : ℚ_[2]) ((E d w 3 : ℤ) : ℚ_[2]) n1 n2 n3 m1 m2 m3
  have hr := congrArg (Int.cast : ℤ → ℚ_[2]) (Pe_ring d z w)
  push_cast at hr ⊢
  rw [this]
  simp only [ffZ_two, ffZ_three]
  push_cast
  linear_combination hr

lemma H_sub_norm (d : ℤ) (hd : Odd d) (hd4 : d % 4 = 1) (z w : ℕ) (hz : Odd z) (hw : Odd w) :
    ‖(TT d z 2 - TT d z 3) - (TT d w 2 - TT d w 3)‖ ≤ ‖(((z : ℤ) - w : ℤ) : ℚ_[2])‖ / 4 := by
  obtain ⟨Q, hQ⟩ := Pe_dvd8 z w d (by exact_mod_cast hz) (by exact_mod_cast hw) hd4
  have hid := H_ident d z w hd
  rw [hQ] at hid
  set X := (TT d z 2 - TT d z 3) - (TT d w 2 - TT d w 3) with hX
  have h3 : (3 * ((DZ d z 3 : ℤ) : ℚ_[2]) * ((DZ d w 3 : ℤ) : ℚ_[2])) * X =
      4 * (((z : ℤ) - w : ℤ) : ℚ_[2]) * (Q : ℚ_[2]) := by
    push_cast at hid ⊢
    have h2 : (2 : ℚ_[2]) * ((3 * ((DZ d z 3 : ℤ) : ℚ_[2]) * ((DZ d w 3 : ℤ) : ℚ_[2])) * X) =
        2 * (4 * ((z : ℚ_[2]) - w) * (Q : ℚ_[2])) := by linear_combination hid
    exact mul_left_cancel₀ two_ne_zero h2
  have hodd : Odd (3 * DZ d z 3 * DZ d w 3) :=
    (Odd.mul (by decide) (DZ_odd d z hd 3)).mul (DZ_odd d w hd 3)
  have hn := norm_odd hodd
  push_cast at hn
  have h4 : ‖((4 : ℤ) : ℚ_[2])‖ ≤ 1 / 4 := by
    have := norm_dvd (a := 4) (e := 2) (by norm_num)
    norm_num at this ⊢
    exact this
  have := congrArg norm h3
  rw [norm_mul, hn, one_mul, norm_mul, norm_mul] at this
  have hQn := Padic.norm_int_le_one (p := 2) Q
  have h4' : ‖(4 : ℚ_[2])‖ ≤ 1 / 4 := by exact_mod_cast h4
  rw [this]
  push_cast
  have h0 := norm_nonneg ((z : ℚ_[2]) - w)
  have h5 := norm_nonneg (4 : ℚ_[2])
  have h6 := norm_nonneg (Q : ℚ_[2])
  calc ‖(4 : ℚ_[2])‖ * ‖(z : ℚ_[2]) - w‖ * ‖(Q : ℚ_[2])‖
      ≤ (1 / 4) * ‖(z : ℚ_[2]) - w‖ * 1 := by gcongr
    _ = ‖(z : ℚ_[2]) - w‖ / 4 := by ring

end VL

namespace VL

open Finset

lemma diff_norm (d : ℤ) (hd : Odd d) (hd4 : d % 4 = 1) (z w : ℕ) (hz : Odd z) (hw : Odd w)
    (hne : z ≠ w) (m : ℕ) :
    ‖∑ i ∈ range (4 + m), (-1 : ℚ_[2]) ^ i * (TT d z i - TT d w i)‖ =
      ‖(((z : ℤ) - w : ℤ) : ℚ_[2])‖ / 2 := by
  set r := ‖(((z : ℤ) - w : ℤ) : ℚ_[2])‖ with hr
  have hrpos : 0 < r := by
    rw [hr]
    apply norm_pos_iff.2
    intro h
    apply hne
    have : ((z : ℤ) - w : ℤ) = 0 := by exact_mod_cast h
    omega
  rw [Finset.sum_range_add]
  have T0 : ∀ y : ℕ, TT d y 0 = 1 := by intro y; simp [TT, ffZ, DZ]
  have h4 : ∑ i ∈ range 4, (-1 : ℚ_[2]) ^ i * (TT d z i - TT d w i) =
      -(TT d z 1 - TT d w 1) + ((TT d z 2 - TT d z 3) - (TT d w 2 - TT d w 3)) := by
    simp [sum_range_succ, T0]; ring
  set tail := ∑ x ∈ range m, (-1 : ℚ_[2]) ^ (4 + x) * (TT d z (4 + x) - TT d w (4 + x)) with htl
  have htail : ‖tail‖ ≤ r / 8 := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro x _
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc _ ≤ r * ‖(((4 + x).factorial : ℕ) : ℚ_[2])‖ := TT_sub_norm d hd z w (4 + x)
      _ ≤ r * (1 / 2) ^ 3 := by gcongr; exact norm_fact_le _ (by omega)
      _ = r / 8 := by ring
  have hH := H_sub_norm d hd hd4 z w hz hw
  have h1 := T1_sub_norm d hd hd4 z w (by exact_mod_cast hz) (by exact_mod_cast hw)
  rw [h4, add_assoc]
  have hb : ‖((TT d z 2 - TT d z 3) - (TT d w 2 - TT d w 3)) + tail‖ ≤ r / 4 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hH (htail.trans (by linarith)))
  have hne' : ‖-(TT d z 1 - TT d w 1)‖ ≠
      ‖((TT d z 2 - TT d z 3) - (TT d w 2 - TT d w 3)) + tail‖ := by
    rw [norm_neg, h1]; intro h; linarith
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne', norm_neg, h1]
  apply max_eq_left; linarith

end VL

/- ## Part 3 : link `F x₀ n` with the sum `∑ (-1)^i T_i(n)` and the valuation law -/

lemma P_DZ (d : ℤ) (n i : ℕ) (h : i ≤ n) : P d (n - i) * VL.DZ d n i = P d n := by
  induction i with
  | zero => simp [VL.DZ]
  | succ i ih =>
    have ih' := ih (by omega)
    have e : n - i = (n - (i + 1)) + 1 := by omega
    rw [e, P_succ] at ih'
    rw [VL.DZ_succ]
    have hc : (((n - (i + 1) : ℕ) : ℤ)) = (n : ℤ) - ((i : ℤ) + 1) := by
      push_cast [Nat.cast_sub (show i + 1 ≤ n by omega)]; ring
    rw [hc] at ih'
    rw [← ih']; ring

lemma Q_eq_P (x₀ : ℤ) (n : ℕ) : Q x₀ n = P (1 - x₀) n := by
  unfold Q P
  exact Finset.prod_congr rfl (fun j _ => by ring)

lemma term_eq (d : ℤ) (n i : ℕ) (h : i ≤ n) :
    (-1 : ℤ) ^ n * c n (n - i) * (i.factorial : ℤ) = (-1) ^ i * (VL.ffZ (n : ℤ) i) ^ 3 := by
  rw [VL.ffZ_nat n i h, Nat.descFactorial_eq_factorial_mul_choose]
  unfold c
  rw [show n - (n - i) = i by omega, Nat.choose_symm h]
  have : ((-1 : ℤ) ^ n) * (-1) ^ (n - i) = (-1) ^ i := by
    rw [← pow_add, show n + (n - i) = i + 2 * (n - i) by omega, pow_add, pow_mul]; simp
  push_cast
  calc (-1 : ℤ) ^ n * ((-1) ^ (n - i) * (n.choose i : ℤ) ^ 3 * (i.factorial : ℤ) ^ 2) * i.factorial
      = ((-1 : ℤ) ^ n * (-1) ^ (n - i)) * ((n.choose i : ℤ) ^ 3 * (i.factorial : ℤ) ^ 3) := by ring
    _ = _ := by rw [this]; ring

lemma odd_ne_zero' {a : ℤ} (h : Odd a) : a ≠ 0 := by
  rintro rfl; exact absurd h (by decide)

lemma F_cast_sum (d : ℤ) (hd : Odd d) (n : ℕ) :
    ((F (1 - d) n : ℚ) : ℚ_[2]) = ∑ i ∈ range (n + 1), (-1 : ℚ_[2]) ^ i * VL.TT d n i := by
  have hQ : Q (1 - d) n = P d n := by rw [Q_eq_P, sub_sub_cancel]
  have hPn : ∀ k, (P d k : ℚ) ≠ 0 := fun k => by
    exact_mod_cast odd_ne_zero' (P_odd d hd k)
  have hDZ : ∀ i, ((VL.DZ d n i : ℤ) : ℚ) ≠ 0 := fun i => by
    exact_mod_cast odd_ne_zero' (VL.DZ_odd d n hd i)
  have hq : (F (1 - d) n : ℚ) = ∑ i ∈ range (n + 1),
      (-1 : ℚ) ^ i * ((VL.ffZ (n : ℤ) i : ℤ) : ℚ) ^ 3 / ((i.factorial : ℚ) * ((VL.DZ d n i : ℤ) : ℚ)) := by
    unfold F
    rw [closed_form n d, hQ]
    unfold CF
    push_cast
    rw [← Finset.sum_range_reflect _ (n + 1), Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ n := by have := Finset.mem_range.1 hi; omega
    rw [show n + 1 - 1 - i = n - i by omega]
    have t := congrArg (Int.cast : ℤ → ℚ) (term_eq d n i hi')
    push_cast at t
    have hP := congrArg (Int.cast : ℤ → ℚ) (P_DZ d n i hi')
    push_cast at hP
    rw [← hP]
    have h1 := hPn (n - i)
    have h2 := hDZ i
    have h3 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i)
    field_simp
    linear_combination t
  rw [hq]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  simp only [VL.TT, mul_div_assoc]

lemma TT_zero_of_lt (d : ℤ) (n i : ℕ) (h : n < i) : VL.TT d n i = 0 := by
  simp [VL.TT, VL.ffZ_eq_zero n i h]

lemma F_cast_sum_ext (d : ℤ) (hd : Odd d) (n M : ℕ) (hM : n ≤ M) :
    ((F (1 - d) n : ℚ) : ℚ_[2]) = ∑ i ∈ range (4 + M), (-1 : ℚ_[2]) ^ i * VL.TT d n i := by
  rw [F_cast_sum d hd n]
  apply Finset.sum_subset
  · intro i hi; simp at hi ⊢; omega
  · intro i _ hni
    simp at hni
    rw [TT_zero_of_lt d n i (by omega), mul_zero]

lemma main_law (d : ℤ) (hd : Odd d) (hd4 : d % 4 = 1) (n n' : ℕ) (hn : Odd n) (hn' : Odd n')
    (hne : n ≠ n') :
    F (1 - d) n ≠ F (1 - d) n' ∧
      padicValRat 2 (F (1 - d) n - F (1 - d) n') = 1 + padicValNat 2 (n.dist n') := by
  have hA := F_cast_sum_ext d hd n (max n n') (le_max_left _ _)
  have hB := F_cast_sum_ext d hd n' (max n n') (le_max_right _ _)
  have hdiff : (((F (1 - d) n - F (1 - d) n' : ℚ)) : ℚ_[2]) =
      ∑ i ∈ range (4 + max n n'), (-1 : ℚ_[2]) ^ i * (VL.TT d n i - VL.TT d n' i) := by
    rw [Rat.cast_sub, hA, hB, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _; ring
  have hnorm := VL.diff_norm d hd hd4 n n' hn hn' hne (max n n')
  rw [← hdiff] at hnorm
  have hk : ((n : ℤ) - n' : ℤ) ≠ 0 := by omega
  have hrpos : 0 < ‖(((n : ℤ) - n' : ℤ) : ℚ_[2])‖ := by
    apply norm_pos_iff.2
    intro h; apply hk; exact_mod_cast h
  have hq0 : F (1 - d) n - F (1 - d) n' ≠ 0 := by
    intro h
    rw [h, Rat.cast_zero, norm_zero] at hnorm
    linarith
  refine ⟨fun h => hq0 (by rw [h]; ring), ?_⟩
  set q := F (1 - d) n - F (1 - d) n' with hq
  have e1 : ‖((q : ℚ) : ℚ_[2])‖ = (2 : ℝ) ^ (-padicValRat 2 q) := by
    rw [Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero hq0]
    push_cast; rfl
  set k : ℤ := (n : ℤ) - n' with hkdef
  have e2 : ‖((k : ℤ) : ℚ_[2])‖ = (2 : ℝ) ^ (-(padicValNat 2 (n.dist n') : ℤ)) := by
    rw [show ((k : ℤ) : ℚ_[2]) = (((k : ℚ)) : ℚ_[2]) by simp, Padic.eq_padicNorm,
      padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hk), padicValRat.of_int]
    have : k.natAbs = n.dist n' := by unfold Nat.dist; omega
    have h3 : padicValInt 2 k = padicValNat 2 (n.dist n') := by
      unfold padicValInt; rw [this]
    rw [h3]
    push_cast; rfl
  rw [e1, e2] at hnorm
  have h5 : (2 : ℝ) ^ (-padicValRat 2 q) = (2 : ℝ) ^ (-((1 + padicValNat 2 (n.dist n') : ℤ))) := by
    rw [hnorm, neg_add, zpow_add₀ (by norm_num)]
    simp; ring
  have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) h5
  push_cast at this ⊢
  linarith

theorem valuationLaw : ValuationLaw := by
  intro x₀ h4 n n' hn hn' hne
  obtain ⟨k, hk⟩ := h4
  have hodd : Odd (1 - x₀) := ⟨-2 * k, by omega⟩
  have := main_law (1 - x₀) hodd (by omega) n n' hn hn' hne
  rwa [sub_sub_cancel] at this

/-- **Unconditional**: every integer `x₀` is a root of at most one `S_n`. -/
theorem at_most_one_root (x₀ : ℤ) (n n' : ℕ) (h : (polyS n).eval x₀ = 0)
    (h' : (polyS n').eval x₀ = 0) : n = n' :=
  at_most_one_root_of_valuationLaw valuationLaw x₀ n n' h h'

#print axioms valuationLaw
#print axioms at_most_one_root
end GrokbotA217703
