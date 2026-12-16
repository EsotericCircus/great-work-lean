module

public import GreatWorkLean.EpistemicLedger
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Niven's Theorem for Rational Cosines

Elementary integer-recurrence formalization of Niven's theorem (`[FORMAL]`):
if `cos (j * π / n) = q` for `q : ℚ`, `j : ℤ`, and `0 < n`, then
`2 * q` is an integer and `q ∈ {-1, -1/2, 0, 1/2, 1}`.

This closes the remaining Lean 4 target in `OPEN_PROBLEMS.md` Item #2
and establishes irrationality of `cos (π / 5)` and `cos (π / 7)` via
strict monotonicity on `[0, π]`.
-/

namespace NivenCos

/-- Cleared-denominator scaled sequence tracking `v ^ m * (2 * cos (m * θ))`. -/
@[expose] public def scaledTwiceCos (u v : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => u
  | m + 2 => u * scaledTwiceCos u v (m + 1) - v ^ 2 * scaledTwiceCos u v m

/-- Recurrence invariant: `(scaledTwiceCos u v m : ℝ) / v ^ m = 2 * cos (m * θ)`. -/
public theorem scaledTwiceCos_eq (u v : ℤ) (hv : (v : ℝ) ≠ 0) (θ : ℝ)
    (hθ : 2 * Real.cos θ = (u : ℝ) / (v : ℝ)) (m : ℕ) :
    (scaledTwiceCos u v m : ℝ) / (v : ℝ) ^ m = 2 * Real.cos ((m : ℝ) * θ) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    simp [scaledTwiceCos]
  | one =>
    simpa [scaledTwiceCos] using hθ.symm
  | more k ih0 ih1 =>
    have htrig :
        Real.cos (((k + 2 : ℕ) : ℝ) * θ) + Real.cos ((k : ℝ) * θ) =
          2 * Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.cos θ := by
      have ha : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by
        push_cast; ring
      have hs : (k : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by
        push_cast; ring
      rw [ha, hs, Real.cos_add, Real.cos_sub]
      ring
    have hpow1 : (v : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hv
    have hpowk : (v : ℝ) ^ k ≠ 0 := pow_ne_zero _ hv
    calc
      (scaledTwiceCos u v (k + 2) : ℝ) / (v : ℝ) ^ (k + 2)
          = ((u : ℝ) * (scaledTwiceCos u v (k + 1) : ℝ) -
              (v : ℝ) ^ 2 * (scaledTwiceCos u v k : ℝ)) / (v : ℝ) ^ (k + 2) := by
            simp only [scaledTwiceCos]; push_cast; ring
      _ = ((u : ℝ) / (v : ℝ)) * ((scaledTwiceCos u v (k + 1) : ℝ) / (v : ℝ) ^ (k + 1)) -
            ((scaledTwiceCos u v k : ℝ) / (v : ℝ) ^ k) := by
            field_simp; ring
      _ = (2 * Real.cos θ) * (2 * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) -
            2 * Real.cos ((k : ℝ) * θ) := by
            rw [← hθ, ih1, ih0]
      _ = 2 * Real.cos (((k + 2 : ℕ) : ℝ) * θ) := by
            linarith

/-- Modular congruence: for `m ≥ 1`, `scaledTwiceCos u v m ≡ u ^ m (mod v)`. -/
public theorem scaledTwiceCos_mod (u v : ℤ) (m : ℕ) :
    ∃ t : ℤ, scaledTwiceCos u v (m + 1) = u ^ (m + 1) + v * t := by
  induction m with
  | zero =>
    exact ⟨0, by simp [scaledTwiceCos]⟩
  | succ k ih =>
    rcases ih with ⟨t, ht⟩
    refine ⟨u * t - v * scaledTwiceCos u v k, ?_⟩
    simp only [scaledTwiceCos, ht]
    ring

/-- Integer specialization: if `cos (j * π / n) = q` with `q : ℚ` and `0 < n`,
then `2 * q` has denominator `1` (`(2 * q).den = 1`). -/
public theorem niven_twice_cos_int (j : ℤ) (n : ℕ) (hn : 0 < n) (q : ℚ)
    (hq : Real.cos ((j : ℝ) * Real.pi / (n : ℝ)) = (q : ℝ)) :
    (2 * q).den = 1 := by
  set r : ℚ := 2 * q
  set u : ℤ := r.num
  set v : ℕ := r.den
  have hv_pos : 0 < v := r.pos
  have hv_real : ((v : ℤ) : ℝ) ≠ 0 := by positivity
  have h2cos : 2 * Real.cos ((j : ℝ) * Real.pi / (n : ℝ)) = (u : ℝ) / ((v : ℤ) : ℝ) := by
    have hr : (r : ℝ) = 2 * (q : ℝ) := by push_cast [r]; ring
    rw [hq, ← hr, Rat.cast_def]
    push_cast [u, v]
    rfl
  have hrec := scaledTwiceCos_eq u (v : ℤ) hv_real ((j : ℝ) * Real.pi / (n : ℝ)) h2cos n
  have hn_real : (n : ℝ) ≠ 0 := by positivity
  have hangle : (n : ℝ) * ((j : ℝ) * Real.pi / (n : ℝ)) = (j : ℝ) * Real.pi := by
    field_simp
  rw [hangle, Real.cos_int_mul_pi] at hrec
  have hsign : ∃ eps : ℤ, (-1 : ℝ) ^ j = (eps : ℝ) := by
    rcases Int.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨1, ?_⟩
      rw [show k + k = 2 * k by ring, zpow_mul]
      norm_num
    · refine ⟨-1, ?_⟩
      rw [zpow_add₀ (by norm_num), zpow_mul]
      norm_num
  rcases hsign with ⟨eps, heps⟩
  rw [heps] at hrec
  have hpow_ne : ((v : ℤ) : ℝ) ^ n ≠ 0 := pow_ne_zero _ hv_real
  have heq_real :
      (scaledTwiceCos u (v : ℤ) n : ℝ) =
        2 * (eps : ℝ) * ((v : ℤ) : ℝ) ^ n :=
    (div_eq_iff hpow_ne).mp hrec
  have heq_int : scaledTwiceCos u (v : ℤ) n = (v : ℤ) ^ n * (2 * eps) := by
    have hcast :
        ((scaledTwiceCos u (v : ℤ) n : ℤ) : ℝ) =
          (((v : ℤ) ^ n * (2 * eps) : ℤ) : ℝ) := by
      push_cast
      rw [heq_real]
      simp only [Int.cast_natCast]
      ring
    exact Int.cast_injective hcast
  have hdvd_scaled : (v : ℤ) ∣ scaledTwiceCos u (v : ℤ) n := by
    rw [heq_int]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    refine ⟨(v : ℤ) ^ m * (2 * eps), ?_⟩
    rw [pow_succ']
    ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨t, ht⟩ := scaledTwiceCos_mod u (v : ℤ) m
  have hdvd_un : (v : ℤ) ∣ u ^ (m + 1) := by
    have hsub : scaledTwiceCos u (v : ℤ) (m + 1) - (v : ℤ) * t = u ^ (m + 1) := by omega
    rw [← hsub]
    exact dvd_sub hdvd_scaled (dvd_mul_right _ _)
  have hdvd_nat : v ∣ u.natAbs ^ (m + 1) := by
    have hnat := Int.natAbs_dvd_natAbs.mpr hdvd_un
    simpa [Int.natAbs_pow] using hnat
  have hcop : Nat.Coprime v (u.natAbs ^ (m + 1)) := r.reduced.symm.pow_right (m + 1)
  have hdvd_one : v ∣ 1 := by
    have hgcd := Nat.dvd_gcd (dvd_refl v) hdvd_nat
    rwa [hcop.gcd_eq_one] at hgcd
  exact Nat.dvd_one.mp hdvd_one

/-- **Niven's Theorem**: every rational value of `cos (j * π / n)` (`n > 0`)
lies in `{-1, -1/2, 0, 1/2, 1}`. -/
public theorem niven_cosine_thm (j : ℤ) (n : ℕ) (hn : 0 < n) (q : ℚ)
    (hq : Real.cos ((j : ℝ) * Real.pi / (n : ℝ)) = (q : ℝ)) :
    q = -1 ∨ q = -1 / 2 ∨ q = 0 ∨ q = 1 / 2 ∨ q = 1 := by
  have hden := niven_twice_cos_int j n hn q hq
  set r : ℚ := 2 * q
  set u : ℤ := r.num
  have hr_eq : r = (u : ℚ) := by
    calc
      r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
      _ = (u : ℚ) := by rw [hden]; simp [u]
  have hlo_r : (-1 : ℝ) ≤ (q : ℝ) := by
    rw [← hq]
    exact Real.neg_one_le_cos _
  have hhi_r : (q : ℝ) ≤ 1 := by
    rw [← hq]
    exact Real.cos_le_one _
  have hlo_q : (-1 : ℚ) ≤ q := by exact_mod_cast hlo_r
  have hhi_q : q ≤ (1 : ℚ) := by exact_mod_cast hhi_r
  have hlo_u : (-2 : ℤ) ≤ u := by
    have : ((-2 : ℤ) : ℚ) ≤ (u : ℚ) := by
      rw [← hr_eq]
      dsimp [r]
      linarith
    exact Int.cast_le.mp this
  have hhi_u : u ≤ (2 : ℤ) := by
    have : (u : ℚ) ≤ ((2 : ℤ) : ℚ) := by
      rw [← hr_eq]
      dsimp [r]
      linarith
    exact Int.cast_le.mp this
  have h2q : 2 * q = (u : ℚ) := hr_eq
  rcases (by omega : u = -2 ∨ u = -1 ∨ u = 0 ∨ u = 1 ∨ u = 2) with
    hu | hu | hu | hu | hu
  · rw [hu] at h2q; norm_num at h2q; left; linarith
  · rw [hu] at h2q; norm_num at h2q; right; left; linarith
  · rw [hu] at h2q; norm_num at h2q; right; right; left; linarith
  · rw [hu] at h2q; norm_num at h2q; right; right; right; left; linarith
  · rw [hu] at h2q; norm_num at h2q; right; right; right; right; linarith

/-- Monotonicity corollary: `cos (π / 5)` is irrational (`1/2 < cos (π / 5) < 1`). -/
public theorem niven_cos_pi_fifth_irrat :
    ¬ ∃ q : ℚ, Real.cos (Real.pi / 5) = (q : ℝ) := by
  rintro ⟨q, hq⟩
  have hangle : Real.cos ((1 : ℤ) * Real.pi / (5 : ℕ)) = (q : ℝ) := by
    simpa using hq
  have hfive := niven_cosine_thm 1 5 (by omega) q hangle
  have hlt1 : Real.cos (Real.pi / 5) < Real.cos 0 := by
    apply Real.strictAntiOn_cos
    · constructor <;> linarith [Real.pi_pos]
    · constructor <;> linarith [Real.pi_pos]
    · positivity
  have hlt2 : Real.cos (Real.pi / 3) < Real.cos (Real.pi / 5) := by
    apply Real.strictAntiOn_cos
    · constructor <;> linarith [Real.pi_pos]
    · constructor <;> linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  rw [Real.cos_zero] at hlt1
  rw [Real.cos_pi_div_three] at hlt2
  rw [hq] at hlt1 hlt2
  rcases hfive with rfl | rfl | rfl | rfl | rfl <;>
    (push_cast at hlt1 hlt2; linarith)

/-- Monotonicity corollary: `cos (π / 7)` is irrational (`1/2 < cos (π / 7) < 1`). -/
public theorem niven_cos_pi_seventh_irrat :
    ¬ ∃ q : ℚ, Real.cos (Real.pi / 7) = (q : ℝ) := by
  rintro ⟨q, hq⟩
  have hangle : Real.cos ((1 : ℤ) * Real.pi / (7 : ℕ)) = (q : ℝ) := by
    simpa using hq
  have hfive := niven_cosine_thm 1 7 (by omega) q hangle
  have hlt1 : Real.cos (Real.pi / 7) < Real.cos 0 := by
    apply Real.strictAntiOn_cos
    · constructor <;> linarith [Real.pi_pos]
    · constructor <;> linarith [Real.pi_pos]
    · positivity
  have hlt2 : Real.cos (Real.pi / 3) < Real.cos (Real.pi / 7) := by
    apply Real.strictAntiOn_cos
    · constructor <;> linarith [Real.pi_pos]
    · constructor <;> linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  rw [Real.cos_zero] at hlt1
  rw [Real.cos_pi_div_three] at hlt2
  rw [hq] at hlt1 hlt2
  rcases hfive with rfl | rfl | rfl | rfl | rfl <;>
    (push_cast at hlt1 hlt2; linarith)

/-- Realization witness table showing all five Niven values are attained. -/
public theorem niven_cos_witness_table :
    Real.cos ((0 : ℤ) * Real.pi / (1 : ℕ)) = ((1 : ℚ) : ℝ) ∧
    Real.cos ((1 : ℤ) * Real.pi / (3 : ℕ)) = ((1 / 2 : ℚ) : ℝ) ∧
    Real.cos ((1 : ℤ) * Real.pi / (2 : ℕ)) = ((0 : ℚ) : ℝ) ∧
    Real.cos ((2 : ℤ) * Real.pi / (3 : ℕ)) = ((-1 / 2 : ℚ) : ℝ) ∧
    Real.cos ((1 : ℤ) * Real.pi / (1 : ℕ)) = ((-1 : ℚ) : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Real.cos_zero]
  · simp [Real.cos_pi_div_three]
  · simp [Real.cos_pi_div_two]
  · have h : (2 : ℤ) * Real.pi / (3 : ℕ) = Real.pi - Real.pi / 3 := by
      push_cast; ring
    rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  · simp [Real.cos_pi]

/-! ### Epistemic Ledger Gates -/

/-- Formal theorem certificate wrapping `niven_cosine_thm`. -/
public theorem niven_cosine_formal :
    EpistemicDerivation .formal
      (∀ (j : ℤ) (n : ℕ), 0 < n → ∀ q : ℚ,
        Real.cos ((j : ℝ) * Real.pi / (n : ℝ)) = (q : ℝ) →
        q = -1 ∨ q = -1 / 2 ∨ q = 0 ∨ q = 1 / 2 ∨ q = 1) :=
  EpistemicDerivation.formalProof niven_cosine_thm

/-- Empirical-angle conjecture remains explicitly quarantined as a hypothesis. -/
public theorem empirical_rational_angle_hyp (θ : ℝ) (q : ℚ)
    (hq : Real.cos θ = (q : ℝ)) :
    EpistemicDerivation .hypothesis
      (q = -1 ∨ q = -1 / 2 ∨ q = 0 ∨ q = 1 / 2 ∨ q = 1) := by
  refine EpistemicDerivation.liftHypothesis
    (EpistemicDerivation.hypothesisClaim
      (P := ∃ j : ℤ, ∃ n : ℕ, 0 < n ∧ θ = (j : ℝ) * Real.pi / (n : ℝ))) ?_
  rintro ⟨j, n, hn, rfl⟩
  exact EpistemicDerivation.formalProof (niven_cosine_thm j n hn q hq)

end NivenCos
