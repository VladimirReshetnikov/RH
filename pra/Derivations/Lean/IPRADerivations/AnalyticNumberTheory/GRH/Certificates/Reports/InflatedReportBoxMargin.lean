import IPRADerivations.AnalyticNumberTheory.Zeta.RegularizedProductMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.ComparatorHarmonicLogTransfer

/-!
# One inflated product margin for both report cutoffs

A common lower bound at the inflated modulus covers both cutoffs for
each divisor character and supplies the bounded harmonic check.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.InflatedReportBoxMargin

open DirichletCharacter
open WiderBoxMargin (InWiderBox majorant majorant_pos)
open OneSidedReportScale (reportJ reportH reportL)
open WiderBoxReportEndpoint (ReportWiderBoxesZeroFree)

private theorem reportJ_mono {q Q y Y : ℕ} (hq : q ≤ Q) (hy : y ≤ Y) :
    reportJ q y ≤ reportJ Q Y := by
  have hH : reportH y ≤ reportH Y := by
    unfold reportH
    exact Nat.ceil_mono (Real.sqrt_le_sqrt (by exact_mod_cast hy))
  unfold reportJ
  gcongr

/-- The one enlarged box at any multiple of the degree covers every divisor
character at both cutoffs. Its single positive regularized product margin
therefore supplies the wider-box zero exclusions used by the Jensen grid. -/
theorem widerBoxesZeroFree_of_common_product (m n Q : ℕ) [NeZero Q] (hmQ : m ∣ Q)
    {μ : ℝ} (hμ : 0 < μ)
    (h : ∀ z : ℂ, InWiderBox (reportL n) (reportJ Q (2*n)+8) z →
      μ ≤ ‖regularizedProduct Q z‖) : ReportWiderBoxesZeroFree m n := by
  classical
  intro q hq y hy
  let : NeZero q := ⟨(Nat.pos_of_mem_divisors hq).ne'⟩
  have hqQ : q ∣ Q := (Nat.dvd_of_mem_divisors hq).trans hmQ
  have hq' := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Q)) hqQ
  have hy' : y ≤ 2*n := by rcases hy with rfl | rfl <;> omega
  have hJ := reportJ_mono hq' hy'
  have hJR : ((reportJ q y+8 : ℕ) : ℝ) ≤ ((reportJ Q (2*n)+8 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_le_add_right hJ 8)
  have nz (χ : DirichletCharacter ℂ q) (z : ℂ)
      (hz : InWiderBox (reportL n) (reportJ q y+8) z) : regularizedFactor χ z ≠ 0 := by
    have big : InWiderBox (reportL n) (reportJ Q (2*n)+8) z :=
      ⟨hz.1, hz.2.1, hz.2.2.trans (by linarith only [hJR])⟩
    have margin := factor_margin_of_inflated_product hqQ χ big (h z big)
    have hp : 0 < μ/((Q : ℝ)*(majorant Q (reportJ Q (2*n)+8) : ℝ)^(Q.totient-1)) := by
      have hM : (0 : ℝ) < majorant Q (reportJ Q (2*n)+8) := by exact_mod_cast majorant_pos _ _
      have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
      exact div_pos hμ (mul_pos hQ (pow_pos hM _))
    exact norm_pos_iff.mp (hp.trans_le margin)
  refine ⟨fun z hz => ?_, fun χ hχ z hz => ?_⟩
  · simpa only [regularizedFactor, ite_eq_left rfl, ite_true] using nz (1 : DirichletCharacter ℂ q) z hz
  · simpa only [regularizedFactor, ite_eq_right hχ] using nz χ z hz

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open ComparatorHarmonicLogTransfer (reportSmallDivisorHarmonicSyntax
  prove_small_divisor_harmonic_at_numerals)
open WiderBoxReportEndpoint (hasCharacterBounds_at_counted_precision)

/-- The report's single margin at the inflated modulus supplies the closed
bounded harmonic check at the prescribed numerals. -/
theorem prove_small_divisor_harmonic_of_inflated_margin (d t : ℕ)
    {μ : ℝ} (hμ : 0 < μ)
    (h : let Q := 18480*(d+1)
      letI : NeZero Q := ⟨by omega⟩
      ∀ z : ℂ, InWiderBox (reportL (t+100)) (reportJ Q (2*(t+100))+8) z →
        μ ≤ ‖regularizedProduct Q z‖) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      (formula reportSmallDivisorHarmonicSyntax).subst (fun i => num (![t,d] i)) := by
  let Q := 18480*(d+1)
  let : NeZero Q := ⟨by dsimp only [Q]; omega⟩
  have hQ : d+1 ∣ Q := ⟨18480, by dsimp only [Q]; omega⟩
  let n := t+100
  have hw := widerBoxesZeroFree_of_common_product (d+1) n Q hQ hμ h
  apply prove_small_divisor_harmonic_at_numerals
  intro q hq hsmall hqm
  have inherited : ReportWiderBoxesZeroFree q n := by
    intro r hr y hy
    have rm : r ∣ d+1 := (Nat.dvd_of_mem_divisors hr).trans hqm
    exact hw r (Nat.mem_divisors.mpr ⟨rm, by omega⟩) y hy
  exact hasCharacterBounds_at_counted_precision q n hq (hsmall.trans (Nat.sqrt_le_self n))
    (by omega) inherited q (Nat.mem_divisors.mpr ⟨dvd_rfl,hq.ne'⟩)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.InflatedReportBoxMargin
