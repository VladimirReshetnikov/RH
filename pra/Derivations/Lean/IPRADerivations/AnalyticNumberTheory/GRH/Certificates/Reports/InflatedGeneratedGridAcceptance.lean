import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.GeneratedSmallDivisorHarmonicEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.InflatedReportBoxMargin

/-!
# A common inflated margin pays both executable harmonic scans

The analytic margin is a standard-model premise. It gives acceptance of
the two finite checks, whose numeral receiver supplies the iPRA derivation.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.InflatedGeneratedGridAcceptance

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open Riemann.RiemannIPRA (termValue)
open WiderBoxMargin (InWiderBox)
open OneSidedReportScale (reportL reportJ)
open InflatedReportBoxMargin (regularizedProduct widerBoxesZeroFree_of_common_product)
open ReportGridAcceptance (principalFamilyBitUpTo read_principalFamilyBitUpTo)
open GeneratedNonprincipalReportGrids (generatedBitUpTo generated_accepts_of_wider_zero_free)
open GeneratedSmallDivisorHarmonicEndpoint (prove_small_divisor_harmonic_of_generated_acceptance)
open ComparatorHarmonicLogTransfer (reportSmallDivisorHarmonicSyntax)
open StandardGaussianFiniteFolds (eval_numeral)

/-- A positive product margin on the inflated report box pays both
literal checks up to the square-root cutoff. -/
theorem scans_accept_of_inflated_margin (d t : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (h : let Q := 18480*(d+1)
      letI : NeZero Q := ⟨by omega⟩
      ∀ z : ℂ, InWiderBox (reportL (t+100)) (reportJ Q (2*(t+100))+8) z →
        μ ≤ ‖regularizedProduct Q z‖) :
    termValue (principalFamilyBitUpTo (num (d+1)) (num ((t+100).sqrt)) (num (t+100)) : PTm 0) Fin.elim0 = 1 ∧
    termValue (generatedBitUpTo (num (d+1)) (num ((t+100).sqrt)) (num (t+100)) : PTm 0) Fin.elim0 = 1 := by
  let Q := 18480*(d+1)
  let : NeZero Q := ⟨by dsimp only [Q]; omega⟩
  have hQ : d+1 ∣ Q := ⟨18480,by dsimp only [Q]; omega⟩
  let n := t+100
  have hw := widerBoxesZeroFree_of_common_product (d+1) n Q hQ hμ h
  have principal := read_principalFamilyBitUpTo (num (d+1)) (num n.sqrt) (num n) Fin.elim0
  have generated := generated_accepts_of_wider_zero_free (num (d+1)) (num n.sqrt) (num n) Fin.elim0
  simp only [eval_numeral] at principal generated
  refine ⟨(principal (Nat.succ_pos _)).2 ?_, generated (Nat.succ_pos _) ?_⟩
  · intro q hq _ y hy
    let : NeZero q := ⟨(Nat.pos_of_mem_divisors hq).ne'⟩
    exact WiderBoxCountedGridPrecision.principal_gridCertified q (reportJ q y) (reportL n)
      (reportJ q y+8) (Nat.succ_pos _) (Nat.le_refl _) (hw q hq y hy).1
  · intro q hq _ χ hχ y hy
    exact (hw q hq y hy).2 χ hχ

/-- The same inflated margin supplies the closed harmonic derivation through
the generated executable checks at the fixed input numerals. -/
theorem prove_harmonic_via_generated_acceptance (d t : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (h : let Q := 18480*(d+1)
      letI : NeZero Q := ⟨by omega⟩
      ∀ z : ℂ, InWiderBox (reportL (t+100)) (reportJ Q (2*(t+100))+8) z →
        μ ≤ ‖regularizedProduct Q z‖) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx]
      (formula reportSmallDivisorHarmonicSyntax).subst (fun i => num (![t,d] i)) := by
  have ha := scans_accept_of_inflated_margin d t hμ h
  exact prove_small_divisor_harmonic_of_generated_acceptance d t ha.1 ha.2

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.InflatedGeneratedGridAcceptance
