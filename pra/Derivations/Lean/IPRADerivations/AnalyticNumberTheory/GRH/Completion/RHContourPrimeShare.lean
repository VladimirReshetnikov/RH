import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealShares
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.GeometricPrimeCoefficientMass
import IPRADerivations.Core.SumTactics

/-! A uniform bound for the prime part of a signed Mellin weight.
Use the Chebyshev estimate only up to the panel cutoff T, even if
the coefficient program uses a much larger factorial denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourPrimeShare

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicChebyshev (psi_le wt)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLambda (lam_d0)
open LeanProofs.IPRA.AnalyticNumberTheory.LcmUpto (LamB inst2_LamB)
open LeanProofs.IPRA.AnalyticNumberTheory.WeightedMangoldt (Lam)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalMetric (bounded)
open GeometricPrimeCoefficientMass (coefficient_at)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderHarmonicBound (SmoothingData twistedResidue twisted_residue_le_two)
open PrimeRemainderMellinPrimeRows (normalizedPrefix panelMass sourceMass source_mass_positive pad_numerator)
open PrimeRemainderRationalCutoffMonotonicity (body body_at parameters subst_parameters numerator)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem at_index (d q M F B i a b : PTm n) :
    let L := Lam wt i (pairT M F)
    Γ ⊢[PRAAx] le (one*(twistedResidue d q i*L*quo B i*monus a (b*i))) (two*B*a*L) := by
  intro L
  ipra_cases (zero_or_succ i) as [hz,hi]
  · ipra_le! with [lam_d0 (w := wt) (y := pairT M F) hz] using [L]
  · have h := Common.mul_le_mul
      (Common.mul_le_mul (mul_le_mul_right L (twisted_residue_le_two d q i))
        (Division.quo_le_self (x := B) hi)) (Common.monus_le_self a (b*i))
    exact le_congr (by ipra_ring) (by ipra_ring) h

variable (s : SmoothingData)

theorem sum (N a b x : PTm n) :
    let M := scalarAt s.mesh x
    let F := fact (scalarAt s.horizon x)
    let B := fact (scalarAt s.cutoff x)
    Γ ⊢[PRAAx] le (numerator (arithmeticCoefficient s) N a b x)
      (two*B*a*ap2 (sumF (LamB wt)) N (pairT M F)) := by
  dsimp only
  unfold numerator
  ipra_sum_lin on N [hi] using [subst_parameters,subst_scalarAt,fact,subst_ap2]
  ipra_scope i sh Δ shifting [a,b,x]
  ipra_rw [body_at]
  rw [coefficient_at,inst2_LamB]
  exact at_index _ _ _ _ _ i a' b'

theorem bound (a b k T x : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (hK : Γ ⊢[PRAAx] le k T) (endpt : Γ ⊢[PRAAx] le a (b*k))
    (hm : Γ ⊢[PRAAx] le one (scalarAt s.mesh x))
    (height : Γ ⊢[PRAAx] le (scalarAt s.mesh x*pw two (two*(two*T))) (scalarAt s.horizon x)) :
    Γ ⊢[PRAAx] bounded (normalizedPrefix s a b k x) (num 8*T) b := by
  let B := fact (scalarAt s.cutoff x)
  have total := le_trans (sum (Γ := Γ) s (succ T) a b x)
    (mul_le_mul_left (two*B*a) (psi_le hm height))
  have cost := le_congr (pad_numerator (arithmeticCoefficient s) k T a b x hK endpt) (.eqRefl _) total
  have den : Γ ⊢[PRAAx] le one (panelMass s a b x) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (source_mass_positive _ _) ha) hb
  refine bounded_radius_mono _ _ _ _ _ den hb ?_ (radius_bounded _ _ den)
  exact le_congr (.eqRefl _) (by unfold panelMass sourceMass; dsimp only [B]; ipra_ring)
    (mul_le_mul_right b cost)

#print axioms sum
#print axioms bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourPrimeShare
