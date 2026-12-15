import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTaylorRational
import IPRADerivations.Analysis.Exponential.FiniteSeries.RationalQuadraticSeries
import IPRADerivations.Algebra.FiniteSeries.ScalarPowerSeries

/-! # One scaled rational series for all coefficients of a corrected curve

The same integer derivative table A and signed correction h serve
at every index through d. Neither the modulus nor the parameter X
enters the construction of the rational coefficient table. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.DividedPowers
open TerminalJetExponential (inertDegree)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num not_dvd_num num_le)
open ModularArithmetic (primePowerInverse prime_power_inverse)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (integral)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open RationalQuadraticExponential (series series_at subst_series)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaledRationalBody : PTm 2 :=
  let p := fstT (fstT (var 1))
  let k := sndT (fstT (var 1))
  let y := entry (sndT (var 1)) (var 0)
  scalarResidue p k (multiply (natCode (pw p (var 0))) y)

def scaledRationalSeries (p k F R S X d Y : PTm n) :=
  scalarPowerSeries scaledRationalBody (pw p k) F R S X (succ d) (pairT (pairT p k) Y)
ipra_subst scaledRationalSeries [subst_scalarPowerSeries,pw]

theorem scaled_rational_at (p k F R S X d Y m : PTm n) (hm : Γ ⊢[PRAAx] le m d) :
    Γ ⊢[PRAAx] entry (scaledRationalSeries p k F R S X d Y) m ≐
      scaledRationalAt p k F R S X m (entry Y m) := by
  refine (scalar_power_at scaledRationalBody _ _ _ _ _ _ _ _ (Common.lt_succ_of_le hm)).eqTrans ?_
  have e : Γ ⊢[PRAAx] inst2 scaledRationalBody m (pairT (pairT p k) Y) ≐
      scalarResidue p k (multiply (natCode (pw p m)) (entry Y m)) := by
    ipra_eval [scaledRationalBody,subst_scalarResidue,subst_multiply,subst_natCode,pw,subst_entry]
  ipra_rw [e] using [subst_coeffScale]

theorem weighted_rational_series (p k F R S X d T A h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : Γ ⊢[PRAAx] weightedRows p k F R S T A d) :
    let q := pw p k
    let V := actionScalar q F R S (signedResidue p k h)
    Γ ⊢[PRAAx] jetRescale q F R S (succ d) X
      (jetMul q F R S (succ d) T (quadraticSeries p k F R S d V)) ≐
      scaledRationalSeries p k F R S X d (series p d A h) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hp,hq,hF,hR,rows] using [pw,subst_prime,subst_weightedRows,
    subst_jetRescale,subst_jetMul,subst_quadraticSeries,subst_actionScalar,subst_signedResidue,
    subst_scaledRationalSeries,subst_series]
  have hm := Common.le_of_lt_succ hi
  refine (weighted_taylor_at _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR rows hm).eqTrans ?_
  refine .eqTrans ?_ (scaled_rational_at _ _ _ _ _ _ _ _ _ hm).eqSymm
  exact (taylor_rational_at _ _ _ _ _ _ _ _ _ _ hp (series_at _ _ _ _ _ hm)).andE₂

theorem curve_rational_series (p k F R S X d a A h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : let q := pw p k
      Γ ⊢[PRAAx] rawTaylorRows p k F R S (curveHistory q F R S a (coeffZero q F) d) A d) :
    let q := pw p k
    let V := actionScalar q F R S (signedResidue p k h)
    Γ ⊢[PRAAx] curveSeries p k F R S X d a V ≐
      scaledRationalSeries p k F R S X d (series p d A h) :=
  weighted_rational_series _ _ _ _ _ _ _ _ _ _ hp hq hF hR
    (weighted_rows_of_raw _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) rows)

#print axioms weighted_rational_series
#print axioms scaled_rational_at
#print axioms curve_rational_series

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
