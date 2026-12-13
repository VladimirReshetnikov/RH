import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteSpacedTerm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSitePolynomial

/-! A retained filling evaluated at t^W agrees with the ordinary sample at t of its spaced vector. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalHorner (qmul evaluate)
open GaussianRationalFiniteSum (sum)
open HeckeColengthResidueSums (weightedVector)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon subst_fillingPolynomial
  subst_fillingHorizon filling_polynomial_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem filling_sample (p k J W F b r t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hw : Γ ⊢[PRAAx] le one W) (room : Γ ⊢[PRAAx] lt (W * fillingHorizon F b r) J) :
    let P := fillingPolynomial F b r
    let d := fillingHorizon F b r
    Γ ⊢[PRAAx] qAgrees p k
      (visibleNat (value J (polynomialVector (pw p k) J W P d) t))
      (evaluate P (visibleNat (pw t W))) := by
  intro P d
  ipra_rw [(shift_origin (pw p k) J W P d hw).eqSymm] using [subst_qAgrees,subst_visibleNat,subst_value]
  refine q_agree_congr (.eqRefl _) (SourceEvaluation.expansion P d _ (filling_polynomial_length F b r)).eqSymm ?_
  refine sample_weighted shiftWeight shiftCell SourceEvaluation.body p k J t (succ d)
    (shiftData (pw p k) J W P d zero) (SourceEvaluation.data P d (visibleNat (pw t W))) hp ?_
  dsimp only [P,d]
  ipra_enter [hj] with [hp,room] using [subst_prime,subst_fillingHorizon,
    subst_fillingPolynomial,subst_shiftData,SourceEvaluation.subst_data,subst_visibleNat]
  exact spaced_term _ _ _ _ _ _ _ _ _ hp room hj

theorem spaced_sample (p k J W D s i t : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hw : Γ ⊢[PRAAx] le one W) (room : Γ ⊢[PRAAx] lt (W * MinorSite.degree D s i) J) :
    Γ ⊢[PRAAx] qAgrees p k
      (visibleNat (value J (polynomialVector (pw p k) J W (MinorSite.polynomial D s i)
        (MinorSite.degree D s i)) t))
      (evaluate (MinorSite.polynomial D s i) (visibleNat (pw t W))) :=
  filling_sample p k J W (retainedFilling (tupleFamily D s) i)
    (MinorSite.radix D s) (MinorSite.count D s) t hp hw room

#print axioms filling_sample
#print axioms spaced_sample

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
