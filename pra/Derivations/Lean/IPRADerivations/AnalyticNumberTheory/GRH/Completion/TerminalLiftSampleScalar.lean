import IPRADerivations.Analysis.Polynomials.Horner.RationalAffineEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceImaginary
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSignReader

/-! # One polynomial for both signs of the level scalar

The coefficients are fixed before the root grid is refined. Evaluation
at each label then approximates the scalar selected by the lift reader. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRationalReciprocal (qone)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalConstantEvaluation (affine affine_value)
open RationalMonicProductResidual (imaginaryUnit)
open TerminalGeneratorReadback (value subst_value)
open TerminalLatticeSource (observed imaginaryCost imaginary_sample)
open TerminalLiftPayload.Family (info read)
open TerminalRateSelected (certified)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t I J m : PTm 1) {w : PTm 1}

def scalarPolynomial := affine (branchScalar s x t I zero) J m

theorem sampled_scalar (d : Data 1) (A T U i j h F u D : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (cert : Γ ⊢[PRAAx] certified s x t w I)
    (hm : Γ ⊢[PRAAx] le one m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (square : Γ ⊢[PRAAx] imaginaryUnit F J m)
    (hd : Γ ⊢[PRAAx] le one D) (hu : Γ ⊢[PRAAx] le (imaginaryCost F J m D) u)
    (gen : Γ ⊢[PRAAx] d.generator ≐ observed F m u)
    (hi : Γ ⊢[PRAAx] lt i m) :
    let ε := read (signReader J m) i j h U (info d A T (var 0))
    Γ ⊢[PRAAx] distanceBounded (value (scalarPolynomial s x t I J m) m (entry d.generator i))
      (branchScalar s x t I ε) one D := by
  let v := value J m (entry d.generator i)
  have a : Γ ⊢[PRAAx] distanceBounded (qmul v v) (qnegative qone) one D := by
    unfold v
    ipra_rw [gen] using [subst_qmul,subst_value,subst_entry]
    exact imaginary_sample F J m u D i hm rank square hd hu hi
  have e := branchScalar_congr s x t I (sign_read (Γ := Γ) J m d A T U i j h)
  refine distance_congr (affine_value _ _ _ hm).eqSymm e.eqSymm (.eqRefl _) (.eqRefl _) ?_
  exact branch_interpolation s x t I srcF srcG six large orig cert hd a

#print axioms sampled_scalar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
