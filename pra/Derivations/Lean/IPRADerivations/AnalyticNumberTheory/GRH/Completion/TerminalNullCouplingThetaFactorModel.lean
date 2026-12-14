import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorInputs

/-! Recover the cleared source at a generator from the individual factors.
The bounds for every argument already follow from its curve equations. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSubst (volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Algebra
open TerminalJetExponential (scales)
open MinorSubst (degreeWord)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open TerminalModelNumerals (Generated)
open TerminalModelInstances (all_iff)
open WordField (paddedDegree)
open ModularArithmetic (period_of_square)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {x : M.V}

theorem factor_source_of_rows (s : CurveBranch) (a : FamilyNetwork 1) (gen : Generated M x)
    (h f g : PTm 2) (H c B b D I d R S U V C T Z A k z u y : PTm 1)
    (hp : prime a.p ∈ theory M x)
    (packet : parameterPacket (pw a.p (d+d)) a.p D I R S U V ∈ theory M x)
    (rows : curveRows s (theory M x) f a H b D I d T Z A B k u)
    (factors : factorInputs (theory M x) h f g a.p (d+d) D R S
      (MonicBasis.basis (pw a.p (d+d)) D one) d (volume (curveNetwork s a H d).Q b a.m)
      ((b*a.m)*H) z u y) :
    let v := curveNetwork s a H d
    (factorSource h v H c b D d R S C k z ≐
      clearedSource v b d D R S (factorWords g v H c b D d R S C k y)
        (fieldExponent f v b D d H c k u)) ∈ theory M x := by
  intro v
  have ord := word_orders_of_curve_inputs s gen f _ _ _ _ _ _ _ _ _ _ _ _ _ _ rows
  have eqs := matches_of_factor_inputs gen h f g _ _ _ _ _ _ _ _ _ _ _ _ factors
  have ctx := prepend hp (prepend packet (prepend ord (prepend eqs
    (by simp [Uses] : Uses (theory M x) []))))
  exact close (maximal M x) ctx (factor_source_eq h f g v H c b D I d R S U V C k z u y
    (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3))

#print axioms factor_source_of_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
