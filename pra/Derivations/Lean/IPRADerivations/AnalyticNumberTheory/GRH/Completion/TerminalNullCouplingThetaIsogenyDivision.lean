import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaParameterQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaProjectInverse
import IPRADerivations.Algebra.FiniteSeries.TaylorDilation

/-! # The normalized quotient of a rescaled parameter

Keep the quotient at the original precision. Its dilation recovers
each coefficient as soon as divisibility holds at that index. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open HeckeColengthResidueAdd (sumVector subst_sumVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dividedParameter (q p D d A : PTm n) :=
  jetScale q D (succ d) one (indexQuotient p D (succ d) A)
ipra_subst dividedParameter [subst_jetScale,subst_indexQuotient]

theorem divided_parameter_at (q p D d A j : PTm n) (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] entry (dividedParameter q p D d A) j ≐
      scalarVector q D one (quotientVector (pw p j) D (entry A j)) :=
  (jet_scale_at _ _ _ _ _ _ hj).eqTrans (scalar_right_congr _ _ _ (index_quotient_at _ _ _ _ _ hj))

theorem divided_parameter_normal (q p D d A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let Y := dividedParameter q p D d A
    Γ ⊢[PRAAx] jetScale q D (succ d) one Y ≐ Y := by
  unfold dividedParameter
  exact (jet_scale_comp _ _ _ _ _ _ hq).eqTrans
    (jet_scale_congr _ _ _ (one_mul _) (.eqRefl _))

theorem divided_parameter_dilation (q p D d A j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] lt j (succ d))
    (norm : Γ ⊢[PRAAx] scalarVector q D one (entry A j) ≐ entry A j)
    (div : Γ ⊢[PRAAx] vectorMultiple D (pw p j) (entry A j)) :
    Γ ⊢[PRAAx] entry (jetDilation q D (succ d) p (dividedParameter q p D d A)) j ≐ entry A j := by
  refine (jet_dilation_at _ _ _ _ _ _ hj).eqTrans ?_
  refine (scalar_right_congr _ _ _ (divided_parameter_at _ _ _ _ _ _ hj)).eqTrans ?_
  refine (scalar_vector_multiply _ _ _ _ _ hq).eqTrans ?_
  ipra_rw [Common.mul_one_right] using [subst_scalarVector]
  exact exact_quotient _ _ _ _ (pw_one_le hp _) norm div

theorem project_divided_parameter (q p D I R S U V d A j : PTm n)
    (packet : Γ ⊢[PRAAx] parameterPacket q p D I R S U V)
    (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] entry (projectJet p I (succ d) (dividedParameter q p D d A)) j ≐
      scalarVector p I one (quotientVector (pw p j) D (entry A j)) := by
  refine (project_jet_at _ _ _ _ _ hj).eqTrans ?_
  exact (scalar_right_congr _ _ _ (divided_parameter_at _ _ _ _ _ _ hj)).eqTrans
    (project_normalize _ _ _ _ _ _ _ _ _ packet)

#print axioms divided_parameter_at
#print axioms divided_parameter_normal
#print axioms divided_parameter_dilation
#print axioms project_divided_parameter

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
