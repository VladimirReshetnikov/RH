import IPRADerivations.Algebra.FiniteSeries.ParameterQuotient
import IPRADerivations.Algebra.FiniteSeries.TaylorDilation

/-! # The normalized quotient of a rescaled parameter

Keep the quotient at the original precision. Its dilation recovers
each coefficient as soon as divisibility holds at that index. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector)
open Coefficients CoordinateCoefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem project_normalized_vector (q p D I A : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q)
    (div : Γ ⊢[PRAAx] dvd p q) (hi : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] scalarVector p I one (scalarVector q D one A) ≐ scalarVector p I one A :=
  (project_scale _ _ _ _ _ _ hp hq div hi).eqTrans (shrink_scalar _ _ _ _ hp (le_refl _))

variable [Coefficients]

def dividedParameter (q p D d A : PTm n) :=
  jetScale q D (succ d) one (indexQuotient p D (succ d) A)
omit [Coefficients] in
ipra_subst dividedParameter [subst_jetScale,subst_indexQuotient]

theorem divided_parameter_at (q p D d A j : PTm n) (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] entry (dividedParameter q p D d A) j ≐
      coeffScale q D one (quotientVector (pw p j) D (entry A j)) :=
  (jet_scale_at _ _ _ _ _ _ hj).eqTrans (scalar_right_congr _ _ _ (index_quotient_at _ _ _ _ _ hj))

theorem divided_parameter_normal (q p D d A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let Y := dividedParameter q p D d A
    Γ ⊢[PRAAx] jetScale q D (succ d) one Y ≐ Y := by
  unfold dividedParameter
  exact (jet_scale_comp _ _ _ _ _ _ hq).eqTrans
    (jet_scale_congr _ _ _ (one_mul _) (.eqRefl _))

variable [CoordinateCoefficients]

theorem divided_parameter_dilation (q p D d A j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] lt j (succ d))
    (norm : Γ ⊢[PRAAx] coeffScale q D one (entry A j) ≐ entry A j)
    (div : Γ ⊢[PRAAx] vectorMultiple D (pw p j) (entry A j)) :
    Γ ⊢[PRAAx] entry (jetDilation q D (succ d) p (dividedParameter q p D d A)) j ≐ entry A j := by
  refine (jet_dilation_at _ _ _ _ _ _ hj).eqTrans ?_
  refine (scalar_right_congr _ _ _ (divided_parameter_at _ _ _ _ _ _ hj)).eqTrans ?_
  refine (scale_mul _ _ _ _ _ hq).eqTrans ?_
  ipra_rw [Common.mul_one_right] using [subst_coeffScale]
  exact exact_quotient _ _ _ _ (pw_one_le hp _) norm div

theorem project_divided_at (q p D I d A j : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q)
    (div : Γ ⊢[PRAAx] dvd p q) (hi : Γ ⊢[PRAAx] le I D)
    (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] entry (projectJet p I (succ d) (dividedParameter q p D d A)) j ≐
      scalarVector p I one (quotientVector (pw p j) D (entry A j)) := by
  refine (project_jet_at _ _ _ _ _ hj).eqTrans ?_
  have eq := divided_parameter_at q p D d A j hj
  rw [coordinate_scale] at eq
  exact (scalar_coordinate_congr _ _ _ eq).eqTrans (project_normalized_vector _ _ _ _ _ hp hq div hi)

#print axioms divided_parameter_at
#print axioms divided_parameter_normal
#print axioms divided_parameter_dilation
#print axioms project_normalized_vector
#print axioms subst_dividedParameter
#print axioms project_divided_at

end LeanProofs.IPRA.Algebra.FiniteSeries
