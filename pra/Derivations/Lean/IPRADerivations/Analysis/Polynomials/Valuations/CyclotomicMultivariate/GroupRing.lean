import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.CharacterEvaluation
import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Increment
import IPRADerivations.Analysis.Polynomials.Valuations.CyclotomicMultivariate.Twist

/-!
# Group-ring values of the simultaneous twists

A row (C,E) contributes C ψ(E)ʲ to the value of the group-ring
element at ψʲ. This is the ordinary matrix polynomial evaluated
at I+X, where Xᵢ = Zᵢʲ−I is the point used for specialization.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open RationalBlockTriangular (matAdd_comm subst_matAdd)
open RationalCyclicAction (power subst_power)
open RationalMatrixAlgebra
open RationalMatrixHorner.Multivariate (raised character character_power groupSum subst_groupSum
  groupSum_eq groupTerms groupTerms_at data coefficient value increment subst_increment increment_at)
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem raised_roots (p U m H s R j : PTm n) :
    Γ ⊢[PRAAx] raised m (rootList p U m H s R)
      (increment m (substitution p U m H s R j) s s) s j := by
  unfold raised
  ipra_enter [hi] using [subst_matEq,subst_entry,subst_power,subst_rootList,subst_increment,
    subst_substitution]
  ipra_rw [increment_at _ _ hi,substitution_at _ _ _ _ _ _ hi,rootList_at _ _ _ _ _ hi] using
    [subst_matEq,subst_matAdd,subst_power]
  exact matEq_trans (matAdd_comm _ _ _ _) (matAdd_sub_cancel _ _ _ _)

theorem twist_power (p U m H s R E j : PTm n) :
    Γ ⊢[PRAAx] matEq (power (twist p U m H s R E) m j)
      (character m (increment m (substitution p U m H s R j) s s) E s) m m :=
  character_power E (commuting_roots _ _ _ _ _ _) (raised_roots _ _ _ _ _ _ _)

def groupValue (p U m H P s d R j : PTm n) := groupSum m P (rootList p U m H s R) s d j
ipra_subst groupValue [subst_groupSum,subst_rootList]

theorem contribution (p U m H P s R j i : PTm n) :
    Γ ⊢[PRAAx] inst2 groupTerms i (data m P (rootList p U m H s R) s j) ≐
      matMul (coefficient P i) (power (twist p U m H s R (RationalMatrixHorner.Multivariate.exponents P i)) m j) m m m :=
  groupTerms_at _ _ _ _ _ _

theorem groupValue_eq (p U m H P s d R j : PTm n) :
    Γ ⊢[PRAAx] groupValue p U m H P s d R j ≐
      value m P (increment m (substitution p U m H s R j) s s) s d :=
  groupSum_eq _ _ (commuting_roots _ _ _ _ _ _) (raised_roots _ _ _ _ _ _ _)

#print axioms raised_roots
#print axioms twist_power
#print axioms contribution
#print axioms groupValue_eq

end LeanProofs.IPRA.Analysis.Polynomials.Valuations.CyclotomicMultivariate
