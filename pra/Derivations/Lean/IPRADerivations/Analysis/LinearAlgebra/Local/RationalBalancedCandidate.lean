import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalanceBit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedSelection

/-! # Balanced candidates from a finite list of units

Keep a trial that satisfies the balance inequality. Otherwise multiply
by the identity, which preserves balance of the initial column. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixAlgebra (matEq_symm)
open RationalStarAlgebraTraceForm (algMul subst_algMul isRatAlg algCoords_regRep)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D C X k : PTm n}

def choiceUnit (E e d D C X k : PTm n) :=
  sel (balancedBit E d C (trial E e d D C X k)) (trialUnit E e d D C k) e

def candidate (E e d D C X k : PTm n) := algMul E d X (choiceUnit E e d D C X k)

ipra_subst choiceUnit [sel,subst_balancedBit,subst_trial,subst_trialUnit]
ipra_subst candidate [subst_algMul,subst_choiceUnit]

theorem choice_unit (D C X k : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one) :
    let U := choiceUnit E e d D C X k
    Γ ⊢[PRAAx] inversePair E e d U (unitInverse E e d U) := by
  dsimp only
  ipra_rcases balancedBit_cases E d C (trial E e d D C X k) as off | on with [alg,base,ie]
  · have h : _ ⊢[PRAAx] choiceUnit E e d D C X k ≐ e := sel_zero off
    ipra_rw [h] using [subst_inversePair,subst_unitInverse]
    exact inverse_of_norm base ie ie (norm_unit alg base ie)
  · have h : _ ⊢[PRAAx] choiceUnit E e d D C X k ≐ trialUnit E e d D C k := sel_one on
    ipra_rw [h] using [subst_inversePair,subst_unitInverse]
    exact trial_unit D C k alg base ie

theorem candidate_eq_trial (h : Γ ⊢[PRAAx] balanced E d C (trial E e d D C X k)) :
    Γ ⊢[PRAAx] candidate E e d D C X k ≐ trial E e d D C X k := by
  have u : Γ ⊢[PRAAx] choiceUnit E e d D C X k ≐ trialUnit E e d D C k :=
    sel_one ((balancedBit_iff E d C _).iffMpr h)
  unfold candidate trial
  ipra_congr_app algMul [.eqRefl E,.eqRefl d,.eqRefl X,u] using [subst_algMul]

theorem candidate_balanced (D k : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (bx : Γ ⊢[PRAAx] balanced E d C X) :
    Γ ⊢[PRAAx] balanced E d C (candidate E e d D C X k) := by
  ipra_rcases balancedBit_cases E d C (trial E e d D C X k) as off | on with [alg,base,ie,ix,bx]
  · have h : _ ⊢[PRAAx] choiceUnit E e d D C X k ≐ e := sel_zero off
    unfold candidate
    ipra_rw [h] using [subst_balanced,subst_algMul]
    exact balanced_congr ix (integer_product base ix ie) (matEq_symm (algCoords_regRep E e d X alg)) bx
  · have h := (balancedBit_iff E d C _).iffMp on
    ipra_rw [candidate_eq_trial h] using [subst_balanced]
    exact h

#print axioms subst_choiceUnit
#print axioms subst_candidate
#print axioms choice_unit
#print axioms candidate_eq_trial
#print axioms candidate_balanced

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
