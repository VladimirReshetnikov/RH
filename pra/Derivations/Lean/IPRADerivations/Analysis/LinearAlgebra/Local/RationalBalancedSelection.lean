import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBalancedCoverage
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnLex

/-! # A list of trials for choosing a balanced generator

Each trial multiplies by a unit from the same finite list, independent
of the input column. A change of matrix representative preserves balance. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalColumnHeight (height_congr)
open RationalColumnSearch (count subst_count)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalMatrixAlgebra (matEq)
open RationalStarAlgebraTraceForm (algMul subst_algMul isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D C X Y V W k : PTm n}

def trials (d D C : PTm n) := count d (transitionBound d D C)

def trialUnit (E e d D C k : PTm n) := unitWord E e d (transitionBound d D C) k

def trial (E e d D C X k : PTm n) := algMul E d X (trialUnit E e d D C k)

ipra_subst trials [subst_count,subst_transitionBound]
ipra_subst trialUnit [subst_unitWord,subst_transitionBound]
ipra_subst trial [subst_algMul,subst_trialUnit]

theorem trial_unit (D C k : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one) :
    let U := trialUnit E e d D C k
    Γ ⊢[PRAAx] inversePair E e d U (unitInverse E e d U) :=
  unit_word (transitionBound d D C) k alg base ie

theorem trial_integral (D C k : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (ix : Γ ⊢[PRAAx] integerRect X d one) :
    Γ ⊢[PRAAx] integerRect (trial E e d D C X k) d one :=
  integer_product base ix (trial_unit D C k alg base ie).andE₁

theorem balanced_congr (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (eq : Γ ⊢[PRAAx] matEq X Y d one)
    (h : Γ ⊢[PRAAx] balanced E d C X) :
    Γ ⊢[PRAAx] balanced E d C Y :=
  le_congr (congrAp2 powF (.eqRefl d) (height_congr ix iy eq))
    (congrMul (.eqRefl _) (norm_congr E eq)) h

#print axioms trial_unit
#print axioms trial_integral
#print axioms balanced_congr

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
