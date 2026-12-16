import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeFormAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeScalarAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeColumnAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeInverseDecision

/-! # The stabilizer of a frame with a form and a scalar action modulo a level -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open RationalMatrixAlgebra
open RationalIntegralBlocks (integerRect integer_mul integer_identity)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalMatrixTraceAndProjectors (metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M q t k i j X : PTm n}

variable {Y Z a b c d G H U V J T h : PTm n}

open RationalMatrixTraceAndProjectors (subst_metricGram)
open RationalIntegralBlocks (subst_integerRect)
open RationalDeterminantPrimeIntegral (subst_integerMatrix)
variable {A B : PTm n}

open RationalSplitColumn (extend extend_integer extend_compose extend_product subst_extend
  respects respects_identity)

def integralFrame (G J Z q t h : PTm n) :=
  integerMatrix G q ⋏ integerRect J q (q*h) ⋏ integerRect Z q t

def stabilizes (G J Z X M q t h : PTm n) :=
  unitAt X M q ⋏ fixesColumns Z X M q t ⋏ preservesForm G X M q ⋏ preservesAction J X M q h

ipra_subst integralFrame [subst_integerMatrix,subst_integerRect]
ipra_subst stabilizes [subst_unitAt,subst_fixesColumns,subst_preservesForm,subst_preservesAction]

theorem stabilizes_id (hm : Γ ⊢[PRAAx] le one M) (w : Γ ⊢[PRAAx] integralFrame G J Z q t h) :
    Γ ⊢[PRAAx] stabilizes G J Z (identityMat q) M q t h :=
  .andI (unitAt_id q hm) (.andI (fixesColumns_id hm w.andE₂.andE₂)
    (.andI (preservesForm_id hm w.andE₁) (preservesAction_id hm w.andE₂.andE₁)))

theorem stabilizes_mul (hm : Γ ⊢[PRAAx] le one M) (w : Γ ⊢[PRAAx] integralFrame G J Z q t h)
    (x : Γ ⊢[PRAAx] integerMatrix X q) (y : Γ ⊢[PRAAx] integerMatrix Y q)
    (u : Γ ⊢[PRAAx] stabilizes G J Z X M q t h) (v : Γ ⊢[PRAAx] stabilizes G J Z Y M q t h) :
    Γ ⊢[PRAAx] stabilizes G J Z (matMul X Y q q q) M q t h := by
  unfold stabilizes at u v
  ipra_rcases u as ⟨ux,zx,gx,jx⟩
  ipra_rcases v as ⟨uy,zy,gy,jy⟩
  exact .andI (unitAt_mul hm x y ux uy) (.andI (fixesColumns_mul hm w.andE₂.andE₂ x y zx zy)
    (.andI (preservesForm_mul hm w.andE₁ x y gx gy) (preservesAction_mul hm w.andE₂.andE₁ x y jx jy)))

#print axioms stabilizes_id
#print axioms stabilizes_mul

end LeanProofs.IPRA.Analysis.RationalLatticeBox
