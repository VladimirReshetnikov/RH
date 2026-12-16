import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeSourceCode

/-! # The computed coset test is closed under integral products -/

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

open RationalSplitColumn (CosetTable)
variable {K L : PTm n}

open RationalSplitColumn.CosetTable (canonical parameters subst_parameters accepts subst_accepts
  listed subst_listed)

open RationalSplitColumn.CosetTable (stable closed ready canonical_ready
  acceptsChanges acceptsInverse fromSource atForm inverse subst_inverse marked)

theorem frameTable_closed (hm : Γ ⊢[PRAAx] le one M)
    (w : Γ ⊢[PRAAx] integralFrame G J Z q t h) :
    Γ ⊢[PRAAx] frameTable.closed M q (frameContext G J Z M q t h) := by
  unfold closed stable
  ipra_enter [x,u,y,v] with [hm,w] using [subst_frameContext,subst_integerMatrix,
    subst_integralFrame,subst_accepts,subst_matMul]
  have l := (accepts_iff hm w x).iffMp u
  have r := (accepts_iff hm w y).iffMp v
  exact (accepts_iff hm w (integer_mul x y)).iffMpr (stabilizes_mul hm w x y l r)

theorem frameTable_ready (hm : Γ ⊢[PRAAx] le one M)
    (w : Γ ⊢[PRAAx] integralFrame G J Z q t h) :
    Γ ⊢[PRAAx] frameTable.ready M q (frameContext G J Z M q t h) :=
  canonical_ready ((accepts_iff hm w (integer_identity q)).iffMpr (stabilizes_id hm w))
    (frameTable_closed hm w)

#print axioms frameTable_ready

end LeanProofs.IPRA.Analysis.RationalLatticeBox
