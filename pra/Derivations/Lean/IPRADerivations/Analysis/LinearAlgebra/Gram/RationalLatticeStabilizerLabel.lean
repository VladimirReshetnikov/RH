import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeStabilizerTypes

/-! # Compute the label of an integral lift from the reference frame -/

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

open RationalSplitColumn.CosetTable (canonical_covers subst_position)

def frameLabel (G J Z X M q t h : PTm n) :=
  frameTable.position X M q (frameContext G J Z M q t h)

ipra_subst frameLabel [subst_position,subst_frameContext]

theorem marked_of_frameLabel {m : PTm n} (hm : Γ ⊢[PRAAx] le one M)
    (w : Γ ⊢[PRAAx] integralFrame G J Z q t h)
    (l : Γ ⊢[PRAAx] matchesType G J A K M q h)
    (e : Γ ⊢[PRAAx] frameLabel G J Z X M q t h ≐ m) :
    Γ ⊢[PRAAx] frameTable.marked typeProgram A K X Z M q t h (frameContext G J Z M q t h) m :=
  .andI (frameTable_ready hm w)
    (.andI (.andI (canonical_covers memberProgram X q _ hm) e)
      (.andI ((listed_iff _ _ _ _ _ _ _ _ _).iffMpr l) (frameTable_source hm w l)))

#print axioms marked_of_frameLabel

end LeanProofs.IPRA.Analysis.RationalLatticeBox
