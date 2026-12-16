import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeStabilizerTable

/-! # The computed table accepts changes between listed sources -/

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

theorem frameTable_changes (hm : Γ ⊢[PRAAx] le one M)
    (w : Γ ⊢[PRAAx] integralFrame G J Z q t h)
    (l : Γ ⊢[PRAAx] matchesType G J A K M q h) (r : Γ ⊢[PRAAx] matchesType G J B L M q h) :
    Γ ⊢[PRAAx] frameTable.acceptsChanges A B K L Z M q t h (frameContext G J Z M q t h) := by
  unfold acceptsChanges acceptsInverse
  ipra_enter [c] with [hm,w,l,r] using [subst_frameContext,subst_integralFrame,
    subst_matchesType,subst_inverse,subst_accepts]
  have pair := stabilizes_inverse hm w l r c
  exact .andI ((accepts_iff hm w c.andE₁.andE₁).iffMpr pair.andE₁)
    ((accepts_iff hm w c.andE₂.andE₁.andE₁).iffMpr pair.andE₂)

#print axioms frameTable_changes

end LeanProofs.IPRA.Analysis.RationalLatticeBox
