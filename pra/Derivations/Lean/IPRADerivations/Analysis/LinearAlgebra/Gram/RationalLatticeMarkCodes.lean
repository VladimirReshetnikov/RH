import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeStabilizerLabel

/-! # Decode the common frame parameters from two residue keys -/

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

variable {g j m : PTm n}

def markContext (g j Z M q t h : PTm n) :=
  frameContext (readRect M q q g) (readRect M q (q*h) j) Z M q t h

def labelAt (g j Z X M q t h : PTm n) :=
  frameLabel (readRect M q q g) (readRect M q (q*h) j) Z X M q t h

def hasMark (g j G J X Z M q t h m : PTm n) :=
  integerMatrix G q ⋏ integerRect J q (q*h) ⋏ rectKey G q q M ≐ g ⋏
    rectKey J q (q*h) M ≐ j ⋏ labelAt g j Z X M q t h ≐ m

ipra_subst markContext [subst_frameContext,subst_readRect]
ipra_subst labelAt [subst_frameLabel,subst_readRect]
ipra_subst hasMark [subst_integerMatrix,subst_integerRect,subst_rectKey,subst_labelAt]

theorem key_of_read (hm : Γ ⊢[PRAAx] le one M)
    (e : Γ ⊢[PRAAx] rectKey X q t M ≐ k) :
    Γ ⊢[PRAAx] rectKey X q t M ≐ rectKey (readRect M q t k) q t M := by
  ipra_rw [← e] using [subst_readRect,subst_rectKey]
  exact (rectKey_readRect X q t hm).eqSymm

theorem marked_of_codes (hm : Γ ⊢[PRAAx] le one M) (z : Γ ⊢[PRAAx] integerRect Z q t)
    (ok : Γ ⊢[PRAAx] hasMark g j G J X Z M q t h m) :
    Γ ⊢[PRAAx] frameTable.marked typeProgram G J X Z M q t h (markContext g j Z M q t h) m := by
  unfold hasMark at ok
  ipra_rcases ok as ⟨ig,ij,kg,kj,e⟩
  exact marked_of_frameLabel hm (.andI (readRect_integer _ _ _ _)
    (.andI (readRect_integer _ _ _ _) z))
    (.andI ig (.andI ij (.andI (key_of_read hm kg) (key_of_read hm kj)))) e

#print axioms marked_of_codes

end LeanProofs.IPRA.Analysis.RationalLatticeBox
