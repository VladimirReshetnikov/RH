import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCosetCount
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeMarkCodes

/-! # Bound each frame label by the computed modular stabilizer count -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank)
open RationalIntegralBlocks (integerRect)
open RationalSplitColumn (basisLift)
open RationalSplitColumn.CosetTable (position_lt_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X W A G J Z M q t h g j m : PTm n}

def stabilizerCount (G J Z M q t h : PTm n) :=
  rank memberProgram (pw (pw M q) q) (frameContext G J Z M q t h)

def markCount (g j Z M q t h : PTm n) :=
  stabilizerCount (readRect M q q g) (readRect M q (q*h) j) Z M q t h

ipra_subst stabilizerCount [rank,subst_frameContext]
ipra_subst markCount [subst_stabilizerCount,subst_readRect]

theorem frameLabel_lt (hm : Γ ⊢[PRAAx] le one M) (w : Γ ⊢[PRAAx] integralFrame G J Z q t h)
    (x : Γ ⊢[PRAAx] basisLift W A X q) :
    Γ ⊢[PRAAx] lt (frameLabel G J Z X M q t h) (stabilizerCount G J Z M q t h) :=
  position_lt_count (S := memberProgram) (ctx := pairT (pairT G J) (pairT Z (pairT t h)))
    hm x (frameTable_ready hm w).andE₂.andE₁

theorem labelAt_lt (g j h : PTm n) (hm : Γ ⊢[PRAAx] le one M)
    (z : Γ ⊢[PRAAx] integerRect Z q t) (x : Γ ⊢[PRAAx] basisLift W A X q) :
    Γ ⊢[PRAAx] lt (labelAt g j Z X M q t h) (markCount g j Z M q t h) :=
  frameLabel_lt hm (.andI (readRect_integer _ _ _ _)
    (.andI (readRect_integer _ _ _ _) z)) x

theorem hasMark_lt (hm : Γ ⊢[PRAAx] le one M)
    (z : Γ ⊢[PRAAx] integerRect Z q t) (x : Γ ⊢[PRAAx] basisLift W A X q)
    (ok : Γ ⊢[PRAAx] hasMark g j G J X Z M q t h m) :
    Γ ⊢[PRAAx] lt m (markCount g j Z M q t h) :=
  lt_congr ok.andE₂.andE₂.andE₂.andE₂ (.eqRefl _) (labelAt_lt g j h hm z x)

#print axioms frameLabel_lt
#print axioms hasMark_lt

end LeanProofs.IPRA.Analysis.RationalLatticeBox
