import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeStabilizerKey
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameCosetMap

/-! # Test an integral source presentation against fixed form and action residues -/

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

def matchesType (G J H T M q h : PTm n) :=
  integerMatrix H q ⋏ integerRect T q (q*h) ⋏
    rectKey H q q M ≐ rectKey G q q M ⋏ rectKey T q (q*h) M ≐ rectKey J q (q*h) M

ipra_subst matchesType [subst_integerMatrix,subst_integerRect,subst_rectKey]

theorem stabilizes_change (hm : Γ ⊢[PRAAx] le one M)
    (w : Γ ⊢[PRAAx] integralFrame G J Z q t h)
    (l : Γ ⊢[PRAAx] matchesType G J A K M q h) (r : Γ ⊢[PRAAx] matchesType G J B L M q h)
    (u : Γ ⊢[PRAAx] unitAt X M q)
    (c : Γ ⊢[PRAAx] CosetTable.change A B K L X Z q t h) :
    Γ ⊢[PRAAx] stabilizes G J Z X M q t h := by
  unfold matchesType at l r
  unfold integralFrame at w
  unfold CosetTable.change at c
  ipra_rcases w as ⟨g,j,z⟩
  ipra_rcases l as ⟨a,k,ag,kj⟩
  ipra_rcases r as ⟨b,v,bg,vj⟩
  ipra_rcases c as ⟨x,iso,fix,lin⟩
  exact .andI u (.andI (rectKey_congr hm (integer_mul x z) z fix)
    (.andI (preservesForm_of_transport hm g a b x ag bg iso)
      (preservesAction_of_transport hm j k v x kj vj lin)))

#print axioms stabilizes_change

end LeanProofs.IPRA.Analysis.RationalLatticeBox
