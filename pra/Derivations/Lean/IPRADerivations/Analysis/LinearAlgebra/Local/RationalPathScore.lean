import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGaugeMaximum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGaugePullback

/-! # The score along a path of minimizers

The first term bounds the search in the original coordinates.
The second increases the weight of the image under G. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGaugeMinimum

open_ipra
open LeanProofs.IPRA.Foundations.RangeMaximum (maxT subst_maxT le_maxT_l)
open RationalColumnHeight (height subst_height height_gauge Gauge)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matMul subst_matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G d M t X Y : PTm n}

def score (G d M t X : PTm n) :=
  maxT (M * height X d) (t * height (matMul G X d d one) d)

ipra_subst score [subst_maxT,subst_height,subst_matMul]

theorem score_gauge (M t : PTm n) (ig : Γ ⊢[PRAAx] integerRect G d d) :
    Gauge Γ d (score G d M t) :=
  let h := height_gauge Γ d
  (h.times M).maximum ((h.pullback ig).times t)

theorem height_le_score (G d t X : PTm n) (hm : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] le (height X d) (score G d M t X) :=
  le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hm)) (le_maxT_l _ _)

#print axioms subst_score
#print axioms score_gauge
#print axioms height_le_score

end LeanProofs.IPRA.Analysis.RationalGaugeMinimum
