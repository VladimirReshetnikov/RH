import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedDistance

/-! # Cancelling a common term in an absolute difference

Subtracting two rational values from the same scalar preserves their
absolute difference, even when the inputs use different representations. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalAbsoluteProduct

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qsub_congr)
open RationalArgmin (rationalEq rationalLE eq_le transitive)
open RationalDivision (subtract rationalEq_subtract_congr rationalEq_trans)
open RationalGaussianEmbedding (embed_eq_iff embed_subtract)

variable {n : ℕ} {Γ : List (Fm PTm n)}

set_option maxHeartbeats 900000 in
private theorem cancel (s a b : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub s a) (qsub s b) ≐ qsub b a := by ipra_gauss_eq

theorem abs_sub_cancel {s a b : PTm n} :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (subtract (subtract s a) (subtract s b)))
      (scalarAbs (subtract b a)) := by
  apply abs_congr
  apply (embed_eq_iff _ _).iffMp
  exact (embed_subtract _ _).eqTrans ((qsub_congr (embed_subtract s a) (embed_subtract s b)).eqTrans
    ((cancel _ _ _).eqTrans (embed_subtract b a).eqSymm))

theorem transfer {c d s a b e : PTm n}
    (hc : Γ ⊢[PRAAx] rationalEq c (subtract s a))
    (hd : Γ ⊢[PRAAx] rationalEq d (subtract s b))
    (h : Γ ⊢[PRAAx] rationalLE (scalarAbs (subtract b a)) e) :
    Γ ⊢[PRAAx] rationalLE (scalarAbs (subtract c d)) e :=
  transitive (eq_le (rationalEq_trans (abs_congr (rationalEq_subtract_congr hc hd))
    abs_sub_cancel)) h

#print axioms abs_sub_cancel
#print axioms transfer

end LeanProofs.IPRA.Analysis.RationalAbsoluteProduct
