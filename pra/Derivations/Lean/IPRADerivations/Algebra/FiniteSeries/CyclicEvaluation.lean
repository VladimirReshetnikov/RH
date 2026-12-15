import IPRADerivations.Algebra.FiniteSeries.CyclicWeighted
import IPRADerivations.Algebra.FiniteSeries.FourierRows

/-! # Compute a weighted Taylor sum without choosing a Fourier root

The Taylor program can have coefficients in the full algebra.
The trace recovers the entire sum even if the coefficients do not
come from a smaller algebra. Any further observation may be applied
afterwards. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_map_identity_scale (q F N a A x : PTm n) :
    Γ ⊢[PRAAx] jetMap (var 0) N x (jetScale q F N a A) ≐ jetScale q F N a A := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_jetMap,subst_jetScale]
  exact jet_map_at (var 0) _ _ _ _ hi

theorem matrix_taylor_chain_identity (u : PTm 2) (q F R S d L P H W U y : PTm n) :
    let N := wordLength d L
    Γ ⊢[PRAAx] weightedSum (matrixTaylorBody (coeffChain u (var 0))) q F N H W
      (tripleData q F R S d L P (pairT U y)) ≐
      weightedSum (matrixTaylorBody u) q F N H W (tripleData q F R S d L P U) := by
  intro N
  refine weighted_sum_congr _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_tripleData]
  refine (matrix_taylor_body_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (matrix_taylor_body_at _ _ _ _ _ _ _ _ _ _).eqSymm
  refine taylor_at_congr _ _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [_hj]
  exact coeff_chain_at u (var 0) _ _ _

theorem cyclic_evaluation [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
    (u : PTm 2) (q F R S Z d L t m K a w l U : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m) (hL : Γ ⊢[PRAAx] le L (t*w))
    (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m) :
    let N := wordLength d L
    let P := copyMatrix q F t m w (fourierTable q F R S t m Z K a)
    let W := copyWeights m w (constantWeights m l)
    Γ ⊢[PRAAx] weightedSum (matrixTaylorBody u) q F N (w*m) W (tripleData q F R S d L P U) ≐
      tracedSum u q F R S d L t m K a w l U := by
  intro N P W
  have eq := cyclic_weighted (var 0) u q F R S F R S Z d L t m K a w l zero U
    hq hF hR hm hL hz (coeff_hom_identity _ _ _ _ _) (.allI (hom_scale_identity _ _ _ _))
  exact (matrix_taylor_chain_identity u q F R S d L P (w*m) W U zero).eqSymm.eqTrans
    (eq.eqSymm.eqTrans (jet_map_identity_scale _ _ _ _ _ _))

#print axioms jet_map_identity_scale
#print axioms matrix_taylor_chain_identity
#print axioms cyclic_evaluation

end LeanProofs.IPRA.Algebra.FiniteSeries
