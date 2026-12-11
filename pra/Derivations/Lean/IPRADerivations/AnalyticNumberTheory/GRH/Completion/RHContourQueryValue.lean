import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinDomination

/-! The vertex comparison uses the fixed polynomial at the base input.
Only the sampled sums use the input extended by the two vertex indices. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryValue

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRadiusFiniteSum (boundBy)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded)
open GaussianRationalFiniteSum (sum_index_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen)
open RHContourMellinWindow (polynomial value weight evaluation row_at)
open RHContourMellinDomination (weights)
open RHContourQuery (same fixed base atPoint)
open RHContourQueryRows (weight_eq log denominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem evaluate_at (g : Grid) (x y N d p C E K κ f r0 z : PTm n)
    (h : Γ ⊢[PRAAx] same g x y) :
    Γ ⊢[PRAAx] evaluate (polynomial g d N x p C E K κ f r0) z ≐ value g N d y p C E K κ f r0 z := by
  refine (evaluation _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  unfold value
  ipra_qsum_congr [_hi] with [h]
  ipra_scope i sh Δ shifting [x,y,d,p,C,E,K,κ,f,r0,z]
  exact (row_at g i d' x' p' C' E' K' κ' f' r0' z').eqTrans
    ((qmul_congr (weight_eq g x' y' i p' C' E' K' κ' f' h)
      (sum_index_congr _ (.eqRefl _) (qmul_congr (.eqRefl _) (log g x' y' i h)))).eqTrans
        (row_at g i d' y' p' C' E' K' κ' f' r0' z').eqSymm)

private theorem transfer {w w' b b' c W : PTm n} (hw : Γ ⊢[PRAAx] w ≐ w') (hb : Γ ⊢[PRAAx] b ≐ b')
    (h : Γ ⊢[PRAAx] boundBy w c ⋏ bounded w W b) :
    Γ ⊢[PRAAx] boundBy w' c ⋏ bounded w' W b' := by
  ipra_transport h with [hw,hb]

theorem weights_at (g : Grid) (μ : PTm 2) (x x' N p C E K κ f W y : PTm n)
    (h : Γ ⊢[PRAAx] same g x x') (hw : Γ ⊢[PRAAx] weights g μ N x p C E K κ f W y) :
    Γ ⊢[PRAAx] weights g μ N x' p C E K κ f W y := by
  unfold weights
  ipra_enter [hi] with [h,hw]
  ipra_scope i sh Δ
  ipra_specialize hw at i as w with [hi] using [weights]
  exact transfer (weight_eq g (sh x) (sh x') i _ _ _ _ _ _ h) (denominator g _ _ h) w

#print axioms evaluate_at
#print axioms weights_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryValue
