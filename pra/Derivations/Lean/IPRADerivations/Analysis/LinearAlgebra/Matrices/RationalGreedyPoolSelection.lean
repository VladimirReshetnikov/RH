import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyPoolStep

/-! # Greedy selection using a spanning pool

Iterate the gain bound on the testable columns themselves. The
moment hypotheses concern the comparison map throughout. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6900

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricGram_symmetric metricProjector
  matTrace matTrace_mul_cyclic matTrace_congr_matEq matTrace_id)
open RationalMetricTraceInequalities (rectMetricAdjoint isMetricIsometry)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalOrthogonalBasis (absorbBasis absorbRank absorbGain absorbCols_kernel_complement subMat_full)
open RationalGreedySubspaceSelection (greedyBasis greedyRank greedyPick greedy199Param
  translateBlockBody inst2_translateBlockBody greedyPick_maximal_gain greedyPick_in_range
  greedyRank_succ greedyBlocks_invariant greedyBlocks_rankSequence greedyRankBody greedyParam
  inst2_greedyRankBody)
open RationalMetricTraceInequalities (orthProjector)
open RationalDivision (rationalEq_of_eq)
open private inPamb_translateBlock from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
open RationalProjectedEnergy (retainedEnergy secondBound nearIdentity gramOp first_bound
  projected_budget projected_inside projected_moment preserves)
open RationalGreedySubspaceSelection (greedy_199_200_step_gain_of_budget)
open RationalArgmin (rationalEq transitive)
open RationalArithmetic (multiply_monotone)
open GaussianRationalSyntheticBounds (natCode_nonnegative)
open RationalGreedySubspaceSelection (subst_greedyParam subst_greedy199Param)
open GeometricSequenceDecay (spreadGain)
open RootFreeGreedyRank (greedyStepCount199 logEnough199 greedy_rank_fraction_199)
open RationalProjectedEnergy (subst_nearIdentity subst_gramOp subst_preserves subst_moment)
open RationalArgmin (subst_rationalEq subst_rationalLE)
open RationalArithmetic (subst_multiply)
open RationalDivision (subst_subtract)
open RationalMatrixTraceAndProjectors (subst_matTrace)
open RationalSymmetricFactorization (subst_symmetric subst_positivePivots)
open RationalMetricTraceInequalities (subst_orthProjector subst_hsNormSq)
open GaussianRationalSyntheticBounds (subst_natCode)

ipra_subst retainedEnergy [subst_rationalLE,subst_subtract,subst_multiply,subst_natCode,subst_hsNormSq,subst_ap2]
ipra_subst secondBound [subst_rationalLE,subst_multiply,subst_natCode,subst_moment,subst_ap2]

theorem pool_selection (U : PTm 2) (G H P Q A Y C N m s k v a b K y l d : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (pr : Γ ⊢[PRAAx] orthProjector G P m) (hq : Γ ⊢[PRAAx] orthProjector H Q s)
    (tr : Γ ⊢[PRAAx] rationalEq (matTrace P m) (natCode v))
    (hN : Γ ⊢[PRAAx] le one N) (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (comm : Γ ⊢[PRAAx] preserves U P N m y)
    (hb : Γ ⊢[PRAAx] le (num 1000) b) (hv : Γ ⊢[PRAAx] le one v)
    (ha : Γ ⊢[PRAAx] le one a) (size : Γ ⊢[PRAAx] le a s)
    (loss : Γ ⊢[PRAAx] le (monus (pw b (num 8)) one * s) (pw b (num 8) * a))
    (kpos : Γ ⊢[PRAAx] le one K) (kbound : Γ ⊢[PRAAx] le K (pw b two))
    (near : Γ ⊢[PRAAx] nearIdentity (gramOp G H A m s) s b)
    (first : Γ ⊢[PRAAx] retainedEnergy G H (matMul P (matMul A Q m s s) m m s) m s a b)
    (second : Γ ⊢[PRAAx] secondBound U G H A N m s v b y)
    (sub : Γ ⊢[PRAAx] inside U P Y N m k y)
    (factor : Γ ⊢[PRAAx] matEq (matMul Y C m k s) (matMul P (matMul A Q m s s) m m s) m s)
    (hd : Γ ⊢[PRAAx] le one d) (rate : Γ ⊢[PRAAx] le (num 199 * a) (num 200 * v))
    (log : Γ ⊢[PRAAx] logEnough199 K l d) :
    let z := greedy199Param G zero Y m k y
    let j := greedyStepCount199 v a l d
    let r := greedyRank (translateBlockBody U) G N m k z j
    Γ ⊢[PRAAx] le (monus K one * v) (K * r) ⋏
      le (num 199 * j * a * d) (num 240 * v * l) := by
  intro z j r
  let W := translateBlockBody U
  let x := greedyParam G N m k z
  have fix := inPamb_translateBlock U G zero P Y N m k y sub
  have seq := greedyBlocks_rankSequence W G P N m k z v j gs gp pr tr hN fix
  have spread : Γ ⊢[PRAAx] spreadGain (greedyRankBody W) (num 200*v) (num 199*a)
      (monus K one) K v j x := by
    unfold spreadGain x z
    ipra_enter [hi,gap] with [gs,gp,hs,hp,pr,hq,tr,hN,iso,comm,hb,hv,ha,size,loss,kpos,kbound,
      near,first,second,sub,factor] using
      [subst_symmetric,subst_positivePivots,subst_orthProjector,subst_rationalEq,subst_matTrace,
        subst_natCode,subst_isometries,subst_preserves,subst_ap2,subst_nearIdentity,subst_gramOp,
        subst_retainedEnergy,subst_secondBound,subst_inside,subst_matEq,subst_matMul,
        subst_inst2,subst_greedyParam,subst_greedy199Param]
    ipra_scope i sh Δ shifting [G,N,m,k,Y,y]
    let p := greedy199Param G' zero Y' m' k' y'
    have e := inst2_greedyRankBody (Γ := Δ) W G' N' m' k' p i
    have f := inst2_greedyRankBody (Γ := Δ) W G' N' m' k' p (succ i)
    have step := pool_step U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i gs gp hs hp pr hq tr hN iso comm
      hb hv ha size loss kpos kbound near first second sub factor
      (lt_congr (congrMul (.eqRefl _) e) (.eqRefl _) gap)
    exact le_congr (congrAdd (congrMul (.eqRefl _) e.eqSymm) (.eqRefl _))
      (congrAdd (congrMul (.eqRefl _) f.eqSymm) (congrMul (.eqRefl _) e.eqSymm)) step
  have frac := greedy_rank_fraction_199 _ K v a l d x kpos hv ha hd rate seq spread log
  exact .andI (le_congr (.eqRefl _) (congrMul (.eqRefl K) (inst2_greedyRankBody W G N m k z j))
    frac.andE₁) frac.andE₂

#print axioms pool_selection

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
