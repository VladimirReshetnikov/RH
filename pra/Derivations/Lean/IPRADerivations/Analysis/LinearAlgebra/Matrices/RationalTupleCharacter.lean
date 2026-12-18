import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalModelRestriction
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleCorrelations

/-! # Character test from one factor of a simultaneous enumeration

Only model traces on the identity slice of the other factor matter.
The multiplicity in the correlation sum cancels against the total
order in the bound. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (args total factor factorRank factorSize factor_at total_product coordinate conjugates
    slice sliceAt subst_sliceAt subst_args subst_factorRank subst_coordinate correlations_slice)
open RationalArgmin (rationalEq rationalLE subst_rationalEq rationalLE_congr)
open RationalArithmetic (multiply_monotone)
open RationalMatrixFamilies (kept arguments subst_arguments kept_hit kept_miss)
open RationalMatrixTraceAndProjectors (matTrace matTrace_zero matTrace_congr subst_matTrace)
open RationalPermutationSum (permutes)
open RationalSignedPairing (correlations)
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative natCode_multiply natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {side : Bool}
    {q p d f x y w v s : PTm n} {B H R S V : PTm 2}

def traceRestriction (side : Bool) (B H R : PTm 2) (q p d f s x y w : PTm n) :=
  Fm.all (lt (var 0) (total (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)) ⟶
    (factorRank (!side) (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f) (var 0) ≐ zero) ⟶
    rationalEq (inst2 H (coordinate side R (Syn.shift q) (Syn.shift p) (Syn.shift d) (Syn.shift f)
      (Syn.shift w) (var 0)) (Syn.shift y)) (matTrace (inst2 B (var 0) (Syn.shift x)) (Syn.shift s)))

ipra_subst traceRestriction [subst_factorRank,subst_coordinate,subst_inst2,subst_matTrace,subst_rationalEq,
  Syn.shift_subst,Syn.subst_shift]

theorem character_slice (h : Γ ⊢[PRAAx] traceRestriction side B H R q p d f s x y w) :
    let tag := factor (!side)
    let a := arguments zero s (args q p d f) x
    Γ ⊢[PRAAx] slice side (character (kept tag B)) H R q p d f (pairT a s) y w := by
  dsimp only
  unfold slice
  ipra_enter [hi] using [subst_sliceAt,subst_arguments,subst_args]
  ipra_scope i sh Δ shifting [q,p,d,f,s,x]
  have e := factor_at (Γ := Δ) (!side) q' p' d' f' i
  have read := h.allOpen.wk.impE hi
  refine .andI (.impI ?_) (.impI ?_)
  · have hit := kept_hit (j := zero) B s' x' (e.wk.eqTrans Prf.hyp0)
    ipra_rw [character_at,hit] using [subst_rationalEq,subst_matTrace]
    exact read.wk.impE .hyp0
  · have miss := kept_miss B s' x' (Order.ne_zero_congr e.eqSymm.wk Prf.hyp0)
    exact (character_at _ _ _ _).eqTrans
      ((matTrace_congr miss (.eqRefl _)).eqTrans (matTrace_zero _))

theorem characterTest_factor (D : ProjectionData n) (hq : Γ ⊢[PRAAx] le two q)
    (hp : Γ ⊢[PRAAx] le two p) (perm : Γ ⊢[PRAAx] permutes R S (factorSize side q p d f) w)
    (act : Γ ⊢[PRAAx] conjugates side R V q p d f w v)
    (read : Γ ⊢[PRAAx] traceRestriction side D.model H R q p d f s D.modelArg y w)
    (bound : let A := factorSize side q p d f
      Γ ⊢[PRAAx] rationalLE (correlations V H A A v y) (natCode (A*(two*(s*s))))) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] (D.onFiber (factor (!side)) u zero s).characterTest s N u := by
  let A := factorSize side q p d f
  let C := factorSize (!side) q p d f
  have size : Γ ⊢[PRAAx] C*A ≐ total q p d f := by
    cases side
    · exact (mul_comm _ _).eqTrans (total_product d f hq hp).eqSymm
    · exact (total_product d f hq hp).eqSymm
  have e := correlations_slice hq hp perm (character_slice read) act
  refine rationalLE_congr e.eqSymm ?_ (multiply_monotone _ _ _ (natCode_nonnegative C) bound)
  exact (natCode_multiply _ _).eqTrans (natCode_congr
    ((mul_assoc _ _ _).eqSymm.eqTrans (congrMul size (.eqRefl _))))

#print axioms character_slice
#print axioms characterTest_factor

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData
