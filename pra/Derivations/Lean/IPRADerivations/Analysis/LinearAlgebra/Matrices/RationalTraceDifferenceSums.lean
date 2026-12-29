import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntertwinedTraceSums
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumAdditivity
import IPRADerivations.Analysis.RationalArithmetic.RationalAddCancellation

/-! # Sums of signed trace weights

The two traces may act on different spaces and use different normalizations.
Each row of the signed table need only agree in rational value with their
difference. Canonical summation gives equality of output codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAverages

open_ipra
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (add)
open RationalDivision (subtract subst_subtract subtract_rationalEq_congr subtract_congr
  rationalEq_of_eq rationalEq_refl rationalEq_trans rationalEq_recode add_rationalEq_congr
  add_subtract_cancel subtract_after_add)
open RationalFiniteSum (sum sum_ext sum_well_formed termwiseEq term)
open RationalGreedySubspaceSelection (matSum)
open RationalMatrixAlgebra (matMul matEq)
open RationalNormalForm (normalize_fixed_point)
open RationalSumAdditivity (addedBody added_term sum_additive)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W P Q Z R S : PTm 2} {N M w x y z u v i : PTm n}

def traceDifferenceWeights (W P Q : PTm 2) (N w x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalEq (inst2 W (var 0) (Syn.shift w))
      (subtract (inst2 P (var 0) (Syn.shift x)) (inst2 Q (var 0) (Syn.shift y))))

ipra_subst traceDifferenceWeights [Syn.shift_subst,Syn.subst_shift,subst_rationalEq,
  subst_inst2,subst_subtract]

theorem traceDifferenceWeights.atIndex (h : Γ ⊢[PRAAx] traceDifferenceWeights W P Q N w x y)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalEq (inst2 W i w) (subtract (inst2 P i x) (inst2 Q i y)) := by
  ipra_elim h at i with [hi] using [traceDifferenceWeights,subst_rationalEq,subst_inst2,subst_subtract]

theorem traceDifferenceWeights.sum_eq (h : Γ ⊢[PRAAx] traceDifferenceWeights W P Q N w x y) :
    Γ ⊢[PRAAx] sum W N w ≐ subtract (sum P N x) (sum Q N y) := by
  have e : Γ ⊢[PRAAx] add (sum W N w) (sum Q N y) ≐ sum P N x := by
    refine (sum_additive W Q N w y).eqSymm.eqTrans (sum_ext (addedBody W Q) P N (pairT w y) x ?_)
    unfold termwiseEq term
    ipra_enter [hi] with [h] using [subst_traceDifferenceWeights,subst_rationalEq,subst_inst2,subst_pairT]
    ipra_scope j _ _ shifting [w,y]
    have row := traceDifferenceWeights.atIndex h hi
    have total := (added_term W Q j w' y').eqTrans
      ((add_rationalEq_congr row (rationalEq_refl _)).eqTrans (add_subtract_cancel _ _))
    exact rationalEq_trans (rationalEq_of_eq total) (rationalEq_recode _)
  exact ipra_chain [← normalize_fixed_point _ (sum_well_formed W N w),
    ← subtract_after_add (sum W N w) (sum Q N y),subtract_congr e (.eqRefl _)]

theorem traceDifferenceWeights.congrValues
    (left : Γ ⊢[PRAAx] traceDifferenceWeights W P Q N w x y)
    (right : Γ ⊢[PRAAx] traceDifferenceWeights Z R S M z u v)
    (pos : Γ ⊢[PRAAx] rationalEq (sum P N x) (sum R M u))
    (neg : Γ ⊢[PRAAx] rationalEq (sum Q N y) (sum S M v)) :
    Γ ⊢[PRAAx] sum W N w ≐ sum Z M z :=
  ipra_chain [traceDifferenceWeights.sum_eq left,subtract_rationalEq_congr pos neg,
    ← traceDifferenceWeights.sum_eq right]

theorem traceDifferenceWeights.congr
    (left : Γ ⊢[PRAAx] traceDifferenceWeights W P Q N w x y)
    (right : Γ ⊢[PRAAx] traceDifferenceWeights Z R S M z u v)
    (pos : Γ ⊢[PRAAx] sum P N x ≐ sum R M u) (neg : Γ ⊢[PRAAx] sum Q N y ≐ sum S M v) :
    Γ ⊢[PRAAx] sum W N w ≐ sum Z M z :=
  traceDifferenceWeights.congrValues left right (rationalEq_of_eq pos) (rationalEq_of_eq neg)

theorem traceDifferenceWeights.sum_intertwine {U V U' V' : PTm 2}
    {c F X m t G Y r l A B c' F' X' m' t' G' Y' r' l' A' B' : PTm n}
    (left : Γ ⊢[PRAAx] traceDifferenceWeights W P Q N w x y)
    (right : Γ ⊢[PRAAx] traceDifferenceWeights Z R S M z u v)
    (lp : Γ ⊢[PRAAx] actionTraceWeights U P c F X m N t x)
    (rp : Γ ⊢[PRAAx] actionTraceWeights V R c G Y r M l u)
    (ambient : Γ ⊢[PRAAx] matEq (matMul F A m m r) (matMul A G m r r) m r)
    (act : Γ ⊢[PRAAx] matEq (matMul X A m m r) (matMul A Y m r r) m r)
    (ab : Γ ⊢[PRAAx] matEq (matMul A B m r m) (matSum U N t m) m m)
    (ba : Γ ⊢[PRAAx] matEq (matMul B A r m r) (matSum V M l r) r r)
    (ln : Γ ⊢[PRAAx] actionTraceWeights U' Q c' F' X' m' N t' y)
    (rn : Γ ⊢[PRAAx] actionTraceWeights V' S c' G' Y' r' M l' v)
    (ambient' : Γ ⊢[PRAAx] matEq (matMul F' A' m' m' r') (matMul A' G' m' r' r') m' r')
    (act' : Γ ⊢[PRAAx] matEq (matMul X' A' m' m' r') (matMul A' Y' m' r' r') m' r')
    (ab' : Γ ⊢[PRAAx] matEq (matMul A' B' m' r' m') (matSum U' N t' m') m' m')
    (ba' : Γ ⊢[PRAAx] matEq (matMul B' A' r' m' r') (matSum V' M l' r') r' r') :
    Γ ⊢[PRAAx] sum W N w ≐ sum Z M z :=
  traceDifferenceWeights.congr left right
    (actionTraceWeights.sum_intertwine lp rp ambient act ab ba)
    (actionTraceWeights.sum_intertwine ln rn ambient' act' ab' ba')

#print axioms traceDifferenceWeights.atIndex
#print axioms traceDifferenceWeights.sum_eq
#print axioms traceDifferenceWeights.congrValues
#print axioms traceDifferenceWeights.congr
#print axioms traceDifferenceWeights.sum_intertwine

end LeanProofs.IPRA.Analysis.RationalMatrixAverages
