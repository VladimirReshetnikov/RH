import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRightKernel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianSubrangeMoment
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCoordinateProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalWeightedDiagonalTrace

/-! # Compression after a coordinate cut

The same diagonal trace factor occurs at the identity and at every
translation. The normalized trace is therefore unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total_pos args permutation factorRank subst_factorRank)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianRationalSyntheticBounds (natCode)
open RationalAlgebra (multiply_associative)
open RationalArgmin (rationalEq rationalEq_congr)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm rationalEq_refl
  multiply_rationalEq_congr)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matTrace_congr_matEq)
open RationalProjectedEnergy.Regular (pointAction pointAction_at pointAction_origin rightKernel
  subst_rightKernel rightKernel_commutes rightKernel_diagonal conjugateAt subst_conjugateAt)

open RationalCoordinateProjection (cut subst_cut mask indicator cut_nested cut_orthogonal)
open RationalFiberProjector (fibers)
open RationalGramDiagonal (weightList)
open RationalMatrixTraceAndProjectors (matTrace trace_weighted_product)
open RationalMetricTraceInequalities (orthProjector)

variable {n : ℕ} {Γ : List (Fm PTm n)} {w c : PTm 2} {q p d f W s g z a t : PTm n}

def cutRange (w c : PTm 2) (W s q p d f z t : PTm n) :=
  let N := Simultaneous.total q p d f
  rangeKernel W (cut w (rightKernel c N (args q p d f) z) N t) N s

ipra_subst cutRange [subst_rangeKernel,subst_cut,subst_rightKernel,Simultaneous.subst_total,Simultaneous.subst_args]

theorem cutRange_dimension (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] cutRange w c W s q p d f z t)
    (gram : Γ ⊢[PRAAx] columnGram W (Simultaneous.total q p d f) s) :
    Γ ⊢[PRAAx] rationalEq (natCode s)
      (multiply (matTrace (mask w (Simultaneous.total q p d f) t) (Simultaneous.total q p d f)) (inst2 c zero z)) := by
  let N := Simultaneous.total q p d f
  let R := cut w (rightKernel c N (args q p d f) z) N t
  have id := matEq_trans (matEq_of_eq (pointAction_at _ _ _ _).eqSymm) (pointAction_origin d f hq hp)
  have e := matEq_trans (matMul_congr_left R N N N id) (matMul_id_left R N N)
  exact rationalEq_congr (.eqRefl _) ((matTrace_congr_matEq e).eqSymm.eqTrans
    (trace_weighted_product (weightList w N t) (rightKernel_diagonal c z hq hp (total_pos d f hq hp)))) (rationalEq_symm (trace_of_range h gram))

theorem cutRange_trace (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] cutRange w c W s q p d f z t)
    (gram : Γ ⊢[PRAAx] columnGram W (Simultaneous.total q p d f) s)
    (hg : Γ ⊢[PRAAx] lt g (Simultaneous.total q p d f))
    (e : Γ ⊢[PRAAx] rationalEq (inst2 c g z) (multiply (inst2 c zero z) a)) :
    Γ ⊢[PRAAx] rationalEq (multiply (natCode s) a)
      (realTrace (inst2 (compressions (pointAction (permutation true))) g
        (orbitArgs q p d f W s)) s) := by
  unfold orbitArgs
  ipra_rw [compressions_at,pointAction_at] using [RationalArgmin.subst_rationalEq,
    subst_realTrace,subst_compressed]
  refine rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_symm (compression_of_range _ h))
  exact (multiply_rationalEq_congr (cutRange_dimension hq hp h gram) (rationalEq_refl _)).eqTrans
    ((multiply_associative _ _ _).eqTrans
      ((multiply_rationalEq_congr (rationalEq_refl _) e).eqSymm.eqTrans
        (trace_weighted_product (weightList w _ t) (rightKernel_diagonal c z hq hp hg)).eqSymm))

theorem subrange_of_cut (h : Γ ⊢[PRAAx] cutRange w c W s q p d f z t)
    (large : let N := Simultaneous.total q p d f
      Γ ⊢[PRAAx] orthProjector (identityMat N) (rightKernel c N (args q p d f) z) N)
    (bit : Γ ⊢[PRAAx] indicator w (Simultaneous.total q p d f) t)
    (support : let N := Simultaneous.total q p d f
      Γ ⊢[PRAAx] fibers w w (rightKernel c N (args q p d f) z) N N t t) :
    let N := Simultaneous.total q p d f
    Γ ⊢[PRAAx] subrange c (cut w (rightKernel c N (args q p d f) z) N t) W s q p d f z :=
  .andI h (.andI (cut_orthogonal large bit support) (.andI large (cut_nested w t large)))

#print axioms cutRange_dimension
#print axioms cutRange_trace
#print axioms subrange_of_cut

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
