import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalActionOrigin
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAdjointSums
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConvolutionAction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelProjection

/-! # Orthogonal projection from a convolution idempotent

An isometric action pairs each translation with its inverse under the
metric. Inversion therefore pairs the terms of the weighted sum with
their adjoints whenever it fixes the coefficients. For central
convolution idempotents this last property follows from the regular
kernel. No positivity or nonsingularity assumption is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total args total_pos subst_total subst_args permutation permutation_zero permutes_ranks
    relativeIndex relativeIndex_at permutes_relative)
open GaussianRationalPermutationSum (range_at inverse_at)
open GaussianRationalRowIndependence (transpose)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalCayley (adjoints subst_adjoints scale_adjoints)
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalFiniteSum (termwiseEq term)
open RationalIndependentColumns (complement idempotent isometries isometry_at subst_isometries)
open RationalInvariantSubspace (action_mul)
open RationalMatrixTraceAndProjectors (matSub_sub_cancel)
open RationalMatrixAlgebra
open RationalMatrixAverages (weighted weighted_at weighted_product weighted_ext)
open RationalMatrixFamilies (selfAdjoint_sum)
open RationalMetricTraceInequalities (selfAdjoint orthProjector orthProjector_complement isMetricIsometry)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {U c : PTm 2} {G m N i q p d f w y u : PTm n}

theorem isometry_adjoint {A B E : PTm n} (iso : Γ ⊢[PRAAx] isMetricIsometry G A m)
    (inv : Γ ⊢[PRAAx] matEq (matMul A B m m m) E m m)
    (fix : Γ ⊢[PRAAx] matEq (matMul G E m m m) G m m) :
    Γ ⊢[PRAAx] adjoints G A B m := by
  let L := matMul (transpose A m m) G m m m
  refine matEq_symm (matEq_trans (matMul_congr_left B m m m (matEq_symm iso)) ?_)
  exact matEq_trans (matMul_assoc L A B m m m m)
    (matEq_trans (matMul_congr_right L m m m inv)
      (matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matMul_congr_right _ _ _ _ fix)))

namespace Regular

theorem action_adjoint (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (iso : Γ ⊢[PRAAx] isometries U G (total q p d f) m y)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) (permutation true)
      (total q p d f) m y (args q p d f))
    (hi : Γ ⊢[PRAAx] lt i (total q p d f)) :
    let j := inst2 relativeIndex i (pairT zero (args q p d f))
    Γ ⊢[PRAAx] adjoints G (inst2 U i y) (inst2 U j y) m := by
  intro j
  have pos := total_pos d f hq hp
  have origin := matEq_trans (matEq_symm (action_mul act pos pos))
    (matEq_of_eq (congrInst2 U (permutation_zero hq hp pos) (.eqRefl _)))
  have fix := idempotent_fixes_metric (isometry_at iso pos) origin
  have pi := permutes_ranks hq hp hi
  have bound := range_at _ _ _ _ (permutes_relative hq hp pos).andE₁ hi
  have e := (congrInst2 (permutation false) (relativeIndex_at i zero (args q p d f))
    (.eqRefl (pairT i (args q p d f)))).eqTrans (inverse_at _ _ _ _ _ pi.andE₂.andE₂.andE₂ pos)
  exact isometry_adjoint (isometry_at iso hi) (matEq_trans (matEq_symm (action_mul act hi bound))
    (matEq_of_eq (congrInst2 U e (.eqRefl _)))) fix

theorem inversion_at (inv : Γ ⊢[PRAAx] inversionInvariant c N u w) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalEq (inst2 c (inst2 relativeIndex i (pairT zero u)) w) (inst2 c i w) := by
  refine rationalEq_trans (rationalEq_of_eq ((congrInst2 c (relativeIndex_at _ _ _) (.eqRefl _)).eqTrans
    (inverted_at c _ _ _).eqSymm)) ?_
  ipra_elim inv at i with [hi] using [inversionInvariant,termwiseEq,term,subst_rationalEq,subst_inst2]

theorem weighted_selfAdjoint (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (iso : Γ ⊢[PRAAx] isometries U G (total q p d f) m y)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) (permutation true)
      (total q p d f) m y (args q p d f))
    (inv : Γ ⊢[PRAAx] inversionInvariant c (total q p d f) (args q p d f) w) :
    Γ ⊢[PRAAx] selfAdjoint G (weighted c U (total q p d f) w y m) m := by
  refine selfAdjoint_sum (permutes_relative hq hp (total_pos d f hq hp)) ?_
  ipra_enter [hi] with [hq,hp,iso,act,inv] using [subst_total,subst_args,subst_isometries,
    subst_leftAction,subst_inversionInvariant,subst_adjoints,subst_inst2,RationalMatrixAverages.subst_data]
  ipra_rw [weighted_at c U _ _ _ _,weighted_at c U _ _ _ _] using [subst_adjoints]
  exact scale_adjoints (rationalEq_symm (inversion_at inv hi)) (action_adjoint hq hp iso act hi)

theorem weighted_idempotent (act : Γ ⊢[PRAAx] leftAction U (permutation false) (permutation true) N m y u)
    (idem : Γ ⊢[PRAAx] convolutionIdempotent c N u w) :
    Γ ⊢[PRAAx] idempotent (weighted c U N w y m) m :=
  matEq_trans (weighted_product c c w w act) (weighted_ext U y m idem)

theorem weighted_projector (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (iso : Γ ⊢[PRAAx] isometries U G (total q p d f) m y)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) (permutation true)
      (total q p d f) m y (args q p d f))
    (inv : Γ ⊢[PRAAx] inversionInvariant c (total q p d f) (args q p d f) w)
    (idem : Γ ⊢[PRAAx] convolutionIdempotent c (total q p d f) (args q p d f) w) :
    Γ ⊢[PRAAx] orthProjector G (weighted c U (total q p d f) w y m) m :=
  .andI (weighted_idempotent act idem) (weighted_selfAdjoint hq hp iso act inv)

theorem central_projector (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (iso : Γ ⊢[PRAAx] isometries U G (total q p d f) m y)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) (permutation true)
      (total q p d f) m y (args q p d f))
    (hc : Γ ⊢[PRAAx] central c (total q p d f) (args q p d f) w)
    (idem : Γ ⊢[PRAAx] convolutionIdempotent c (total q p d f) (args q p d f) w) :
    Γ ⊢[PRAAx] orthProjector G (weighted c U (total q p d f) w y m) m :=
  weighted_projector hq hp iso act ((kernel_symmetric_iff c d f w hq hp).iffMp
    (symmetric_of_central hq hp hc (kernel_idempotent hq hp idem))) idem

end Regular

namespace ProjectionData

def goodProjection (D : ProjectionData n) (U : PTm 2) (m N y : PTm n) :=
  complement (weighted D.coeff U N D.coeffArg y m) m

theorem good_complement (D : ProjectionData n) (U : PTm 2) (m N y : PTm n) :
    Γ ⊢[PRAAx] matEq (complement (D.goodProjection U m N y) m) (weighted D.coeff U N D.coeffArg y m) m m :=
  matSub_sub_cancel _ _ _ _

theorem good_projector (D : ProjectionData n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (iso : Γ ⊢[PRAAx] isometries U G (total q p d f) m y)
    (act : Γ ⊢[PRAAx] leftAction U (permutation false) (permutation true)
      (total q p d f) m y (args q p d f))
    (hc : Γ ⊢[PRAAx] Regular.central D.coeff (total q p d f) (args q p d f) D.coeffArg)
    (idem : Γ ⊢[PRAAx] Regular.convolutionIdempotent D.coeff (total q p d f) (args q p d f) D.coeffArg) :
    Γ ⊢[PRAAx] orthProjector G (D.goodProjection U m (total q p d f) y) m :=
  orthProjector_complement (Regular.central_projector hq hp iso act hc idem)

#print axioms Regular.weighted_projector
#print axioms good_complement
#print axioms good_projector

end ProjectionData

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
