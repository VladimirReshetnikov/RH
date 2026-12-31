import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGaussianKernelSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCoefficientTable

/-! # The two coordinates of a packet projection

Assume that each translated value is read at the indicated label.
In the selected case the value is the translated support sum. In the
auxiliary case it is a direct observation. The two rational sums
have the same weights in both cases. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalProjectedEnergy.Regular (weighted_label_sum scaledPair labelSum)
open TerminalGeneratorCoordinate (data projected term_at direct directBody direct_term_at)
open TerminalGeneratorProjection (target subst_target constant_target_at)

variable {M : PRAModel} {z : M.V} {i m : PTm 1}

def labelPair (c F : PTm 2) (W : PTm 3) (N y w k a : PTm 1) :=
  scaledPair N (labelSum c F (fstT W) N y w k a) (labelSum c F (sndT W) N y w k a)

theorem projected_labels (c F : PTm 2) (W : PTm 3) (R S N y w k a j X : PTm 1)
    (hi : lt i m ∈ theory M z)
    (read : ∀ t, lt t N ∈ theory M z →
      (TerminalGeneratorTranslate.sum (packet c R S m N w) m i t j X ≐
        inst3 W (inst2 F t y) k a) ∈ theory M z) :
    (projected (packet c R S m N w) m i j N X ≐ labelPair c F W N y w k a) ∈ theory M z := by
  let U := packet c R S m N w
  refine weighted_label_sum TerminalGeneratorCoordinate.body c F W N (data U m i j X) y w k a ?_
  intro t ht
  ipra_derive [hi,ht,v := read t ht]
  exact (term_at U m i j X t).eqTrans (qmul_congr v (target_at c R S w ht hi))

theorem direct_labels (c F : PTm 2) (W : PTm 3) (R N y w k a j : PTm 1)
    (hi : lt i m ∈ theory M z)
    (read : ∀ t, lt t N ∈ theory M z →
      (target (cell R t j) m i ≐ inst3 W (inst2 F t y) k a) ∈ theory M z) :
    (direct (pairT R (column c m N w)) m i j N ≐ labelPair c F W N y w k a) ∈ theory M z := by
  let U := pairT R (column c m N w)
  refine weighted_label_sum directBody c F W N (data U m i j zero) y w k a ?_
  intro t ht
  ipra_derive [hi,ht,v := read t ht]
  refine (direct_term_at U m i j t).eqTrans (qmul_congr ?_ ?_)
  · ipra_rw [fst_pair R (column c m N w)] using [subst_target,subst_cell]
    exact v
  · ipra_rw [snd_pair R (column c m N w),column_at c m w ht] using [subst_target,subst_cell]
    exact constant_target_at _ _ _ hi

#print axioms projected_labels
#print axioms direct_labels

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn
