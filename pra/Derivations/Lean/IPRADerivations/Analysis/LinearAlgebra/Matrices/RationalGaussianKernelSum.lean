import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCentralProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelCoefficientBound
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianWeightedSum

/-! # A Gaussian sum with regular coefficients on label values

Use the same coefficient program and label lookup for both coordinates.
The group order multiplies the output of each rational sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianRationalHorner (qmul)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (embed)
open RationalGaussianRealPart (weighted_pair_sum)
open RationalPermutationSum (atIndex atIndex_at)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def labelSum (c F : PTm 2) (W : PTm 3) (N y w k a : PTm n) :=
  sum (atIndex (kernelWeight c W) F) N (pairT y (pairT w (pairT k a)))

def scaledPair (N u v : PTm n) :=
  pairT (multiply (natCode N) u) (multiply (natCode N) v)

theorem scaled_pair_congr (N : PTm n) {u v u' v' : PTm n}
    (hu : Γ ⊢[PRAAx] u ≐ u') (hv : Γ ⊢[PRAAx] v ≐ v') :
    Γ ⊢[PRAAx] scaledPair N u v ≐ scaledPair N u' v' :=
  congrPairT (multiply_congr (.eqRefl _) hu) (multiply_congr (.eqRefl _) hv)

theorem label_weight_at (c F : PTm 2) (W : PTm 3) (t y w k a : PTm n) :
    Γ ⊢[PRAAx] inst2 (atIndex (kernelWeight c W) F) t (pairT y (pairT w (pairT k a))) ≐
      multiply (inst2 c t w) (inst3 W (inst2 F t y) k a) :=
  (atIndex_at _ _ _ _ _).eqTrans (kernel_weight_at _ _ _ _ _ _ _)

theorem weighted_label_sum {M : PRAModel} {z : M.V}
    (T c F : PTm 2) (W : PTm 3) (N x y w k a : PTm 1)
    (h : ∀ t, lt t N ∈ theory M z →
      (inst2 T t x ≐ qmul (inst3 W (inst2 F t y) k a) (embed (scaledCoefficient c N t w)))
        ∈ theory M z) :
    (GaussianRationalFiniteSum.sum T N x ≐ scaledPair N
      (labelSum c F (fstT W) N y w k a) (labelSum c F (sndT W) N y w k a)) ∈ theory M z := by
  refine weighted_pair_sum T (atIndex (kernelWeight c (fstT W)) F)
    (atIndex (kernelWeight c (sndT W)) F) N x (pairT y (pairT w (pairT k a))) (natCode N) ?_
  intro t ht
  refine ⟨inst3 W (inst2 F t y) k a,inst2 c t w,h t ht,?_,?_⟩
  · ipra_derive []
    simpa only [inst3,subst_fstT] using label_weight_at c F (fstT W) t y w k a
  · ipra_derive []
    simpa only [inst3,subst_sndT] using label_weight_at c F (sndT W) t y w k a

#print axioms scaled_pair_congr
#print axioms label_weight_at
#print axioms weighted_label_sum

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
