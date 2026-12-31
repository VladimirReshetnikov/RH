import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianCoordinates
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumLinearity
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalKernelModels

/-! # Extracting a common rational factor from a Gaussian sum

A term can be given by a Gaussian value v times the embedding of a
scaled weight a w. Two rational programs compute w Re(v) and w Im(v).
The factor a can be applied once, after the two rational sums. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalGaussianRealPart

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianRationalHorner (qmul)
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr)
open RationalArithmetic (multiply)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (embed)
open RationalKernel (sum_in_model)
open RationalSumLinearity (scaledBody scaled_term sum_homogeneous)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T R I : PTm 2}

private theorem scaled_coordinate (B : PTm 2) (t y a w v : PTm n)
    (e : Γ ⊢[PRAAx] inst2 B t y ≐ multiply w v) :
    Γ ⊢[PRAAx] multiply v (multiply a w) ≐ inst2 (scaledBody B) t (pairT a y) :=
  (multiply_commutative _ _).eqTrans ((multiply_associative a w v).eqTrans
    ((multiply_congr (.eqRefl a) e.eqSymm).eqTrans (scaled_term B t a y).eqSymm))

theorem weighted_coordinates {t x y a v w : PTm n}
    (h : Γ ⊢[PRAAx] inst2 T t x ≐ qmul v (embed (multiply a w)))
    (r : Γ ⊢[PRAAx] inst2 R t y ≐ multiply w (fstT v))
    (s : Γ ⊢[PRAAx] inst2 I t y ≐ multiply w (sndT v)) :
    Γ ⊢[PRAAx] inst2 (realBody T) t x ≐ inst2 (scaledBody R) t (pairT a y) ⋏
      inst2 (imagBody T) t x ≐ inst2 (scaledBody I) t (pairT a y) := by
  have u := (congrFst h).eqTrans ((real_product _ _).eqTrans (scaled_coordinate R t y a w _ r))
  have z := (congrSnd h).eqTrans ((imag_product _ _).eqTrans (scaled_coordinate I t y a w _ s))
  simpa only [realBody,imagBody,inst2,subst_fstT,subst_sndT] using Prf.andI u z

theorem weighted_pair_sum {M : PRAModel} {z : M.V} (T R I : PTm 2) (N x y a : PTm 1)
    (h : ∀ t, lt t N ∈ theory M z → ∃ v w,
      (inst2 T t x ≐ qmul v (embed (multiply a w))) ∈ theory M z ∧
      (inst2 R t y ≐ multiply w (fstT v)) ∈ theory M z ∧
      (inst2 I t y ≐ multiply w (sndT v)) ∈ theory M z) :
    (GaussianRationalFiniteSum.sum T N x ≐
      pairT (multiply a (sum R N y)) (multiply a (sum I N y))) ∈ theory M z := by
  have terms : ∀ t, lt t N ∈ theory M z →
      (inst2 (realBody T) t x ≐ inst2 (scaledBody R) t (pairT a y) ⋏
        inst2 (imagBody T) t x ≐ inst2 (scaledBody I) t (pairT a y)) ∈ theory M z := by
    intro t ht
    obtain ⟨v,w,u,r,s⟩ := h t ht
    ipra_derive [u,r,s]
    exact weighted_coordinates u r s
  have re := sum_in_model (realBody T) (scaledBody R) N x (pairT a y)
    (fun t ht => (mem_and_iff.mp (terms t ht)).1)
  have im := sum_in_model (imagBody T) (scaledBody I) N x (pairT a y)
    (fun t ht => (mem_and_iff.mp (terms t ht)).2)
  ipra_derive [re,im]
  exact (pair_sum T N x).eqTrans (congrPairT (re.eqTrans (sum_homogeneous R N a y))
    (im.eqTrans (sum_homogeneous I N a y)))

#print axioms weighted_coordinates
#print axioms weighted_pair_sum

end LeanProofs.IPRA.Analysis.RationalGaussianRealPart
