import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalComplexDot
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSamplePrograms

/-! # Summing the sampled values against a rational column -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalFunctionalPairing

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalHorner (qmul subst_qmul)
open RationalAlgebra (multiply_congr add_congr negative_congr)
open RationalGaussianEmbedding (embed subst_embed)
open RationalStarAlgebraTraceForm (algMul stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sampleTerm (Z : PTm 3) : PTm 2 :=
  qmul (inst3 Z (var 0) (fstT (var 1)) (fstT (sndT (var 1))))
    (embed (cell (sndT (sndT (var 1))) (var 0) zero))

def sampleSum (Z : PTm 3) (d j x G : PTm n) :=
  sum (sampleTerm Z) d (pairT j (pairT x G))

ipra_subst sampleSum [subst_sum,subst_pairT]

theorem sampleTerm_at (Z : PTm 3) (i j x G : PTm n) :
    Γ ⊢[PRAAx] inst2 (sampleTerm Z) i (pairT j (pairT x G)) ≐
      qmul (inst3 Z i j x) (embed (cell G i zero)) := by
  ipra_eval [sampleTerm,subst_qmul,subst_inst3,subst_embed,subst_cell]
  exact GaussianRationalSyntheticDivision.qmul_congr
    (congrInst3 Z (.eqRefl i) (fst_pair _ _) ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)))
    (.eqRefl _)

private theorem read_pair {a r s : PTm n} (b : PTm n)
    (re : Γ ⊢[PRAAx] r ≐ fstT a) (im : Γ ⊢[PRAAx] s ≐ sndT a) :
    Γ ⊢[PRAAx] qmul a b ≐ qmul (pairT r s) b := by
  have f := re.eqSymm.eqTrans (fst_pair r s).eqSymm
  have g := im.eqSymm.eqTrans (snd_pair r s).eqSymm
  exact congrPairT
    (add_congr (multiply_congr f (.eqRefl _)) (negative_congr (multiply_congr g (.eqRefl _))))
    (add_congr (multiply_congr f (.eqRefl _)) (multiply_congr g (.eqRefl _)))

theorem sample_sum (Z : PTm 3) (d j x G : PTm n) :
    Γ ⊢[PRAAx] complexDot (realSamples Z d j x) (imagSamples Z d j x) d G ≐
      sampleSum Z d j x G := by
  apply complexDot_sum
  ipra_enter [hi] using [subst_cell,subst_embed,subst_realSamples,subst_imagSamples,
    subst_qmul,subst_inst2,subst_pairT]
  exact (sampleTerm_at Z _ _ _ _).eqTrans
    (read_pair _ (realSamples_at Z _ _ hi) (imagSamples_at Z _ _ hi))

theorem sample_product_sum {Γ : List (Fm PTm 1)} (Z : PTm 3) (E d j i k : PTm 1) :
    Γ ⊢[PRAAx] sampleProduct Z E d j i k ≐
      sampleSum Z d j (var 0) (algMul E d (stdCol d i) (stdCol d k)) :=
  sample_sum Z _ _ _ _

#print axioms sampleTerm_at
#print axioms sample_sum
#print axioms sample_product_sum

end LeanProofs.IPRA.Analysis.RationalFunctionalPairing
