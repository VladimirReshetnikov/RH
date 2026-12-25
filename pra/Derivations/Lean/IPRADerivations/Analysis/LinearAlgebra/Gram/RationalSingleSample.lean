import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSampleSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProductCode
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalSingleTerm
import IPRADerivations.Analysis.Polynomials.Horner.GaussianReciprocalHorner

/-! # Reading one sample and changing column representatives -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalFunctionalPairing

open_ipra
open GaussianRationalHorner (canonical canonical_congr)
open GaussianRationalSingleTerm (sum_single othersZero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianReciprocalHorner (qmul_one_right)
open RationalGaussianEmbedding (embed_congr embed_zero embed_one)
open RationalMatrixAlgebra (matEq matMul_congr_right product_code cell_congr)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol stdCol_diag stdCol_off)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d G H k : PTm n}

theorem sample_single (Z : PTm 3) (j x : PTm n) (hk : Γ ⊢[PRAAx] lt k d)
    (canonicalSample : Γ ⊢[PRAAx] canonical (inst3 Z k j x)) :
    Γ ⊢[PRAAx] sampleSum Z d j x (stdCol d k) ≐ inst3 Z k j x := by
  have hit := (sampleTerm_at (Γ := Γ) Z k j x (stdCol d k)).eqTrans
    ((qmul_congr (.eqRefl _) ((embed_congr (stdCol_diag d k k hk hk (.eqRefl _))).eqTrans
      embed_one)).eqTrans (qmul_one_right _ canonicalSample))
  refine (sum_single _ _ _ _ hk ?_ (canonical_congr hit canonicalSample)).eqTrans hit
  unfold othersZero
  ipra_enter [hi,ne] with [hk] using [subst_stdCol,subst_pairT,subst_inst2]
  exact (sampleTerm_at Z _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) ((embed_congr (stdCol_off _ _ _ hi hk ne)).eqTrans
      embed_zero)).eqTrans (qmul_zero_right _))

theorem complexDot_congr (R S : PTm n) (eq : Γ ⊢[PRAAx] matEq G H d one) :
    Γ ⊢[PRAAx] complexDot R S d G ≐ complexDot R S d H :=
  congrPairT (cell_congr (product_code (matMul_congr_right R one d one eq)) (.eqRefl _) (.eqRefl _))
    (cell_congr (product_code (matMul_congr_right S one d one eq)) (.eqRefl _) (.eqRefl _))

theorem sample_congr (Z : PTm 3) (j x : PTm n) (eq : Γ ⊢[PRAAx] matEq G H d one) :
    Γ ⊢[PRAAx] sampleSum Z d j x G ≐ sampleSum Z d j x H :=
  (sample_sum Z d j x G).eqSymm.eqTrans ((complexDot_congr _ _ eq).eqTrans (sample_sum Z d j x H))

#print axioms sample_single
#print axioms complexDot_congr
#print axioms sample_congr

end LeanProofs.IPRA.Analysis.RationalFunctionalPairing
