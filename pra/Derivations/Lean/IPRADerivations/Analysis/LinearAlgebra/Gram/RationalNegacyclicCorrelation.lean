import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNegacyclicIsometry
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerProduct

/-! # Correlations of phase columns on a weighted sample space

The sample map can be rectangular. A common change of phase preserves
the correlation. Adding half a period on the first side negates it. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic

open_ipra
open RationalBlockTriangular (matNeg matNeg_congr_matEq)
open RationalKroneckerProduct (matKron subst_matKron matKron_neg_right matKron_congr_matEq
  metricGram_matKron)
open RationalLocalExceptional (matMul_neg_left)
open RationalLocalOptimalCarry (transpose_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram transpose_matNeg)
open RationalMetricPairing (pairing subst_pairing pairing_isometry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i h G H T a b : PTm n}

def correlation (G X Y b h m : PTm n) :=
  pairing (matKron G (phaseMetric h) b b h h) X Y (b*h) m

def translate (T X a b h i m : PTm n) :=
  matMul (matKron T (shiftMatrix h i) a b h h) X (a*h) (b*h) m

ipra_subst correlation [subst_pairing,subst_matKron,subst_phaseMetric]
ipra_subst translate [subst_matMul,subst_matKron,subst_shiftMatrix]

theorem translate_wrap (T X a b i m : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] matEq (translate T X a b h (i+h) m)
      (matNeg (translate T X a b h i m) (a*h) m) (a*h) m :=
  matEq_trans (matMul_congr_left X (a*h) (b*h) m
    (matEq_trans (matKron_congr_matEq (matEq_refl T a b) (shift_wrap i hh))
      (matKron_neg_right _ _ _ _ _ _))) (matMul_neg_left _ _ _ _ _)

theorem common_phase (X Y m : PTm n) (hi : Γ ⊢[PRAAx] lt i h)
    (iso : Γ ⊢[PRAAx] matEq (metricGram G T a b) H b b) :
    Γ ⊢[PRAAx] matEq (correlation G (translate T X a b h i m) (translate T Y a b h i m) a h m)
      (correlation H X Y b h m) m m :=
  matEq_symm (pairing_isometry _ _ _ _ _ _ _ _
    (matEq_trans (metricGram_matKron G (phaseMetric h) T (shiftMatrix h i) a b h h)
      (matKron_congr_matEq iso (shift_isometry hi))))

theorem opposite_phase (X Y m : PTm n) (hi : Γ ⊢[PRAAx] lt i h)
    (iso : Γ ⊢[PRAAx] matEq (metricGram G T a b) H b b) :
    Γ ⊢[PRAAx] matEq (correlation G (translate T X a b h (i+h) m) (translate T Y a b h i m) a h m)
      (matNeg (correlation H X Y b h m) m m) m m := by
  have hh : Γ ⊢[PRAAx] le one h := by ipra_le! with [hi]
  have adj := matEq_trans (transpose_congr_matEq (translate_wrap T X a b i m hh))
    (transpose_matNeg _ _ _)
  have neg := matEq_trans (matMul_congr_left (matKron G (phaseMetric h) a a h h) m (a*h) (a*h) adj)
    (matMul_neg_left _ _ _ _ _)
  exact matEq_trans (matMul_congr_left _ m (a*h) m neg)
    (matEq_trans (matMul_neg_left _ _ _ _ _) (matNeg_congr_matEq (common_phase X Y m hi iso)))

#print axioms translate_wrap
#print axioms common_phase
#print axioms opposite_phase

end LeanProofs.IPRA.Analysis.RationalNegacyclic
