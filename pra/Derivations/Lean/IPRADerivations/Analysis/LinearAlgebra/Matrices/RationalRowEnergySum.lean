import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowEnergy
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAverageTraceSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonnegativeFiniteSums

/-! # Bounds on sums of nonnegative row energies

Rotate tr(Vᵀ S V) to tr((V Vᵀ) S) so that one matrix test applies to
every term and to the sum. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors

open_ipra
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalGreedySubspaceSelection (matSum)
open RationalMatrixAlgebra (matMul subst_matMul matMul_assoc)
open RationalMatrixAverages (test testBody testData subst_testData test_body_at test_sum_eq)
open RationalNonnegativeFiniteSums (sum_nonnegative entry_le_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F : PTm 2} {i N y V m : PTm n}

def energiesNonnegative (F : PTm 2) (N y V m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ rationalLE scalarZero
    (rowEnergy (inst2 F (var 0) (Syn.shift y)) (Syn.shift V) (Syn.shift m)))

ipra_subst energiesNonnegative [Syn.shift_subst,Syn.subst_shift,subst_rationalLE,subst_scalarZero,
  subst_rowEnergy,subst_inst2]

theorem rowEnergy_test (S V m : PTm n) :
    Γ ⊢[PRAAx] test (matMul V (transpose V m m) m m m) S m ≐ rowEnergy S V m :=
  (matTrace_congr_matEq (matMul_assoc V (transpose V m m) S m m m m)).eqTrans
    ((matTrace_mul_cyclic _ _ _ _).eqTrans (matTrace_congr_matEq (matMul_assoc _ _ _ _ _ _ _)))

private theorem energy_entry (F : PTm 2) (V m y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (testBody F) i (testData (matMul V (transpose V m m) m m m) m y) ≐
      rowEnergy (inst2 F i y) V m :=
  (test_body_at F _ _ _ _).eqTrans (rowEnergy_test _ _ _)

private theorem energy_rows (h : Γ ⊢[PRAAx] energiesNonnegative F N y V m) :
    Γ ⊢[PRAAx] nonnegativeRows (testBody F) N (testData (matMul V (transpose V m m) m m m) m y) := by
  unfold nonnegativeRows
  ipra_enter [hi] using [subst_inst2,subst_testData,subst_matMul,subst_transpose]
  ipra_scope j sh Δ shifting [V,m,y]
  exact rationalLE_congr (.eqRefl scalarZero) (energy_entry F V' m' y' j).eqSymm
    (h.allOpen.wk.impE hi)

theorem rowEnergy_sum_nonneg (h : Γ ⊢[PRAAx] energiesNonnegative F N y V m) :
    Γ ⊢[PRAAx] rationalLE scalarZero (rowEnergy (matSum F N y m) V m) :=
  rationalLE_congr (.eqRefl _) ((test_sum_eq F _ m y N).eqSymm.eqTrans (rowEnergy_test _ V m))
    (sum_nonnegative _ _ _ (energy_rows h))

theorem rowEnergy_le_sum (h : Γ ⊢[PRAAx] energiesNonnegative F N y V m)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] rationalLE (rowEnergy (inst2 F i y) V m) (rowEnergy (matSum F N y m) V m) :=
  rationalLE_congr (energy_entry F V m y i) ((test_sum_eq F _ m y N).eqSymm.eqTrans
    (rowEnergy_test _ V m)) (entry_le_sum _ _ _ _ hi (energy_rows h))

#print axioms rowEnergy_test
#print axioms rowEnergy_sum_nonneg
#print axioms rowEnergy_le_sum

end LeanProofs.IPRA.Analysis.RationalMatrixTraceAndProjectors
