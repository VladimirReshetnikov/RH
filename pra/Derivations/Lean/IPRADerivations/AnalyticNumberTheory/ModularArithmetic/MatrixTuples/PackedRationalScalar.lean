import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixScalingLaws
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalEntries
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTriangularHorner

/-! # Scalar matrices at prime-power precision

Packing a scalar matrix reads just the scalar code on the diagonal.
This entrywise identity holds before imposing integrality on the scalar.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.FiniteSetExponential (rem_of_lt)
open Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open RationalMatrixAlgebra (diagMat_diag diagMat_off)
open RationalMatrixScaling (constVec constVec_at scalarMat subst_scalarMat)
open RationalPrimeDivisibility (scalarResidue subst_scalarResidue scalar_residue_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k m i j s : PTm n}

private theorem scalarMat_residue_at (s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hi : Γ ⊢[PRAAx] lt i m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] scalarResidue p k (cell (scalarMat s m) i j) ≐
      rem (eqb j i * scalarResidue p k s) (pw p k) := by
  unfold scalarMat
  ipra_cases (eq_or_ne i j) as [hit,miss] with [hp,hq,hi,hj]
  · have e := (diagMat_diag m (constVec s m) i j hi hj hit).eqTrans (constVec_at _ _ _ hi)
    ipra_rw [e,eqb_of_eq hit.eqSymm,IPRA.one_mul _] using [subst_scalarResidue,rem]
    exact (rem_of_lt (Common.pos_of_two_le hq) (scalar_residue_lt p k s hp)).eqSymm
  · ipra_rw [diagMat_off m (constVec s m) i j hi hj miss,eqb_of_ne (Order.ne_symm miss),
      IPRA.zero_mul] using [subst_scalarResidue,rem]
    exact (scalar_residue_zero k hp).eqTrans (GRH.rem_zero_left (le_trans Common.one_le_two hq)).eqSymm

theorem localPack_scalarMat (m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] localPack p k m m (scalarMat s m) ≐ scalarMatrix (pw p k) m (scalarResidue p k s) := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have h := le_trans Common.one_le_two hq
  refine ext h (localPack_lt _ _ _ _ hp) (scalarMatrix_lt _ _ h) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,hq] using [Fermat.subst_prime,subst_entry,subst_localPack,
    subst_scalarMat,subst_scalarMatrix,subst_scalarResidue,pw,subst_ap2]
  exact (localPack_at _ _ hp hi hj).eqTrans ((scalarMat_residue_at _ hp hq hi hj).eqTrans
    (scalarMatrix_entry _ _ _ _ hq hi hj).eqSymm)

#print axioms localPack_scalarMat

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
