import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRealDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianGramCancellation

/-! # Prescribing the identity row in a Gaussian family

A subsequent diagonal replacement by the real part of one leaves
this row equal to the identity after taking real coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalLagrangeCardinals (delta_equal)
open GaussianRationalSyntheticDivision (qone)
open RationalArgmin (subst_rationalEq)
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalMatrixAlgebra
open RationalRealification (realify_id)
open SpreadCodedMatrixAlgebra (matId subst_matId matId_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j s : PTm n}

def identityRow (T : PTm 2) : PTm 2 :=
  condVal (eqb (var 0) zero) (matId (fstT (var 1))) (inst2 T (var 0) (sndT (var 1)))

theorem identityRow_at (T : PTm 2) (s t i : PTm n) :
    Γ ⊢[PRAAx] inst2 (identityRow T) i (pairT s t) ≐
      condVal (eqb i zero) (matId s) (inst2 T i t) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT s t] (identityRow T) ≐ _
  simp only [identityRow,subst_condVal,subst_eqb,subst_inst2,subst_matId,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_zero]
  ipra_pair_simp using [subst_condVal,subst_matId,subst_inst2]

theorem identityRow_zero (T : PTm 2) (s t : PTm n) :
    Γ ⊢[PRAAx] inst2 (identityRow T) zero (pairT s t) ≐ matId s :=
  (identityRow_at _ _ _ _).eqTrans (condVal_one (eqb_of_eq (.eqRefl _)))

theorem identityRow_ne (T : PTm 2) (s t : PTm n) (h : Γ ⊢[PRAAx] neg (i ≐ zero)) :
    Γ ⊢[PRAAx] inst2 (identityRow T) i (pairT s t) ≐ inst2 T i t :=
  (identityRow_at _ _ _ _).eqTrans (condVal_zero (eqb_of_ne h))

theorem identity_diagonal_cell (hi : Γ ⊢[PRAAx] lt i s) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] cell (withRealDiagonal (matId s) s (fstT qone)) i j ≐ cell (matId s) i j := by
  ipra_rcases eq_or_ne i j as e | ne with [hi,hj]
  · ipra_rw [e] using [subst_cell]
    refine (withRealDiagonal_hit _ _ hj).eqTrans ?_
    have d := (matId_at _ _ _ hj hj).eqTrans (delta_equal _ _ (.eqRefl _))
    ipra_rw [d] using [subst_pairT,subst_sndT]
    unfold qone GaussianRationalHorner.ofGaussian
    ipra_pair_simp
  exact withRealDiagonal_miss _ _ hi hj ne

theorem identity_diagonal (s : PTm n) :
    Γ ⊢[PRAAx] matEq (realified (withRealDiagonal (matId s) s (fstT qone)) s s)
      (identityMat (s*two)) (s*two) (s*two) := by
  refine matEq_trans (realified_of_parts ?_) (realify_id s)
  unfold parts columnParts
  ipra_enter [hj,hi] using [subst_identityMat,subst_zeroMat,subst_rationalEq,subst_cell,
    subst_fstT,subst_sndT,subst_withRealDiagonal,subst_matId]
  ipra_rw [identity_diagonal_cell hi hj] using [subst_fstT,subst_sndT,subst_rationalEq]
  exact parts_at (parts_id _) hi hj

#print axioms identityRow_zero
#print axioms identityRow_ne
#print axioms identity_diagonal

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
