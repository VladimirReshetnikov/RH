import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIsometryDescent
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantLaplace

/-! Deleting the final row and column does not change the
determinant if the last row is the corresponding unit vector.
The last cofactor has positive sign, including for a singleton. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBlockDeterminant

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot_before)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalSyntheticDivision (qone qone_canonical qmul_congr qadd_congr
  qmul_zero_left qmul_zero_right qzero_add)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalValueEquality (value_equal_of_code subst_valueEqual)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianScalarDeterminant (scalarDet scalar_det_canonical scalar_det_congr)
open GaussianScalarDeterminantLastRowProduct (minorTable minor_lookup subst_minorTable)
open GaussianScalarDeterminantLaplace (last_row_expansion expansionBody expansion_body_at
  sign_bit_even unitSign summand)
open GaussianRationalFiniteSum (sum_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X N i : PTm n}

def lastUnit (X N : PTm n) :=
  Fm.all (lt (var 0) (succ (Syn.shift N)) ⟶ cell (Syn.shift X) (Syn.shift N) (var 0) ≐
    delta (Syn.shift N) (var 0))

ipra_subst lastUnit [Syn.subst_shift,Syn.shift_subst,subst_cell,subst_delta]

theorem last_at (h : Γ ⊢[PRAAx] lastUnit X N) (hi : Γ ⊢[PRAAx] lt i (succ N)) :
    Γ ⊢[PRAAx] cell X N i ≐ delta N i := by
  ipra_elim h at i with [hi] using [subst_cell,subst_delta]

theorem corner (X N : PTm n) :
    Γ ⊢[PRAAx] scalarDet (minorTable X N N) N ≐ scalarDet X N := by
  apply scalar_det_congr
  ipra_enter [hi,hj] using [subst_minorTable,subst_valueEqual,subst_cell]
  exact value_equal_of_code ((minor_lookup _ _ _ _ _ hi hj).eqTrans
    (entry_congr (.eqRefl _) (slot_before _ _ hj)))

theorem off_diagonal (h : Γ ⊢[PRAAx] lastUnit X N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 expansionBody i (pairT X N) ≐ qzero := by
  have e := (last_at h (Common.lt_succ_of_le (le_of_lt hi))).eqTrans
    (delta_unequal _ _ (Order.ne_symm (Common.ne_of_lt hi)))
  exact (expansion_body_at _ _ _).eqTrans ((qmul_congr
    ((qmul_congr (.eqRefl _) e).eqTrans (qmul_zero_right _)) (.eqRefl _)).eqTrans (qmul_zero_left _))

theorem diagonal (h : Γ ⊢[PRAAx] lastUnit X N) :
    Γ ⊢[PRAAx] inst2 expansionBody N (pairT X N) ≐ scalarDet X N := by
  have e := (last_at h (le_refl (succ N))).eqTrans (delta_equal _ _ (.eqRefl N))
  have s : Γ ⊢[PRAAx] unitSign (N+N) ≐ qone :=
    sign_bit_even _ ((congrAp1 parF (by ipra_ring)).eqTrans (par_double N))
  exact (expansion_body_at _ _ _).eqTrans ((qmul_congr
    ((qmul_congr s e).eqTrans (qmul_one_right _ qone_canonical)) (corner _ _)).eqTrans
      ((qmul_commutative _ _).eqTrans (qmul_one_right _ (scalar_det_canonical _ _))))

theorem last (h : Γ ⊢[PRAAx] lastUnit X N) :
    Γ ⊢[PRAAx] scalarDet X (succ N) ≐ scalarDet X N := by
  refine (last_row_expansion _ _).eqTrans ((GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans
    ((qadd_congr (GaussianRationalMatrixFiniteSums.sum_zero_of_terms _ _ _ ?_)
      (diagonal h)).eqTrans (qzero_add _ (scalar_det_canonical _ _))))
  ipra_enter [hi] with [h] using [subst_lastUnit,subst_qzero]
  exact off_diagonal h hi

#print axioms last

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborBlockDeterminant
