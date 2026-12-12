import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexEnlargement
import IPRADerivations.Analysis.LinearAlgebra.Determinants.Expansions.GaussianScalarDeterminantLaplace
import IPRADerivations.Core.ParityArith

/-! An auxiliary last row supported at its diagonal contributes
exactly that scalar. The upper-right block is unrestricted. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.RuntimePermutationDeletion (slot_before)
open GaussianPolynomialDeterminantTerms (cell one_mul_canonical)
open GaussianRationalHorner (qmul qzero canonical qmul_canonical)
open GaussianRationalMatrixFiniteSums (sum_zero_of_terms)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qmul_zero_left qmul_zero_right qzero_add)
open GaussianRationalValueEquality (equal_values_of_recode_equal)
open GaussianScalarDeterminant (scalarDet scalar_det_congr scalarCellsEqual scalarRowEqual)
open GaussianScalarDeterminantLaplace (expansionBody expansion_body_at summand unitSign last_row_expansion sign_bit_even)
open GaussianScalarDeterminantLastRowProduct (minor_lookup cell_congr minorTable subst_minorTable)
open GaussianTranslatedNonconstant (recode_congr)
open TerminalIndexedMatrix (same sameRow get)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def zerosBefore (A m : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift m) ⟶
  cell (Syn.shift A) (Syn.shift m) (var 0) ≐ qzero)

ipra_subst zerosBefore [Syn.subst_shift,Syn.shift_subst]

private theorem vanish (A m : PTm n) (h : Γ ⊢[PRAAx] zerosBefore A m) :
    Γ ⊢[PRAAx] scalarDet A (succ m) ≐ summand A m m := by
  have a : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum expansionBody m (pairT A m) ≐ qzero := by
    apply sum_zero_of_terms
    ipra_enter [hj] using [subst_pairT]
    have e := h.allOpen.wk.impE hj
    exact (expansion_body_at _ _ _).eqTrans ((qmul_congr ((qmul_congr (.eqRefl _) e).eqTrans
      (qmul_zero_right _)) (.eqRefl _)).eqTrans (qmul_zero_left _))
  exact (last_row_expansion A m).eqTrans ((GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans
    ((qadd_congr a (expansion_body_at A m m)).eqTrans (qzero_add _ (qmul_canonical _ _))))

private theorem retain (A B m : PTm n) (h : Γ ⊢[PRAAx] same A B m) :
    Γ ⊢[PRAAx] scalarDet (minorTable A m m) m ≐ scalarDet B m := by
  apply scalar_det_congr
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] with [h] using [subst_minorTable,TerminalIndexedMatrix.subst_same]
  exact equal_values_of_recode_equal _ _ (recode_congr
    ((minor_lookup _ _ _ _ _ hi hj).eqTrans ((cell_congr (.eqRefl _) (.eqRefl _)
      (slot_before _ _ hj)).eqTrans (get h hi hj))))

theorem border (A B m z : PTm n) (h : Γ ⊢[PRAAx] same A B m)
    (zeros : Γ ⊢[PRAAx] zerosBefore A m) (diag : Γ ⊢[PRAAx] cell A m m ≐ z)
    (hz : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] qmul (scalarDet B m) z ≐ scalarDet A (succ m) := by
  have s := sign_bit_even _ (par_self_add (Γ := Γ) m)
  have w := (qmul_congr s diag).eqTrans (one_mul_canonical _ hz)
  exact (qmul_commutative _ _).eqTrans ((qmul_congr w.eqSymm (retain _ _ _ h).eqSymm).eqTrans
    (vanish A m zeros).eqSymm)

#print axioms border

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
