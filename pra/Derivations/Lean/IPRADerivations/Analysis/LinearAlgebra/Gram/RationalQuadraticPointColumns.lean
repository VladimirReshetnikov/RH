import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeAxisColumns
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalQuadraticPowers

/-! # A single program for the unit columns of all local blocks

The selector can read either component of a pair of point descriptions.
The prime and the row-major block index vary independently of it. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.Analysis.RationalQuadratic

open_ipra
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLatticeBox (integer_column)
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U J m D t x i j : PTm n} {w : PTm 1}

def pointBasisInput (J U m D t : PTm n) := pairT J (pairT (pairT U m) (pairT D t))

private def columnAt (F : PTm 2) (s p z : PTm n) :=
  let u := fstT (sndT z)
  let v := sndT (sndT z)
  let U := fstT u
  let m := sndT u
  colOfMat (basisBlock F (fstT z) U m (fstT v) (sndT v) p (quo s U) (rem s U)) zero (m*two)

def basisColumns (F : PTm 2) (w : PTm 1) : PTm 2 :=
  columnAt F (var 0) (fstT (var 1)) (inst1 w (sndT (var 1)))

ipra_subst pointBasisInput [subst_pairT]
ipra_subst columnAt [subst_colOfMat,subst_basisBlock,subst_fstT,subst_sndT,quo,rem,subst_ap2]

theorem basis_columns_at (F : PTm 2) (p i : PTm n)
    (sel : Γ ⊢[PRAAx] inst1 w x ≐ pointBasisInput J U m D t) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] inst2 (basisColumns F w) (i*U+j) (pairT p x) ≐
      colOfMat (basisBlock F J U m D t p i j) zero (m*two) := by
  have e : Γ ⊢[PRAAx] inst2 (basisColumns F w) (i*U+j) (pairT p x) ≐
      columnAt F (i*U+j) p (inst1 w x) := by
    ipra_eval! [basisColumns,subst_columnAt,subst_inst1]
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ j) hj)
  have d := div_mod_unique_at pos (congrAdd (mul_comm i U) (.eqRefl j)) hj
  refine e.eqTrans ?_
  ipra_rw [sel] using [subst_columnAt]
  have a : Γ ⊢[PRAAx] columnAt F (i*U+j) p (pointBasisInput J U m D t) ≐
      colOfMat (basisBlock F J U m D t p (quo (i*U+j) U) (rem (i*U+j) U)) zero (m*two) := by
    ipra_eval! [columnAt,pointBasisInput,subst_colOfMat,subst_basisBlock]
  refine a.eqTrans ?_
  ipra_rw [d.andE₁,d.andE₂] using [subst_colOfMat,subst_basisBlock]

theorem basis_column_integer (F : PTm 2) (p : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (sel : Γ ⊢[PRAAx] inst1 w x ≐ pointBasisInput J U m D t)
    (hi : Γ ⊢[PRAAx] lt i U) (hj : Γ ⊢[PRAAx] lt j U) :
    Γ ⊢[PRAAx] integerRect (inst2 (basisColumns F w) (i*U+j) (pairT p x)) (m*two) one := by
  ipra_rw [basis_columns_at F p i sel hj] using [subst_integerRect]
  exact integer_column (outer_cleared _ _ _ _ _ _ _ hi hj) (Common.one_le_mul _ _ hm Common.one_le_two)

#print axioms subst_pointBasisInput
#print axioms basis_columns_at
#print axioms basis_column_integer

end LeanProofs.IPRA.Analysis.RationalQuadratic
