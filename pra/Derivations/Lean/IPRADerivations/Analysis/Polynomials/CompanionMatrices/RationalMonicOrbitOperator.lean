import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicTraceColumns
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicActionDot

/-! # Shifting the whole multiplication matrix

The table of consecutive powers uses descending coefficients. Reversing
both axes gives the matrix of multiplication by X^s in the ascending
power basis. Its product with the action of G is the action of X^s G
for every s, even when s exceeds the dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMonicTrace

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianMonicCompanionAction (column column_lookup multiplication_matrix_cell)
open GaussianMonicOrbitCoordinates (literal_stage_coordinates weighted_restart)
open GaussianMonicShiftedOrbit (weighted_cell subst_column)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape values subst_values values_congr)
open GaussianPolynomialMultiplicationMatrix (stage stageF subst_stage slot subst_slot slot_range slot_complement)
open GaussianRationalFiberVandermonde (table table_lookup subst_table)
open GaussianRationalFiniteSumReversal (reverseBody reverse_body_at sum_reverse)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData subst_scalarData scalar_body_at)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarColumnSelection (cell_congr)
open RationalBivariateGaussianEmbedding (embedded_row_shape)
open RationalGaussianEmbedding (embed scalarZero subst_embed subst_scalarZero)
open RationalMonicAction (action subst_action actionOrbit subst_actionOrbit)
open RationalMonicVandermondeResidual (coefficientRows subst_coefficientRows)
open RationalSquareComposition (mul same sameRow subst_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def operatorBody : PTm 3 :=
  cell (fstT (var 2)) (slot (sndT (var 2)) (var 0)) (slot (sndT (var 2)) (var 1))

def orbitOperator (F m t : PTm n) :=
  table operatorBody m m (pairT (actionOrbit F m t) m)

ipra_subst orbitOperator [subst_table,subst_pairT,subst_actionOrbit]

theorem operator_cell (F m t r k : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hk : Γ ⊢[PRAAx] lt k m) :
    Γ ⊢[PRAAx] cell (orbitOperator F m t) r k ≐
      cell (actionOrbit F m t) (slot m r) (slot m k) := by
  refine (table_lookup operatorBody m m (pairT (actionOrbit F m t) m) r k hr hk).eqTrans ?_
  ipra_eval [operatorBody,subst_cell,subst_slot]

private theorem operator_dot (F G m t r j : PTm n)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
    let V := values (stage (coefficientRows F m) (coefficientRows G m) m zero zero j) m (embed scalarZero)
    Γ ⊢[PRAAx] cell (mul (orbitOperator F m t) (action F G m) m) r j ≐
      scalarDot (actionOrbit F m t) (column V m) m (slot m r) zero := by
  intro V
  let S := scalarData (orbitOperator F m t) (action F G m) r j
  refine (right_map_cell _ _ _ _ _ _ _ hr hj).eqTrans ((sum_reverse scalarBody m S).eqSymm.eqTrans ?_)
  unfold scalarDot
  dsimp only [S,V]
  ipra_qsum_congr [hk] with [hr,hj] using [GaussianRationalFiniteSumReversal.data,
    subst_scalarData,subst_orbitOperator,subst_action,subst_actionOrbit,subst_column,
    subst_values,subst_stage,subst_coefficientRows,subst_embed,subst_scalarZero,subst_slot]
  ipra_scope k sh Δ
  have ix := slot_range _ k hk
  have e := slot_complement _ k hk
  have a := (operator_cell (sh F) _ (sh t) _ _ hr ix).eqTrans
    (cell_congr (.eqRefl _) (.eqRefl _) e)
  have b := (multiplication_matrix_cell (coefficientRows (sh F) (sh m))
    (coefficientRows (sh G) (sh m)) (sh m) zero zero (embed scalarZero) _ _ ix hj).eqTrans
    ((entry_congr (.eqRefl _) e).eqTrans (column_lookup _ _ k hk).eqSymm)
  exact (reverse_body_at scalarBody k _ _).eqTrans
    ((scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr a b).eqTrans (scalar_body_at _ _ _ _ k).eqSymm))

theorem operator_shift (F G m t r j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (mul (orbitOperator F m t) (action F G m) m) r j ≐
      cell (atPower F G m t) r j := by
  let A := coefficientRows F m
  let B := coefficientRows G m
  let x := embed (scalarZero : PTm n)
  have ha := embedded_row_shape (Γ := Γ) F m zero
  have hb := embedded_row_shape (Γ := Γ) G m zero
  have s := slot_range m r hr
  refine (operator_dot F G m t r j hr hj).eqTrans ?_
  refine (weighted_cell A m zero x m t _ _ s).eqSymm.eqTrans ?_
  refine (weighted_restart A B m zero zero x j t _ hm ha hb s).eqTrans ?_
  refine (literal_stage_coordinates A B m zero zero x (j+t) _ hm ha hb s).eqSymm.eqTrans ?_
  refine .eqTrans ?_ (power_cell F G m t r j hm hF hG hr hj).eqSymm
  exact entry_congr (values_congr (congrAp2 stageF (add_comm j t) (.eqRefl _)) (.eqRefl _) (.eqRefl _))
    (.eqRefl _)

theorem shift_action (F G m t : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero) :
    Γ ⊢[PRAAx] same (mul (orbitOperator F m t) (action F G m) m) (atPower F G m t) m := by
  unfold same sameRow
  ipra_enter [hr,hj] with [hm,hF,hG] using
    [subst_mul,subst_orbitOperator,subst_action,subst_atPower,subst_rowShape]
  ipra_scope [r,j] sh Δ
  exact operator_shift _ _ _ (sh t) r j hm hF hG hr hj

#print axioms operator_cell
#print axioms operator_shift
#print axioms shift_action

end LeanProofs.IPRA.Analysis.GaussianMonicTrace
