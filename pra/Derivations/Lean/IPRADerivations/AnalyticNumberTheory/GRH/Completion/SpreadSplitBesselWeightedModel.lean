import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselWeightedDiagonal

/-! Pass the diagonal comparison after summation to the
Hermitian model. The whole matrix still incurs at most one
unit of squared error at scale 32. -/

set_option autoImplicit false
set_option maxHeartbeats 235000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarColumnSelection (cell_congr)
open GaussianRationalMetric (distanceBounded subst_distanceBounded bounded subst_bounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalDistanceOrder (distance_congr)
open SpreadClassPairing (combination subst_combination coeff hermitian_at combination_at)
open SpreadGramError (centered subst_centered centered_at sub_congr)
open GaussianRationalReciprocal (bound_congr)
open SpreadPairingFlat (subst_slot)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem weighted_model_cell (U : PTm 2) (G K P p r k s d W z i j : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hw : Γ ⊢[PRAAx] le (reserve G d) W)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (diag : Γ ⊢[PRAAx] weightedDiagonal U G K P p r k s d W z) :
    let y := datum p r k s d (precision p W) z
    let A := principal U G K P z d
    let B := principal (action U) G K P y d
    Γ ⊢[PRAAx] bounded (cell (centered A B d (num 32)) i j) one d := by
  intro y A B
  have pos := le_trans (Common.one_le_succ _) hw
  have h := weighted_cell U _ _ _ _ _ _ _ _ _ _ _ _ pos hi hj diag
  have e := weighted_cell U _ _ _ _ _ _ _ _ _ _ _ _ pos hj hi diag
  have a := hermitian_at (Γ := Γ) (combination coeff U G d (pairT K P) z) d (num 16*d) i j hi hj
  have b := hermitian_at (Γ := Γ) (combination coeff (action U) G d (pairT K P) y) d (num 16*d) i j hi hj
  have eq := (centered_at (Γ := Γ) A B d (num 32) i j hi hj).eqTrans
    (qmul_congr (.eqRefl _) (sub_congr a b))
  exact bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) (orientation _ _ _ _ _ _ _ hd hw h e)

theorem weighted_change (U : PTm 2) (G K P p r k s d W z : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hw : Γ ⊢[PRAAx] le (reserve G d) W)
    (diag : Γ ⊢[PRAAx] weightedDiagonal U G K P p r k s d W z) :
    let y := datum p r k s d (precision p W) z
    Γ ⊢[PRAAx] tiny (centered (principal U G K P z d)
      (principal (action U) G K P y d) d (num 32)) d := by
  dsimp only
  unfold tiny
  ipra_enter [ht] with [hd,hw,diag] using [subst_slot,subst_principal,subst_centered,
    subst_datum,subst_precision,subst_reserve,subst_weightedDiagonal]
  have h := Common.pos_of_one_le hd
  exact weighted_model_cell U _ _ _ _ _ _ _ _ _ _ _ _ hd hw (div_mod_at (x := var 0) h).andE₂
    (Division.quo_lt_of_lt_mul h ht) diag

#print axioms weighted_change

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
