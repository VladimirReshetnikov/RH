import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPrimeClasses

/-! Only diagonal entries of the weighted operator need
comparison. The off-diagonal entries are already identical
because the normalization replaces only diagonal cells. -/

set_option autoImplicit false
set_option maxHeartbeats 225000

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

def diagonalClose (A B d a b : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift d) ⟶ distanceBounded (cell (Syn.shift A) (var 0) (var 0))
    (cell (Syn.shift B) (var 0) (var 0)) (Syn.shift a) (Syn.shift b))

ipra_subst diagonalClose [Syn.subst_shift,Syn.shift_subst]

def weightedDiagonal (U : PTm 2) (G K P p r k s d W z : PTm n) :=
  let x := pairT K P
  let y := datum p r k s d (precision p W) z
  diagonalClose (combination coeff (action U) G d x y)
    (combination coeff U G d x z) d (G*two) (d*W)

ipra_subst weightedDiagonal

theorem off_combination (U : PTm 2) (G x p r k s d q z i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) (ne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] cell (combination coeff (action U) G d x (datum p r k s d q z)) i j ≐
      cell (combination coeff U G d x z) i j := by
  refine (combination_at _ _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (combination_at _ _ _ _ _ _ _ _ hi hj).eqSymm)
  unfold SpreadGramError.inner
  ipra_qsum_congr [hg] with [hi,hj,ne] using [subst_datum]
  ipra_scope g sh Δ shifting [p,r,k,s,d,q,z]
  have e := action_at (Γ := Δ) U p' r' k' s' d' q' z' g
  exact (combo_at _ _ _ _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) ((cell_congr e (.eqRefl _) (.eqRefl _)).eqTrans
      (separate _ _ _ _ _ hi hj ne))).eqTrans (combo_at _ _ _ _ _ _ _).eqSymm)

theorem weighted_cell (U : PTm 2) (G K P p r k s d W z i j : PTm n)
    (hw : Γ ⊢[PRAAx] le one W) (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (diag : Γ ⊢[PRAAx] weightedDiagonal U G K P p r k s d W z) :
    let x := pairT K P
    let y := datum p r k s d (precision p W) z
    Γ ⊢[PRAAx] distanceBounded (cell (combination coeff (action U) G d x y) i j)
      (cell (combination coeff U G d x z) i j) (G*two) (d*W) := by
  intro x y
  ipra_cases (eq_or_ne i j) as [hit,miss] with [hw,hi,hj,diag]
  · unfold weightedDiagonal at diag
    ipra_specialize diag at i as e with [hi] using [diagonalClose,subst_distanceBounded,subst_cell]
    exact distance_congr (cell_congr (.eqRefl _) (.eqRefl _) hit)
      (cell_congr (.eqRefl _) (.eqRefl _) hit) (.eqRefl _) (.eqRefl _) e
  · exact distance_congr (off_combination U G x p r k s d (precision p W) z i j hi hj miss).eqSymm
      (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (MetricTactics.distance_refl (Common.one_le_mul _ _ (le_trans (Common.one_le_succ _) hi) hw))

#print axioms off_combination
#print axioms weighted_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
