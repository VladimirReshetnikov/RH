import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselReplacement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselReflection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselCoefficients

/-! Apply the price and both coefficient pairings at the
same precision. The resulting error is measured against the
original Hermitian model on the same projected columns. -/

set_option autoImplicit false
set_option maxHeartbeats 295000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qadd subst_qmul subst_qadd canonical)
open GaussianRationalMetric (bounded distanceBounded qsub subst_qsub subst_bounded)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add subst_positive)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalFiniteSum (sum sum_canonical)
open SpreadGramError (centered quotient centered_at sub_congr subst_centered subst_quotient)
open SpreadMatrixCompression renaming energy → massSq, subst_energy → subst_massSq
open SpreadPairingFlat (slot data body expand body_at subst_slot subst_data)
open SpreadClassMass (price add_prices pay subst_price)
open SpreadProjectionPairing (gap sum_gap subst_gap)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalReciprocal (bounded_product)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalConjugation (point_distance)
open GaussianRationalRoundedPower (distance_mul_left_one)
open SpreadClassPairing (reflect hermitian hermitian_at combination coeff)
open SpreadGramError (unitFraction)
open SpreadClassPairing (model subst_hermitian subst_combination)
open GaussianRationalReciprocal (bound_congr)
open SpreadLevelScale (coefficient Level)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst originalRow [subst_expected,Syn.subst_shift,Syn.shift_subst]

def originalDiagonal (U : PTm 2) (G p r k s d W z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    originalRow U (Syn.shift G) (Syn.shift p) (Syn.shift r) (Syn.shift k)
      (Syn.shift s) (Syn.shift d) (Syn.shift W) (Syn.shift z) (var 0))

ipra_subst originalDiagonal [Syn.subst_shift,Syn.shift_subst]

def principal (U : PTm 2) (G K P z d : PTm n) :=
  model U G d K P z (num 16*d)

ipra_subst principal [model,subst_hermitian,subst_combination]

theorem model_cell (U : PTm 2) (G K P p r k s d W z i j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hw : Γ ⊢[PRAAx] le (reserve G d) W)
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d)
    (bound : Γ ⊢[PRAAx] capped coeff G two (pairT K P))
    (diag : Γ ⊢[PRAAx] originalDiagonal U G p r k s d W z) :
    let y := datum p r k s d (precision p W) z
    let A := principal U G K P z d
    let B := principal (action U) G K P y d
    Γ ⊢[PRAAx] bounded (cell (centered A B d (num 32)) i j) one d := by
  intro y A B
  have pos := le_trans (Common.one_le_succ _) hw
  ipra_specialize diag at i as row with [hi] using [originalDiagonal,subst_originalRow]
  ipra_specialize diag at j as col with [hj] using [originalDiagonal,subst_originalRow]
  have h := combination_error coeff U _ _ _ _ _ _ _ _ _ _ _ _ hp pos hi hj bound row
  have e := combination_error coeff U _ _ _ _ _ _ _ _ _ _ _ _ hp pos hj hi bound col
  have a := hermitian_at (Γ := Γ) (combination coeff U G d (pairT K P) z) d (num 16*d) i j hi hj
  have b := hermitian_at (Γ := Γ) (combination coeff (action U) G d (pairT K P) y) d (num 16*d) i j hi hj
  have eq := (centered_at (Γ := Γ) A B d (num 32) i j hi hj).eqTrans
    (qmul_congr (.eqRefl _) (sub_congr a b))
  exact bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) (orientation _ _ _ _ _ _ _ hd hw h e)

theorem model_change (U : PTm 2) (G K P p r k s d W z : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hw : Γ ⊢[PRAAx] le (reserve G d) W)
    (bound : Γ ⊢[PRAAx] capped coeff G two (pairT K P))
    (diag : Γ ⊢[PRAAx] originalDiagonal U G p r k s d W z) :
    let y := datum p r k s d (precision p W) z
    Γ ⊢[PRAAx] tiny (centered (principal U G K P z d)
      (principal (action U) G K P y d) d (num 32)) d := by
  intro y
  unfold tiny y
  ipra_enter [ht] with [hp,hd,hw,bound,diag] using [subst_slot,subst_principal,subst_centered,
    subst_datum,subst_precision,subst_reserve,subst_capped,subst_originalDiagonal]
  have h := Common.pos_of_one_le hd
  exact model_cell U _ _ _ _ _ _ _ _ _ _ _ _ hp hd hw (div_mod_at (x := var 0) h).andE₂
    (Division.quo_lt_of_lt_mul h ht) bound diag

#print axioms model_cell
#print axioms model_change

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
