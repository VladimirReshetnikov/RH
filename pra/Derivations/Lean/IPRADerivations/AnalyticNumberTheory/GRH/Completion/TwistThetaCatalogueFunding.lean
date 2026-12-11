import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaDetectorFubini
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! Exact funding across the character catalogue. Each character column
uses the same candidate selector and the same detector mark. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCatalogueFunding

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_order subst_fraction)
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalFiniteFubini (rowFirst columnFirst column_sum_at)
open RationalNonnegativePowers (nat_mul_fraction)
open RationalSumConstants (constantBody sum_constant)
open TwistThetaDetectorFubini (markedEntries column_first_moment)
open TwistThetaMarkedFirstMoment (firstMoment)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A common upper bound A/B for each already-marked character fold
funds the whole catalogue when its actual length L is at most q. -/
theorem catalogue_total_le (detector : PTm 2) (scores : PTm 3) (X L q y x A B : PTm n)
    (hL : Γ ⊢[PRAAx] le L q) (hB : Γ ⊢[PRAAx] le one B)
    (columns : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶ rationalLE
      (firstMoment detector (GaussianRationalFubini.columnBody scores) (Syn.shift X) (Syn.shift y)
        (pairT (var 0) (Syn.shift x))) (fraction (Syn.shift A) (Syn.shift B)))) :
    Γ ⊢[PRAAx] rationalLE (rowFirst (markedEntries detector scores) X L (pairT y x)) (fraction (q*A) B) := by
  let M := markedEntries detector scores
  let c := fraction A B
  have bound : Γ ⊢[PRAAx] rationalLE (columnFirst M X L (pairT y x)) (RationalFiniteSum.sum constantBody L c) := by
    unfold columnFirst
    ipra_qsum_congr [hi] using [c, subst_fraction, subst_pairT]
    let Δ := lt (var 0) (Syn.shift L) :: Γ.map Fm.shift
    let X' := Syn.shift X
    let Y := Syn.shift y
    let x' := Syn.shift x
    have read := (column_sum_at (Γ := Δ) M (var 0) X' (pairT Y x')).eqTrans
      (column_first_moment detector scores (var 0) X' Y x')
    have paid := Prf.impE columns.allOpen.wk hi
    simpa only [RationalFiniteSum.term, constantBody, inst2, Syn.subst_var, Matrix.cons_val_one,
      Matrix.cons_val_zero, Syn.shift, Δ, X', Y, x'] using
      rationalLE_congr read.eqSymm (.eqRefl _) paid
  have full := RationalFiniteFubini.fubini (Γ := Γ) M X L (pairT y x)
  have constant := (sum_constant L c (RationalNormalForm.normalize_well_formed _ _ hB)).eqTrans
    ((multiply_commutative _ _).eqTrans (nat_mul_fraction hB (.eqRefl (L*A))))
  have pay : Γ ⊢[PRAAx] rationalLE (fraction (L*A) B) (fraction (q*A) B) :=
    fraction_order _ _ _ _ hB hB (le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_right B (mul_le_mul_right A hL)))
  exact transitive (rationalLE_congr full.eqSymm constant bound) pay

#print axioms catalogue_total_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCatalogueFunding
