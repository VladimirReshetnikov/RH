import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionMeanEntries

/-! Divide the energy budget equally among the C(K − D) omitted rows. When all slots are retained the summed cost vanishes and no positive-denominator hypothesis is required. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul qzero)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul subst_naturalPoint natural_point_zero)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPositiveRealArithmetic (positive positive_congr positive_zero)
open SpreadGramError (unitFraction subst_unitFraction sub_congr natural_order)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def allowance (T w : PTm n) := qmul (unitFraction T) (naturalPoint w)
ipra_subst allowance

private theorem paid (T w d : PTm n) (h : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] qsub (naturalPoint (d*w)) (qmul (naturalPoint T)
      (qmul (naturalPoint d) (allowance T w))) ≐ qzero := by
  unfold allowance unitFraction naturalPoint
  ipra_gauss_eq with [h]

private theorem free (x : PTm n) :
    Γ ⊢[PRAAx] qmul (naturalPoint zero) x ≐ naturalPoint zero :=
  (qmul_congr natural_point_zero (.eqRefl _)).eqTrans
    (Prf.eqTrans (by ipra_gauss_eq) natural_point_zero.eqSymm)

theorem allowance_total (T w d : PTm n) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (d*w)) (qmul (naturalPoint T)
      (qmul (naturalPoint d) (allowance T w)))) := by
  ipra_cases (zero_or_succ T) as [z,p]
  · ipra_rw [z] using [GaussianPositiveRealArithmetic.subst_positive,subst_qsub,
      subst_qmul,subst_naturalPoint,subst_allowance]
    exact positive_congr (sub_congr (.eqRefl _) (free _).eqSymm)
      (natural_order _ _ (zero_le _))
  · exact positive_congr (paid T w d (Order.zero_lt_of_eq_succ p)).eqSymm positive_zero

private theorem group (a b c : PTm n) :
    Γ ⊢[PRAAx] qmul a (qmul b c) ≐ qmul (qmul a b) c := by ipra_gauss_eq

theorem allowance_blocks (C H w d : PTm n) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint (d*w)) (qmul (naturalPoint C)
      (qmul (naturalPoint H) (qmul (naturalPoint d) (allowance (C*H) w))))) :=
  positive_congr (sub_congr (.eqRefl _)
    ((group _ _ _).eqTrans (qmul_congr (natural_point_mul C H) (.eqRefl _))).eqSymm)
    (allowance_total (C*H) w d)

#print axioms allowance_total
#print axioms allowance_blocks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
