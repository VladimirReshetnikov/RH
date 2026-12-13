import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetScale

/-! At b at least nine, the raw singleton allowance pays the squared deviation of the entire Gram matrix at scale one. This saves the full loss from rounding down the level error. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive positive_multiply positive_natural positive_congr)
open SpreadGramError (unitFraction normalized natural_order)
open SpreadPacketProjection (allowance)
open SpreadPairingCaps (fraction_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem unnormalized (k x u : PTm n) :
    Γ ⊢[PRAAx] normalized k one x u ≐ qsub (qmul (naturalPoint k) u) x := by
  unfold normalized unitFraction
  ipra_gauss_eq

private theorem reduce_fraction (B d a : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] qmul (naturalPoint d) (qmul (unitFraction B)
        (qsub (naturalPoint B) (naturalPoint a))) ≐
      qsub (naturalPoint d)
        (qmul (naturalPoint d) (qmul (naturalPoint d) (allowance (B*d) a))) := by
  unfold allowance unitFraction naturalPoint
  ipra_gauss_eq with [hb,hd]

theorem unit_payment (b d : PTm n)
    (hb : Γ ⊢[PRAAx] le (num 9) b) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint d)
        (qmul (naturalPoint d) (qmul (naturalPoint d) (tolerance b d)))) := by
  have a : Γ ⊢[PRAAx] le (num 8) b := by ipra_le! with [hb]
  have c := Common.mul_le_mul (Common.mul_le_mul (Common.mul_le_mul a a) a) a
  have p : Γ ⊢[PRAAx] le one (b*b*b*b) := le_trans (by ipra_pos) c
  exact positive_congr (reduce_fraction _ _ _ p hd)
    (positive_multiply _ _ (positive_natural d)
      (positive_multiply _ _ (fraction_positive _ p) (natural_order _ _ c)))

#print axioms unnormalized
#print axioms unit_payment

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget
