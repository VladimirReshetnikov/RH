import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectionSaving

/-! Two commuting level projections. Bound the cost of discarding
their joint complement by the sum of the separate costs. No basis
of either intermediate image is required. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (qsub)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianPositiveRealArithmetic (positive positive_congr)
open SpreadMatrixTrace (same chain pre post flip assoc star reverse_product)
open SpreadOrthogonalProjector (gram)
open SpreadMatrixCompression (energy energy_eq column_star)
open SpreadProjectionPairing (orthogonal)
open SpreadInducedAction (commutes coisometry projection)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem distribute (y p q x : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub y p) (qsub q x) ≐ qsub (qadd (qsub y p) (qsub y q)) (qsub y x) := by
  ipra_gauss_eq

theorem removed_contraction (P Q Y M d : PTm n)
    (hq : Γ ⊢[PRAAx] orthogonal Q M) (hc : Γ ⊢[PRAAx] commutes P Q M) :
    Γ ⊢[PRAAx] positive (qsub (energy (removed P Y M d) M d)
      (energy (removed P (rightMap Q Y M M d) M d) M d)) := by
  have swap := chain (flip (assoc Q P Y M M M d))
    (chain (post Y d (flip hc)) (assoc P Q Y M M M d))
  have e := energy_eq (apply_residual Q Y _ _ M M d swap)
  exact positive_congr (sub_congr (.eqRefl _) e) (projection_saving Q (removed P Y M d) M d hq)

theorem joint_loss (P Q R Y L M d : PTm n)
    (hp : Γ ⊢[PRAAx] orthogonal P M) (hq : Γ ⊢[PRAAx] orthogonal Q M)
    (hr : Γ ⊢[PRAAx] coisometry R L M)
    (both : Γ ⊢[PRAAx] same (gram R L M) (rightMap P Q M M M) M M) :
    Γ ⊢[PRAAx] positive (qsub (qadd (energy (removed P Y M d) M d) (energy (removed Q Y M d) M d))
      (energy (lost R Y L M d) M d)) := by
  have swap := chain (reverse_product P Q M M M)
    (chain (post _ M hq.andE₁) (pre Q M hp.andE₁))
  have hc : Γ ⊢[PRAAx] commutes P Q M :=
    chain (flip both) (chain (flip (column_star R L M)) (chain (star both) swap))
  have ep := removed_energy P Y M d hp
  have eq := removed_energy Q Y M d hq
  have em := removed_energy P (rightMap Q Y M M d) M d hp
  have e := energy_eq (chain (post Y d both) (assoc P Q Y M M M d))
  have er := (removed_energy _ Y M d (projection R L M hr)).eqTrans (sub_congr (.eqRefl _) e)
  exact positive_congr ((sub_congr ep em).eqTrans
    ((distribute _ _ _ _).eqTrans (sub_congr (qadd_congr ep eq) er).eqSymm))
    (removed_contraction P Q Y M d hq hc)

#print axioms joint_loss

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadGramError
