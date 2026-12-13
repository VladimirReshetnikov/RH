import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairMirror

/-! Transport the scalar conjugacy error through each support sum
and then the group sum. Use the same explicit product error and
projection rate as in the primal sampling estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_congr subst_point point_mul)
open GaussianRationalConjugationFiniteOperations (pointBody point_sum point_body_at)
open GaussianScalarColumnSelection (cell_congr)
open TerminalGeneratorProjection (approx subst_approx subst_target error transport multiply accumulate)
open TerminalThetaPolynomial (response support group)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalGeneratorTranslate (at_body)
open TerminalGeneratorCoordinate (projected rate term_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (W D U N G X m i E B R : PTm n)

theorem mirror_sum (t j : PTm n) (p : Γ ⊢[PRAAx] pairedPool W D m i E B R)
    (hR : Γ ⊢[PRAAx] le one R) (ht : Γ ⊢[PRAAx] lt t G) (hj : Γ ⊢[PRAAx] lt j N) :
    let sum := fun Z => TerminalGeneratorTranslate.sum Z m i t j X
    Γ ⊢[PRAAx] approx (point (sum (shadow W D U N G X))) (sum (selected W U N G X))
      (X*error E E B B) (X*(B*B)) R := by
  dsimp only [TerminalGeneratorTranslate.sum]
  refine transport (point_sum _ _ _) (.eqRefl _) ?_
  refine accumulate _ _ _ _ _ _ _ _ hR ?_
  ipra_enter [hx] with [p,hR,ht,hj] using [subst_pairedPool,subst_approx,subst_shadow,subst_selected,
    TerminalGeneratorTranslate.subst_data,TerminalGeneratorProjection.subst_error]
  ipra_scope x sh Δ shifting [W,D,U,N,G,X,m,i,t,j]
  rw [point_body_at]
  exact transport ((point_congr (at_body _ _ _ _ _ _)).eqTrans (point_mul _ _)) (at_body _ _ _ _ _ _)
    (multiply hR (mirror_response W' D' U' N' G' X' m' i' _ _ _ t' x j' p ht hx hj)
      (mirror_support W' D' U' N' G' X' m' i' _ _ _ x p hx))

theorem mirror_projection (j : PTm n) (p : Γ ⊢[PRAAx] pairedPool W D m i E B R)
    (hR : Γ ⊢[PRAAx] le one R) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] approx (point (projected (shadow W D U N G X) m i j G X))
      (projected (selected W U N G X) m i j G X) (rate E B G X) (G*((X*(B*B))*B)) R := by
  unfold projected rate
  refine transport (point_sum _ _ _) (.eqRefl _) ?_
  refine accumulate _ _ _ _ _ _ _ _ hR ?_
  ipra_enter [ht] with [p,hR,hj] using [subst_pairedPool,subst_approx,subst_shadow,subst_selected,
    TerminalGeneratorCoordinate.subst_data,TerminalGeneratorProjection.subst_error]
  ipra_scope t sh Δ shifting [W,D,U,N,G,X,m,i,j]
  rw [point_body_at]
  exact transport ((point_congr (term_at _ _ _ _ _ _)).eqTrans (point_mul _ _)) (term_at _ _ _ _ _ _)
    (multiply hR (mirror_sum W' D' U' N' G' X' m' i' _ _ _ t j' p hR ht hj)
      (mirror_group W' D' U' N' G' X' m' i' _ _ _ t p ht))

#print axioms mirror_sum
#print axioms mirror_projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
