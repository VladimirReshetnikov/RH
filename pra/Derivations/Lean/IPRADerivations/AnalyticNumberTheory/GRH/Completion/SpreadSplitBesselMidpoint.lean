import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadCenteredTable
import IPRADerivations.Analysis.LinearAlgebra.Gram.Frobenius.GaussianFrobeniusBound

/-! The normalized error across two equal steps is the
midpoint of the two normalized errors. Compare squared norms
by expanding the square of the distance to this midpoint. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd canonical qmul_canonical)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive positive_congr positive_add)
open GaussianRationalConjugation (point_congr point_sub point_add)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qsub_congr)
open SpreadGramError (quotient unitFraction)
open SpreadProjectionPairing (gap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem mean_value (t x y z : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    Γ ⊢[PRAAx] qadd (quotient t x y) (quotient t y z) ≐
      qadd (quotient (t+t) x z) (quotient (t+t) x z) := by
  have ht2 := le_trans ht (le_add_right _ t)
  unfold quotient unitFraction
  ipra_gauss_eq with [ht,ht2]

private theorem expand_square (a c : PTm n) :
    let b := qsub (qadd c c) a
    let u := square (qsub a c)
    Γ ⊢[PRAAx] qadd u u ≐ gap (square a) (square c) (square c) (square b) := by
  intro b u
  have f := qmul_congr (point_sub (Γ := Γ) a c) (.eqRefl (qsub a c))
  have h := (point_sub (Γ := Γ) (qadd c c) a).eqTrans (qsub_congr (point_add c c) (.eqRefl _))
  have g := qmul_congr h (.eqRefl b)
  refine (qadd_congr f f).eqTrans (Prf.eqTrans ?_
    (qsub_congr (qadd_congr (.eqRefl _) g.eqSymm) (.eqRefl _)))
  unfold b square
  ipra_gauss_eq

theorem midpoint (a b c : PTm n) (hb : Γ ⊢[PRAAx] canonical b)
    (e : Γ ⊢[PRAAx] qadd a b ≐ qadd c c) :
    Γ ⊢[PRAAx] positive (gap (square a) (square c) (square c) (square b)) := by
  have id := (qsub_congr e.eqSymm (.eqRefl a)).eqTrans
    (GaussianRationalSyntheticDivision.qadd_sub_cancel a b hb)
  have h := square_positive (Γ := Γ) (qsub a c)
  have p := positive_congr (expand_square a c) (positive_add _ _ h h)
  have copy := qmul_congr (point_congr id) id
  exact positive_congr (qsub_congr (qadd_congr (.eqRefl _) copy) (.eqRefl _)) p

theorem midpoint_quotient (t x y z : PTm n) (ht : Γ ⊢[PRAAx] le one t) :
    let c := square (quotient (t+t) x z)
    Γ ⊢[PRAAx] positive (gap (square (quotient t x y)) c c (square (quotient t y z))) :=
  midpoint _ _ _ (qmul_canonical _ _) (mean_value _ _ _ _ ht)

#print axioms mean_value
#print axioms midpoint
#print axioms midpoint_quotient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
