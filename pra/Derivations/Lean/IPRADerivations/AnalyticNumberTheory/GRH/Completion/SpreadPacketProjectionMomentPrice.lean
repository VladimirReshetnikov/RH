import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionTailEntries
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectedOrbitUnfolding

/-! A scalar allowance for a weighted rectangular second moment. Normalize by the actual number of entries times the multiplier. Zero-area rectangles and zero multipliers cause no division obligations. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul subst_naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianPositiveRealArithmetic (positive positive_congr positive_multiply positive_natural)
open SpreadGramError (sub_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem erase (t a : PTm n) :
    Γ ⊢[PRAAx] qmul t (qmul (naturalPoint one) a) ≐ qmul t a := by
  unfold naturalPoint
  ipra_gauss_eq

theorem scalar_price (T w : PTm n) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint w) (qmul (naturalPoint T) (allowance T w))) := by
  have e : Γ ⊢[PRAAx] naturalPoint (one*w) ≐ naturalPoint w := by
    ipra_rw [one_mul] using [subst_naturalPoint]
  exact positive_congr (sub_congr e (erase _ _)) (allowance_total T w one)

private theorem regroup (a b c x : PTm n) :
    Γ ⊢[PRAAx] qmul a (qmul b (qmul c x)) ≐ qmul (qmul a (qmul b c)) x := by ipra_gauss_eq

theorem rectangle_price (k M N w : PTm n) :
    let a := allowance (k*(M*N)) w
    Γ ⊢[PRAAx] positive (qsub (naturalPoint w)
      (qmul (naturalPoint k) (qmul (naturalPoint M) (qmul (naturalPoint N) a)))) := by
  intro a
  have u := (qmul_congr (.eqRefl (naturalPoint k)) (natural_point_mul (Γ := Γ) M N)).eqTrans
    (natural_point_mul k (M*N))
  exact positive_congr (sub_congr (.eqRefl _)
    ((regroup _ _ _ _).eqTrans (qmul_congr u (.eqRefl a))).eqSymm) (scalar_price _ _)

theorem weighted (k x y : PTm n) (e : Γ ⊢[PRAAx] positive (qsub x y)) :
    Γ ⊢[PRAAx] positive (qsub (qmul (naturalPoint k) x) (qmul (naturalPoint k) y)) :=
  positive_congr (by ipra_gauss_eq) (positive_multiply _ _ (positive_natural k) e)

#print axioms scalar_price
#print axioms rectangle_price
#print axioms weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
