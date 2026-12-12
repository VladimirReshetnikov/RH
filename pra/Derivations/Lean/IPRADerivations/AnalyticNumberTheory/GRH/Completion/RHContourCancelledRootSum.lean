import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ZeroFreeModelWeights
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameReciprocal
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics

/-! Express a root sum minus its value at a fixed anchor as an exact
linear factor times a weighted pole sum. The factorized sum also
defines the value at the anchor. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCancelledRootSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianNameReciprocal (inverse_difference)
open GaussianRationalHorner (qmul)
open GaussianRationalLowerBounds (lower norm_positive)
open GaussianRationalMetric (qsub)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalRootLogDerivative (rootBody rootSum term_at)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open PoleSumAlgebra (poleSum pole_term_at)
open TubeMarksNodes (factorsApart factor_at)
open WeightedContourTables (chartOne)
open ZeroFreeModelAlgebra (reduced_at reducedWeight)
open ZeroFreeModelWeights (reducedList reduced_list_from)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reciprocal_row_difference (r c z e F : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (hc : Γ ⊢[PRAAx] lower (qsub c r) e F) (hz : Γ ⊢[PRAAx] lower (qsub z r) e F) :
    Γ ⊢[PRAAx] qsub (reciprocal (qsub z r)) (reciprocal (qsub c r)) ≐
      qmul (qsub c z) (qmul (reciprocal (qsub c r)) (reciprocal (qsub z r))) := by
  have a := norm_positive (qsub z r) e F he hF hz
  have b := norm_positive (qsub c r) e F he hF hc
  have row := inverse_difference (qsub z r) (qsub c r) a b
  exact row.eqTrans (by ipra_gauss_eq)

/-- Multiplying a reduced pole sum by the difference from its anchor
recovers the difference of the original root sums. The equality holds
at the anchor itself. -/
theorem reduced_root_difference (R a r0 z e F : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (hc : Γ ⊢[PRAAx] factorsApart R (chartOne r0) e F) (hz : Γ ⊢[PRAAx] factorsApart R z e F) :
    Γ ⊢[PRAAx] qmul (qsub (chartOne r0) z) (poleSum R (reducedList a r0 R) (length R) z) ≐
      qmul a (qsub (rootSum R (length R) z) (rootSum R (length R) (chartOne r0))) := by
  unfold rootSum poleSum
  ipra_qsum_congr [hi] with [he,hF,hc,hz]
  ipra_scope i sh Δ shifting [R,a,r0,z,e,F]
  let c := chartOne r0'
  let r := entry R' i
  let W := reducedList a' r0' R'
  have atZ := factor_at R' z' e' F' i hz hi
  have atC := factor_at R' c e' F' i hc hi
  have readC := term_at (Γ := Δ) R' c i
  have readZ := term_at (Γ := Δ) R' z' i
  have readWeight := reduced_at W R' a' r0' (length R') i (reduced_list_from a' r0' R') hi
  have readW := (pole_term_at R' W z' i).eqTrans (qmul_congr readWeight (.eqRefl _))
  refine (qmul_congr (.eqRefl _) readW).eqTrans ?_
  let u := reciprocal (qsub c r)
  let v := reciprocal (qsub z' r)
  have regroup : Δ ⊢[PRAAx] qmul (qsub c z') (qmul (reducedWeight a' r0' r) v) ≐
      qmul a' (qmul (qsub c z') (qmul u v)) := by
    change Δ ⊢[PRAAx] qmul (qsub c z') (qmul (qmul a' u) v) ≐ qmul a' (qmul (qsub c z') (qmul u v))
    ipra_gauss_eq
  exact regroup.eqTrans
    (qmul_congr (.eqRefl _) ((reciprocal_row_difference r c z' e' F' he hF atC atZ).eqSymm.eqTrans
      (qsub_congr readZ readC).eqSymm))

#print axioms reduced_root_difference

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCancelledRootSum
