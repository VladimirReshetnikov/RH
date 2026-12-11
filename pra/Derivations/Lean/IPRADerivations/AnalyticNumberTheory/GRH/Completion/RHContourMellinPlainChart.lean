import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRightAtomBound
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinStrictRight

/-! Pointwise exponent and inverse data for the unweighted Mellin term. -/

set_option autoImplicit false
set_option maxHeartbeats 975000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinPlainChart

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (bounded_add bounded_mono)
open DecayGridPoint (point_bounded re_point shifted_separated translation_bounded)
open FarRightPrincipalChart (negative_reciprocal shifted_value)
open GaussianEulerExponentCompactBounds (source)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (actual_inverse inverse)
open GaussianRationalLowerBounds (inverse_bound reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded qnegative qsub)
open GaussianRationalReciprocal (bound_congr bounded_negative qone reciprocal reciprocal_canonical)
open MellinBridgePower (mellinPoint)
open PrimeRemainderMellinStrictRight (gap)
open RetainedHorizontalContourGeometry (point)
open RHContourRightAtomBound (shifted_point_lower_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem fixed_gap (a b j : PTm n) (left : Γ ⊢[PRAAx] le (two*b) a) :
    Γ ⊢[PRAAx] gap (mellinPoint a b j (b*one) b) (b*b) one := by
  apply zle_of_toZ (b*monus a (two*b))
  rw [ZT.toZ_mul,ZT.toZ_add,ZT.toZ_neg,re_point]
  have ea := natEq (eq_add_of_le left)
  simp only [ZT.toZ_ofNat,Q.mk_mul,map_mul] at ea ⊢
  rw [ea]
  ipra_simps
  ring

theorem shifted_source (a b j : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (right : Γ ⊢[PRAAx] le a (num 3*b)) (vert : Γ ⊢[PRAAx] le j (two*b)) :
    let B := b*b
    let z := mellinPoint a b j (b*one) b
    Γ ⊢[PRAAx] source (shifted (shifted z B) B) (num 8) B one := by
  intro B z
  have hB := Common.one_le_mul b b hb hb
  have raw := bounded_add (bounded_add (point_bounded (Γ := Γ) a b j one) (translation_bounded B))
    (translation_bounded B)
  refine .andI hB (.andI (le_refl _) (bounded_mono raw ?_))
  dsimp only [B]
  ipra_le (𝔞 b)*sl right + (𝔞 b)*sl vert

theorem inverse_at_vertex (a b j : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (left : Γ ⊢[PRAAx] le (two*b) a) :
    let B := b*b
    let z := shifted (mellinPoint a b j (b*one) b) B
    let s := point a b j (b*one)
    Γ ⊢[PRAAx] bounded (inverse z B) one one ⋏
      qnegative (inverse z B) ≐ reciprocal (qsub s qone) := by
  intro B z s
  have ha : Γ ⊢[PRAAx] lt b a := by ipra_le sl left + sl hb
  have hS := shifted_point_lower_one a b j (b*one) hb left
  have read := negative_reciprocal _ _ (shifted_value a b j one hb)
    ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
      (actual_inverse z B (shifted_separated a b j one hb ha)))
    (reciprocal_identity_of_lower _ one one (le_refl _) (le_refl _) hS)
  have invNorm := inverse_bound _ one one (le_refl _) (le_refl _) hS
  have equal := (GaussianInverseBinomialRows.negative_congr read).eqTrans
    (GaussianDeterminantSignTransport.negative_involution _ (reciprocal_canonical _))
  exact .andI (bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (bounded_negative _ _ _ (le_refl _) invNorm)) equal

#print axioms fixed_gap
#print axioms shifted_source
#print axioms inverse_at_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourMellinPlainChart
