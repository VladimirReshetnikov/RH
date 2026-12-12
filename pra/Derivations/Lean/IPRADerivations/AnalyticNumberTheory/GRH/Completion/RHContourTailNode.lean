import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTailMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WindowBridgeSum
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PositivityFreeDensityPoint

/-! A live near-power estimate implies positivity of the same signed
coefficient used by the complex polynomial. The stored centre only
has to approximate the one in the polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTailNode

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CenteredGeometricPrimeModelGuard (totient_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive positive_add positive_congr positive_multiply)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (qsub distanceBounded)
open GaussianRationalSyntheticDivision (qsub_congr qadd_congr qmul_congr)
open GaussianRationalReciprocal (reciprocal)
open PositivityFreeDensityPoint (dyadic_density_positive)
open PrimeRemainderDyadicLaplaceLogNode (logPoint)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen density nearAt sourceReady)
open PrimeRemainderPositiveLaplaceBarrier (barrier)
open PrimeRemainderPositiveLaplaceBarrierAgreement (barrierClock)
open PrimeRemainderPositiveLaplaceExponentialRepresentative (sample)
open RHContourMellinWindow (weight logNode)
open RHContourTailMargin (tailCoefficient slack positive_slack)
open RationalGaussianEmbedding (axis axis_add axis_negative)
open SignedGammaWindowSelection.Grid (scalarAt)
open WindowBridgeNode (node_bridge windowShare prefixShare centreShare barrierShare logShare)
open WindowBridgeSum (prefix_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def centre (P N F : PTm n) := qsub (radiusPoint P F) (radiusPoint N F)

private theorem cancel (w u v d : PTm n) (hd : Γ ⊢[PRAAx] GaussianRationalHorner.canonical d)
    (e : Γ ⊢[PRAAx] qadd (qadd w u) v ≐ qadd d v) :
    Γ ⊢[PRAAx] qadd w u ≐ d := by
  have a : Γ ⊢[PRAAx] qadd w u ≐ qsub (qadd (qadd w u) v) v := by clear e; ipra_gauss_eq
  exact a.eqTrans ((qsub_congr e (.eqRefl _)).eqTrans
    (by clear e a; ipra_gauss_eq with [hd]))

private theorem balance (a b c : PTm n) :
    Γ ⊢[PRAAx] qsub a b ≐ qadd c (qsub a (qadd c b)) := by
  ipra_gauss_eq

private theorem distribute (b a d : PTm n) :
    Γ ⊢[PRAAx] qsub (qmul b a) (qmul b d) ≐ qmul b (qsub a d) := by
  ipra_gauss_eq

private theorem rearrange (b t L κ B c w u v : PTm n)
    (e : Γ ⊢[PRAAx] qadd (qadd w u) v ≐ qadd (qmul b (qadd B (qadd L c))) v) :
    Γ ⊢[PRAAx] qsub (qmul b (qadd (qadd t L) κ)) u ≐
      qadd w (qmul b (qadd (qsub t B) (qsub κ c))) := by
  have reduced := cancel _ _ _ _ (GaussianRationalHorner.qmul_canonical _ _) e
  refine (balance _ u w).eqTrans (qadd_congr (.eqRefl _) ?_)
  refine (qsub_congr (.eqRefl _) reduced).eqTrans ((distribute _ _ _).eqTrans (qmul_congr (.eqRefl _) ?_))
  clear e reduced
  ipra_gauss_eq

private theorem split (b h F D P N R L t κ w u : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hh : Γ ⊢[PRAAx] le one h)
    (hF : Γ ⊢[PRAAx] le one F) (hD : Γ ⊢[PRAAx] le one D)
    (live : Γ ⊢[PRAAx] qadd (qadd w u) (radiusPoint N (b*F)) ≐
      qadd (radiusPoint R (b*D)) (radiusPoint (L+h*P) (b*h*F))) :
    Γ ⊢[PRAAx] qsub (qmul (radiusPoint one b)
      (qadd (qadd (qmul tailCoefficient t) (qmul (radiusPoint one h) (radiusPoint L F))) κ)) u ≐
      qadd w (qmul (radiusPoint one b) (slack t (radiusPoint R D) κ (centre P N F))) := by
  have e : Γ ⊢[PRAAx] qadd (radiusPoint R (b*D)) (radiusPoint (L+h*P) (b*h*F)) ≐
      qadd (qmul (radiusPoint one b) (qadd (radiusPoint R D)
        (qadd (qmul (radiusPoint one h) (radiusPoint L F)) (centre P N F)))) (radiusPoint N (b*F)) := by
    ipra_gauss_eq with [hb,hh,hF,hD] using [centre,radiusPoint,radiusNumerator]
  exact rearrange _ (qmul tailCoefficient t) _ κ _ _ w u _ (live.eqTrans e)

variable (g : Grid)

def stored (x : PTm n) := centre (scalarAt g.centerPos x) (scalarAt g.centerNeg x)
  (fact (scalarAt g.source.horizon x))

theorem at_node (i x p C E κ f T r : PTm n)
    (hs : Γ ⊢[PRAAx] sourceReady g x) (hn : Γ ⊢[PRAAx] nearAt g i x)
    (hf : Γ ⊢[PRAAx] reciprocal f ≐ radiusPoint one (phi (scalarAt g.source.modulus x)))
    (hj : Γ ⊢[PRAAx] monus E C ≐ scalarAt g.nearOrder x)
    (hw : Γ ⊢[PRAAx] E ≐ succ (scalarAt g.nearOrder x+succ (scalarAt g.nearOrder x)))
    (hT : Γ ⊢[PRAAx] le one T) (ha : Γ ⊢[PRAAx] le (nodeNum g i x) (nodeDen g x*T))
    (hu : Γ ⊢[PRAAx] le (barrierClock (scalarAt g.nearOrder x+succ (scalarAt g.nearOrder x)) r)
      (scalarAt g.barrierClock x))
    (hp : Γ ⊢[PRAAx] le r p) (hr : Γ ⊢[PRAAx] le (num 11*T) (two*unit r))
    (hκ : Γ ⊢[PRAAx] axis κ) (hc : Γ ⊢[PRAAx] distanceBounded κ (stored g x) one (unit r)) :
    Γ ⊢[PRAAx] positive (weight g i x p C E tailCoefficient κ f) := by
  let b := nodeDen g x
  let a := nodeNum g i x
  let j := scalarAt g.nearOrder x
  let u := scalarAt g.barrierClock x
  let w := succ (j+succ j)
  have hb : Γ ⊢[PRAAx] le one b := unit_positive _
  have hab : Γ ⊢[PRAAx] le b a := le_add_right _ _
  have hq := hs.andE₂.andE₁
  have hF := GammaEulerMesh.factorial_positive (Γ := Γ) (scalarAt g.source.horizon x)
  have hD := unit_positive (Γ := Γ) u
  have h₀ : Γ ⊢[PRAAx] axis (stored g x) := axis_add _ _ (actual_positive_fraction _ _ hF).andE₁
    (axis_negative _ (actual_positive_fraction _ _ hF).andE₁)
  have pos := positive_slack a b j u p r T κ (stored g x) hab hb hT ha hu hp hr hκ h₀ hc
  have win : Γ ⊢[PRAAx] positive (windowShare g i x) :=
    positive_multiply _ _ (dyadic_density_positive g.source a _ j w x _ _ _ hab hq hD).andE₁
      (actual_positive_fraction _ _ (le_trans hb hab))
  have eq := split b _ _ _ _ _ _ _ (sample p a b j w) κ (windowShare g i x) (prefixShare g i x)
    hb (totient_positive _ hq) hF hD (node_bridge g i x hs hn)
  simp only [weight,prefix_body_at]
  ipra_rw [hf,hj,hw]
  exact positive_congr eq.eqSymm (positive_add _ _ win
    (positive_multiply _ _ (actual_positive_fraction one b hb) pos))

#print axioms at_node

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTailNode
