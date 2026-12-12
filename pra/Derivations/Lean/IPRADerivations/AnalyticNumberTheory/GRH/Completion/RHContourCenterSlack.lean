import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourAnchorCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTailCentre

/-! One-sided comparison of two independently rounded centres. The
upward shift covers the early anchor error, so the cutoff accuracy
only has to pay for the fresh observation and the two roundings. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCenterSlack

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCoordinateRadius (coordinates)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianExponentialReference (dyadic_weaken)
open GaussianGammaRealValues (projection projection_distance)
open GaussianNonnegativePowerUpper (radius_real_represents)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_symmetric)
open GaussianRationalHorner (ofGaussian_represents positive_product scalar_congr qadd_canonical)
open GaussianRationalMetric (distanceBounded comparison_of_cleared)
open GaussianSignedObservationGrid (rounded realPoint)
open GaussianSignedObservationReadback (rounded_distance)
open PrimeRemainderCenterCofinality (centerClock)
open PrimeRemainderCenterName (source)
open PrimeRemainderCenterObservation (center)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderZerothProjection (projection_readback)
open RationalArgmin (rationalLE rationalLE_congr denominator_positive)
open RationalGaussianEmbedding (axis canonical_axis_roundtrip)
open RationalGaussianRealPart (real_add)
open RationalSupMetric (denominatorOf)
open RationalValueBounds (crossLeft upper upper_of_radius upper_triangle_same upper_mono_one upper_order_right)
open RHContourAnchorPayment (padding)
open RHContourInitialStages (stage)
open RHContourRealAnchor (value)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private theorem clear (c d u v w z F G B : PTm n)
    (hc : Γ ⊢[PRAAx] RationalArithmetic.represents c (ZT.mk v u) F)
    (hd : Γ ⊢[PRAAx] RationalArithmetic.represents d (ZT.mk z w) G)
    (h : Γ ⊢[PRAAx] upper c d one B) :
    Γ ⊢[PRAAx] le (B*(F*w+G*v)) (B*(G*u+F*z)+F*G) := by
  have ec := ZT.toZ_eq hc
  have ed := ZT.toZ_eq hd
  have cmp := natEq (eq_add_of_le h)
  apply Common.mul_cancel_le (positive_product _ _ (denominator_positive c) (denominator_positive d))
  refine le_of_eq_add (d := F*G*monus (B*crossLeft d c+one*denominatorOf c*denominatorOf d)
    (B*crossLeft c d)) ?_
  apply deriveNat
  simp only [ZT.toZ_mul,ZT.toZ_ofNat] at ec ed
  simp only [ZT.toZ] at ec ed
  unfold crossLeft at cmp ⊢
  ipra_simps
  linear_combination 𝔞(B)*𝔞(F)*𝔞(denominatorOf c)*ed - 𝔞(B)*𝔞(G)*𝔞(denominatorOf d)*ec +
    𝔞(F)*𝔞(G)*cmp

private theorem represented (a : ZT n) (F : PTm n) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] RationalArithmetic.represents (fstT (realPoint a F)) a F :=
  scalar_congr (.eqRefl _) (by
    apply ZT.derive
    simp only [ComplexLogarithmRemainder.eval_re_code]) (.eqRefl _)
    (ofGaussian_represents (ComplexLogarithmRemainder.code a (ZT.ofNat zero)) F hF).andE₁

theorem upward (a z m : PTm n)
    (near : Γ ⊢[PRAAx] distanceBounded a z one (unit (m+num 5))) :
    Γ ⊢[PRAAx] rationalLE (fstT (projection z)) (fstT (RHContourUpperAnchor.upper a m)) := by
  let b := unit (succ m)
  have hb := unit_positive (Γ := Γ) (succ m)
  have move := projection_distance z a one b hb
    (distance_symmetric _ _ _ _ hb (dyadic_weaken _ _ _ _ _ (by ipra_le!) near))
  have upper := upper_of_radius _ _ _ _ (coordinates _ _ _ _ hb move).andE₁
  have order := RationalConvexEndpointBudget.order_of_upper _ _ _ _ hb upper
  have hfrac : Γ ⊢[PRAAx] rationalLE (fraction one b) (fstT (radiusPoint one b)) :=
    comparison_of_cleared _ _ _ _ _ _ hb hb (fraction_represents _ _ hb)
      (radius_real_represents _ _ hb) (by ipra_le!)
  exact rationalLE_congr (.eqRefl _) (real_add _ _).eqSymm
    (RationalArgmin.transitive order (GaussianRationalSyntheticBounds.add_monotone _ _ _ _
      (RationalArgmin.reflexive _) hfrac))

private theorem rounding (a F D : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (hf : Γ ⊢[PRAAx] le D F) :
    Γ ⊢[PRAAx] distanceBounded (realPoint (rounded a F) F) (projection a) one D :=
  distance_congr (.eqRefl _) (projection_readback a).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_radius_mono_den hd hf (rounded_distance a F (le_trans hd hf)))

theorem signed (a z y F G D B : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hf : Γ ⊢[PRAAx] le D F) (hg : Γ ⊢[PRAAx] le D G)
    (hb : Γ ⊢[PRAAx] le (num 3*B) D)
    (near : Γ ⊢[PRAAx] distanceBounded z y one D)
    (order : Γ ⊢[PRAAx] rationalLE (fstT (projection z)) (fstT (projection a))) :
    let x := rounded y F
    let w := rounded a G
    Γ ⊢[PRAAx] le (B*(F*w.neg+G*x.pos)) (B*(G*x.neg+F*w.pos)+F*G) := by
  intro x w
  have coord (u v : PTm n) (h : Γ ⊢[PRAAx] distanceBounded u v one D) :
      Γ ⊢[PRAAx] upper (fstT u) (fstT v) one D :=
    upper_of_radius _ _ _ _ (coordinates _ _ _ _ hd h).andE₁
  have first := coord _ _ (rounding y F D hd hf)
  have mid := coord _ _ (projection_distance y z _ _ hd (distance_symmetric _ _ _ _ hd near))
  have last := coord _ _ (distance_symmetric _ _ _ _ hd (rounding a G D hd hg))
  have both := upper_triangle_same hd (upper_order_right _ _ _ _ _ (upper_triangle_same hd first mid) order) last
  exact clear _ _ _ _ _ _ _ _ _ (represented x F (le_trans hd hf)) (represented w G (le_trans hd hg))
    (upper_mono_one hd (by ipra_le! with [hb]) both)

theorem center_slack (q d J t m r s k F G : PTm n)
    (src : Γ ⊢[PRAAx] source q d) (ht : Γ ⊢[PRAAx] le (padding q d J) t)
    (hs : Γ ⊢[PRAAx] le (centerClock (r+two) q J) s)
    (hf : Γ ⊢[PRAAx] le (unit (r+two)) F) (hg : Γ ⊢[PRAAx] le (unit (r+two)) G)
    (cut : Γ ⊢[PRAAx] le (num 3*k) (unit r)) :
    let a := value q d J (stage q d J t m)
    let x := rounded (center s q d J (table q d)) F
    let w := rounded (RHContourUpperAnchor.upper a m) G
    Γ ⊢[PRAAx] le (num 3*k*(F*w.neg+G*x.pos)) (num 3*k*(G*x.neg+F*w.pos)+F*G) := by
  intro a x w
  let b := RHContourUpperAnchor.upper a m
  have real : Γ ⊢[PRAAx] axis b := (RHContourUpperAnchor.paid q d J t m src ht).andE₁
  have eq : Γ ⊢[PRAAx] projection b ≐ b :=
    canonical_axis_roundtrip b (qadd_canonical _ _) real
  have cost : Γ ⊢[PRAAx] le (num 3*(num 3*k)) (unit (r+two)) := by
    have e : Γ ⊢[PRAAx] unit (r+two) ≐ unit r*num 4 :=
      (pw_add two r two).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 2))
    ipra_le! with [cut,e]
  have h := RHContourAnchorCenter.compare q d J t m (r+two) s src ht hs
  exact signed b _ _ _ _ _ _ (unit_positive _) hf hg cost h.andE₂
    (rationalLE_congr (.eqRefl _) (congrFst eq.eqSymm) (upward a _ m h.andE₁))

#print axioms upward
#print axioms signed
#print axioms center_slack

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCenterSlack
