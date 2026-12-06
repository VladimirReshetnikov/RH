import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinHinge
import IPRADerivations.Analysis.Integration.Quadrature.GaussianRationalQuadratureDifference

/-! Read the same finite left-grid hinge fold as two power panels,
then replace both with their quantitative primitive endpoints. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinHingeFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalQuadratureDifference (differenceBody difference_body_at finite_sum_difference)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalSyntheticDivision (qsub_congr qmul_congr)
open GaussianGammaEulerHeadShift (shifted subst_shifted)
open PrimeRemainderMellinHinge (paired pairedPanels pairedPrimitive hingePanel panel_against_hinge dyadic_paired_primitive)
open PrimeRemainderMellinPowerSum
  (cost data field0 field1 field2 field3 field4 panelBody panel_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def hingeBody : PTm 2 :=
  let m := fstT (var 1)
  let x := sndT (var 1)
  hingePanel (field0 x) (field1 x) (field2 x) m (field3 x+var 0) (field4 x)

theorem hinge_body_at (p z B m a b i : PTm n) :
    Γ ⊢[PRAAx] inst2 hingeBody i (pairT m (data p z B a b)) ≐ hingePanel p z B m (a+i) b := by
  let x := data p z B a b
  have hx := snd_pair (Γ := Γ) m x
  have p0 := hx.fstE
  have t1 := hx.sndE
  have t2 := t1.sndE
  have t3 := t2.sndE
  have t4 := t3.sndE
  ipra_congr (hingePanel (var 0) (var 1) (var 2) (var 3) (var 4+var 5) (var 6) : PTm 7) with
    [p0,t1.fstE,t2.fstE,fst_pair m x,t3.fstE,.eqRefl i,t4]
    using [hingeBody,inst2,hingePanel,GaussianEulerPowerIncrement.point,field0,field1,field2,field3,field4,x]

def hingeFold (p z B m a b N : PTm n) : PTm n := sum hingeBody N (pairT m (data p z B a b))
def differenceData (p z B m a b : PTm n) : PTm n :=
  pairT (pairT (radiusPoint one m) (data p (shifted z B) B a b)) (data p z B a b)

ipra_subst differenceData [PrimeRemainderMellinPowerSum.subst_data,subst_shifted,GaussianDominantPairAlgebra.subst_radiusPoint]

private theorem pairedFold_read (p z B m a b N : PTm n) :
    Γ ⊢[PRAAx] sum (differenceBody (multiplyBody panelBody) panelBody) N (differenceData p z B m a b) ≐
      pairedPanels p z B m a b N :=
  (finite_sum_difference (multiplyBody panelBody) panelBody N _ _).eqTrans
    (qsub_congr (sum_multiply panelBody _ _ _) (.eqRefl _))

private theorem hinge_rows (p z B m a b T N : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le one a) (live : Γ ⊢[PRAAx] le (b*m) a)
    (ht : Γ ⊢[PRAAx] le (a+N) (T*b)) :
    Γ ⊢[PRAAx] termsDistance (differenceBody (multiplyBody panelBody) panelBody) hingeBody N
      (differenceData p z B m a b) (pairT m (data p z B a b)) (two*(T+one)) (a*unit p) := by
  unfold termsDistance
  ipra_enter [row] with [hB,hm,hb,ha,live,ht] using
    [subst_differenceData,PrimeRemainderMellinPowerSum.subst_data,GaussianCoefficientNameBounds.subst_unit]
  let i : PTm (n+1) := var 0
  let P := Syn.shift p
  let Z := Syn.shift z
  let C := Syn.shift B
  let M := Syn.shift m
  let A := Syn.shift a
  let D := Syn.shift b
  let R := Syn.shift T
  let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
  have ha' : Δ ⊢[PRAAx] le one (A+i) := le_trans ha (le_add_right _ _)
  have live' : Δ ⊢[PRAAx] le (D*M) (A+i) := le_trans live (le_add_right _ _)
  have ht' : Δ ⊢[PRAAx] le (A+i) (R*D) :=
    le_trans (add_le_add_left A (le_of_lt row)) ht
  have sub := panel_against_hinge P Z C M (A+i) D R hm (.andI hB (.andI ha' hb)) live' ht'
  have hU := unit_positive (Γ := Δ) P
  have hData := le_add_right (Γ := Δ) A i
  have bound := distance_radius_mono _ _ _ _ _ _
    (positive_product _ _ ha' hU) (positive_product _ _ ha hU)
    (le_mul_mono (le_refl _) (mul_le_mul_right (unit P) hData)) sub
  let rp := radiusPoint one M
  let X := data P (shifted Z C) C A D
  let Y := data P Z C A D
  have read := (difference_body_at (Γ := Δ) (multiplyBody panelBody) panelBody i (pairT rp X) Y).eqTrans
    (qsub_congr ((multiply_body_at panelBody rp i X).eqTrans (qmul_congr (.eqRefl _) (panel_body_at P (shifted Z C) C A D i)))
      (panel_body_at P Z C A D i))
  exact distance_congr read.eqSymm (hinge_body_at P Z C M A D i).eqSymm (.eqRefl _) (.eqRefl _) bound

theorem paired_panels_against_hinge (p z B m a b T N : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le one a) (live : Γ ⊢[PRAAx] le (b*m) a)
    (ht : Γ ⊢[PRAAx] le (a+N) (T*b)) :
    Γ ⊢[PRAAx] distanceBounded (pairedPanels p z B m a b N) (hingeFold p z B m a b N)
      (N*(two*(T+one))) (a*unit p) :=
  distance_congr (pairedFold_read p z B m a b N) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (sum_distance _ _ N _ _ _ _ (positive_product _ _ ha (unit_positive p)) (hinge_rows p z B m a b T N hB hm hb ha live ht))

/-- A finite original clipped hinge fold has the paired Mellin
primitive at its endpoints with an explicit error uniform in the
number of panels up to the fixed endpoint. -/
theorem hinge_against_primitive (p z R B T m a v N : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (sep : Γ ⊢[PRAAx] GaussianNamedDifferenceQuotient.separated z B)
    (sep' : Γ ⊢[PRAAx] GaussianNamedDifferenceQuotient.separated (shifted z B) B)
    (hc : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted z B) R B one)
    (hc' : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted (shifted z B) B) R B one)
    (hab : Γ ⊢[PRAAx] le (unit v) a) (live : Γ ⊢[PRAAx] le (unit v*m) a)
    (ht : Γ ⊢[PRAAx] le (a+N) (T*unit v)) (small : Γ ⊢[PRAAx] le (R+one) a)
    (clock : Γ ⊢[PRAAx] le (v+v) p) :
    Γ ⊢[PRAAx] distanceBounded (pairedPrimitive p z B m a (unit v) N) (hingeFold p z B m a (unit v) N)
      (two*cost R B T+T*(two*(T+one))) (unit v) := by
  let b := unit v
  let U := unit p
  let C := two*(T+one)
  have hb := unit_positive (Γ := Γ) v
  have ha := le_trans hb hab
  have hU := unit_positive (Γ := Γ) p
  have once : Γ ⊢[PRAAx] le b U :=
    pw_le_pw_exp Common.one_le_two (le_trans (le_add_right _ _) clock)
  have maxN : Γ ⊢[PRAAx] le N (T*b) := le_trans (le_add_left _ _) ht
  have ab : Γ ⊢[PRAAx] le (b*b) (a*U) := le_mul_mono hab once
  have compare : Γ ⊢[PRAAx] le ((N*C)*b) ((T*C)*(a*U)) := by
    ipra_le (𝔞 C*𝔞 b)*sl maxN+(𝔞 T*𝔞 C)*sl ab
  have first := dyadic_paired_primitive p z R B T m a v N hm sep sep' hc hc' hab ht small clock
  have second := distance_radius_mono _ _ _ _ _ _ (positive_product _ _ ha hU) hb compare
    (paired_panels_against_hinge p z B m a b T N sep.andE₁ hm hb ha live ht)
  exact distance_triangle_same _ _ _ _ _ _ hb first second

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinHingeFold
