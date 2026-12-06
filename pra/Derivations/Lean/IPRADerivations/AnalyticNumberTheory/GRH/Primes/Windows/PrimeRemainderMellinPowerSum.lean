import IPRADerivations.Core.BinderTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinPowerCell
import IPRADerivations.Analysis.Series.Telescoping.GaussianRationalParameterTelescope
import IPRADerivations.Analysis.Names.Rates.DifferenceQuotients.GaussianNamedDifferenceQuotient

/-! Telescope the original complex rational power across a finite
Mellin grid. The mesh and observation errors remain separately paid. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinPowerSum

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerIntegrandName (coefficient)
open GaussianEulerPowerIncrement (point increment curvature)
open GaussianGammaEulerHeadShift (shifted subst_shifted)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum multiply_body_at sum_canonical)
open GaussianRationalHorner (qmul ofGaussian ofGaussian_canonical positive_product)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalParameterTelescope (forward_at localRows local_error)
open GaussianRationalRiemannRefinement (termsDistance)
open GaussianRationalSyntheticDivision (qone qsub_congr qmul_congr)
open GaussianNamedDifferenceQuotient (inverse inverse_bound actual_inverse separated scale_distance)
open PrimeRemainderMellinPowerCell (panel value clockCost numerator denominator primitive_cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def data (p z B a b : PTm n) : PTm n := pairT p (pairT z (pairT B (pairT a b)))
def field0 (x : PTm n) : PTm n := fstT x
def field1 (x : PTm n) : PTm n := fstT (sndT x)
def field2 (x : PTm n) : PTm n := fstT (sndT (sndT x))
def field3 (x : PTm n) : PTm n := fstT (sndT (sndT (sndT x)))
def field4 (x : PTm n) : PTm n := sndT (sndT (sndT (sndT x)))

ipra_subst data
ipra_subst field0
ipra_subst field1
ipra_subst field2
ipra_subst field3
ipra_subst field4

def primitiveBody : PTm 2 :=
  let x := var 1
  point (field0 x) (shifted (field1 x) (field2 x)) (field2 x) (field3 x+var 0) (field4 x)
def panelBody : PTm 2 :=
  let x := var 1
  panel (field0 x) (field1 x) (field2 x) (field3 x+var 0) (field4 x)

private theorem fields (p z B a b : PTm n) :
    let x := data p z B a b
    Γ ⊢[PRAAx] (field0 x ≐ p) ⋏ (field1 x ≐ z) ⋏ (field2 x ≐ B) ⋏ (field3 x ≐ a) ⋏ (field4 x ≐ b) := by
  intro x
  have t1 := snd_pair (Γ := Γ) p (pairT z (pairT B (pairT a b)))
  have t2 := t1.sndE
  have t3 := t2.sndE
  exact .andI (fst_pair _ _) (.andI t1.fstE (.andI t2.fstE (.andI t3.fstE t3.sndE)))

theorem primitive_body_at (p z B a b i : PTm n) : Γ ⊢[PRAAx]
    inst2 primitiveBody i (data p z B a b) ≐ point p (shifted z B) B (a+i) b := by
  have h := fields (Γ := Γ) p z B a b
  ipra_congr (point (var 0) (shifted (var 1) (var 2)) (var 2) (var 3+var 4) (var 5) : PTm 6) with
    [h.andE₁,h.andE₂.andE₁,h.andE₂.andE₂.andE₁,h.andE₂.andE₂.andE₂.andE₁,.eqRefl i,h.andE₂.andE₂.andE₂.andE₂]
    using [primitiveBody,inst2,point]

theorem panel_body_at (p z B a b i : PTm n) : Γ ⊢[PRAAx]
    inst2 panelBody i (data p z B a b) ≐ panel p z B (a+i) b := by
  have h := fields (Γ := Γ) p z B a b
  ipra_congr (panel (var 0) (var 1) (var 2) (var 3+var 4) (var 5) : PTm 6) with
    [h.andE₁,h.andE₂.andE₁,h.andE₂.andE₂.andE₁,h.andE₂.andE₂.andE₂.andE₁,.eqRefl i,h.andE₂.andE₂.andE₂.andE₂]
    using [panelBody,inst2,panel,point]

def quadrature (p z B a b N : PTm n) : PTm n := sum panelBody N (data p z B a b)
def boundary (p z B a b N : PTm n) : PTm n :=
  qsub (point p (shifted z B) B (a+N) b) (point p (shifted z B) B a b)

private theorem point_time_congr (p z B b : PTm n) {a c : PTm n} (h : Γ ⊢[PRAAx] a ≐ c) :
    Γ ⊢[PRAAx] point p z B a b ≐ point p z B c b := by
  ipra_congr (point (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
    [.eqRefl p,.eqRefl z,.eqRefl B,h,.eqRefl b] using [point]

private theorem local_rows (p z R B T a b N : PTm n)
    (hc : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted z B) R B one)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b a)
    (ht : Γ ⊢[PRAAx] le (a+N) (T*b)) (small : Γ ⊢[PRAAx] le (R+one) a) :
    Γ ⊢[PRAAx] localRows primitiveBody panelBody N (data p z B a b) (data p z B a b)
      (coefficient (shifted z B) B) (numerator p R T b) (denominator p b) := by
  unfold localRows termsDistance
  ipra_enter [live] with [hc,hb,hab,ht,small] using
    [GaussianEulerExponentCompactBounds.subst_source,GaussianGammaEulerHeadShift.subst_shifted]
  let i : PTm (n+1) := var 0
  let P := Syn.shift p
  let Z := Syn.shift z
  let B' := Syn.shift B
  let R' := Syn.shift R
  let T' := Syn.shift T
  let A := Syn.shift a
  let b' := Syn.shift b
  let X := data P Z B' A b'
  let Y := shifted Z B'
  let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
  have H : Δ ⊢[PRAAx] le b' (A+i) := le_trans hab (le_add_right _ _)
  have H' : Δ ⊢[PRAAx] le b' (A+i+one) := le_trans H (le_add_right _ _)
  have next : Δ ⊢[PRAAx] A+succ i ≐ A+i+one := by ipra_ring
  have right : Δ ⊢[PRAAx] le (A+i+one) (T'*b') :=
    le_trans (le_congr next (.eqRefl _) (add_le_add_left A live)) ht
  have lo : Δ ⊢[PRAAx] GaussianCompactLogarithmBounds.domain (A+i) b' one T' :=
    .andI (.andI (le_trans hb H) hb)
      (.andI (le_congr (.eqRefl _) (one_mul _).eqSymm H) (le_trans (le_add_right _ _) right))
  have hi : Δ ⊢[PRAAx] GaussianCompactLogarithmBounds.domain (A+i+one) b' one T' :=
    .andI (.andI (le_trans hb H') hb) (.andI (le_congr (.eqRefl _) (one_mul _).eqSymm H') right)
  have step : Δ ⊢[PRAAx] le ((R'+one)*one) (A+i) :=
    le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) (le_trans small (le_add_right _ _))
  have cell := primitive_cell P Z R' B' T' (A+i) b' (.andI hc (.andI lo (.andI hi step)))
  have left : Δ ⊢[PRAAx] inst2 (GaussianRationalParameterTelescope.forward primitiveBody) i X ≐
      increment P P Y B' (A+i) b' one := by
    rw [forward_at]
    exact qsub_congr ((primitive_body_at P Z B' A b' (succ i)).eqTrans
      (point_time_congr P Y B' b' next)) (primitive_body_at P Z B' A b' i)
  have target := (multiply_body_at (Γ := Δ) panelBody (coefficient Y B') i X).eqTrans
    (qmul_congr (.eqRefl _) (panel_body_at P Z B' A b' i))
  have r := distance_congr left.eqSymm target.eqSymm (.eqRefl _) (.eqRefl _) cell
  simpa only [P,Z,B',R',T',A,b',X,Y,i,Δ,Syn.shift,subst_data,GaussianEulerIntegrandName.subst_coefficient,
    subst_shifted,PrimeRemainderMellinPowerCell.numerator,PrimeRemainderMellinPowerCell.denominator,
    PrimeRemainderMellinPowerCell.clockCost,GaussianEulerPowerIncrement.curvature,GaussianEulerPowerIncrement.productRemainder,
    GaussianCoefficientNameBounds.subst_unit,GaussianEulerPowerExponentialShift.subst_coefficient,
    PTm.subst_mul,PTm.subst_add,PTm.subst_num,PTm.subst_zero,PTm.subst_succ,one,two,forward_at,
    GaussianEulerCompactPowerMajorant.majorant,GaussianEulerCompactPowerMajorant.exponentRadius,
    GaussianCompactLogarithmBounds.subst_radius,subst_ap2] using r

/-- The two actual endpoint samples agree with the finite quadrature
after multiplication by the corresponding primitive exponent. -/
theorem finite_primitive (p z R B T a b N : PTm n)
    (hc : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted z B) R B one)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b a)
    (ht : Γ ⊢[PRAAx] le (a+N) (T*b)) (small : Γ ⊢[PRAAx] le (R+one) a) :
    Γ ⊢[PRAAx] distanceBounded (boundary p z B a b N)
      (qmul (coefficient (shifted z B) B) (quadrature p z B a b N)) (N*numerator p R T b) (denominator p b) := by
  let X := data p z B a b
  have raw := local_error primitiveBody panelBody N X X (coefficient (shifted z B) B) (numerator p R T b)
    (denominator p b) (positive_product _ _ (positive_product _ _ hb hb) (unit_positive p))
    (local_rows p z R B T a b N hc hb hab ht small)
  have left := (primitive_body_at (Γ := Γ) p z B a b zero).eqTrans
    (point_time_congr p (shifted z B) B b (add_zero a))
  exact distance_congr (qsub_congr (primitive_body_at p z B a b N) left)
    (.eqRefl _) (.eqRefl _) (.eqRefl _) raw

/-- At dyadic mesh 2^v and clock p≥2v the total error is O(2^-v),
uniform in all panels through the compact endpoint. -/
theorem dyadic_primitive (p z R B T a v N : PTm n)
    (hc : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted z B) R B one)
    (hab : Γ ⊢[PRAAx] le (unit v) a) (ht : Γ ⊢[PRAAx] le (a+N) (T*unit v))
    (small : Γ ⊢[PRAAx] le (R+one) a) (clock : Γ ⊢[PRAAx] le (v+v) p) :
    Γ ⊢[PRAAx] distanceBounded (boundary p z B a (unit v) N)
      (qmul (coefficient (shifted z B) B) (quadrature p z B a (unit v) N))
      (T*(curvature R one T one+clockCost R T)) (unit v) := by
  let b := unit v
  let U := unit p
  let K := curvature R one T one
  let C := clockCost R T
  have hN : Γ ⊢[PRAAx] le N (T*b) := le_trans (le_add_left _ _) ht
  have hs : Γ ⊢[PRAAx] le (b*b) U :=
    le_congr (pw_add two v v) (.eqRefl _) (pw_le_pw_exp Common.one_le_two clock)
  have hb := unit_positive (Γ := Γ) v
  apply distance_radius_mono _ _ _ _ _ _ (positive_product _ _ (positive_product _ _ hb hb) (unit_positive p)) hb
    ?_ (finite_primitive p z R B T a b N hc hb hab ht small)
  change Γ ⊢[PRAAx] le ((N*(K*U+C*(b*b)))*b) ((T*(K+C))*((b*b)*U))
  ipra_le (𝔞 b*(𝔞 K*𝔞 U+𝔞 C*𝔞 b*𝔞 b))*sl hN+(𝔞 T*𝔞 b*𝔞 b*𝔞 C)*sl hs

def primitiveDiff (p z B a b N : PTm n) : PTm n := qmul (inverse z B) (boundary p z B a b N)
def cost (R B T : PTm n) : PTm n := B*(T*(curvature R one T one+clockCost R T))

private theorem old_exponent (z B : PTm n) (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] coefficient (shifted z B) B ≐ ofGaussian z B :=
  (GaussianEulerIntegrationByPartsParameterShift.shifted_coefficient z B hb).eqTrans
    ((GaussianReciprocalHorner.qadd_commutative _ _).eqTrans
      (GaussianRationalLinearProduct.add_sub_right qone (ofGaussian z B) (ofGaussian_canonical _ _ hb)))

/-- Divide once at the endpoints, using the actual nonzero exponent
and its certified Gaussian inverse. -/
theorem dyadic_mellin_power (p z R B T a v N : PTm n) (sep : Γ ⊢[PRAAx] separated z B)
    (hc : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted z B) R B one)
    (hab : Γ ⊢[PRAAx] le (unit v) a) (ht : Γ ⊢[PRAAx] le (a+N) (T*unit v))
    (small : Γ ⊢[PRAAx] le (R+one) a) (clock : Γ ⊢[PRAAx] le (v+v) p) :
    Γ ⊢[PRAAx] distanceBounded (primitiveDiff p z B a (unit v) N) (quadrature p z B a (unit v) N)
      (cost R B T) (unit v) := by
  let b := unit v
  let Q := quadrature p z B a b N
  let I := inverse z B
  let c := coefficient (shifted z B) B
  have raw := dyadic_primitive p z R B T a v N hc hab ht small clock
  have rescale := scale_distance I _ _ B _ b (unit_positive v) (inverse_bound z B sep) raw
  have cancel : Γ ⊢[PRAAx] qmul I c ≐ qone :=
    (qmul_congr (.eqRefl _) (old_exponent z B sep.andE₁)).eqTrans (actual_inverse z B sep)
  have can : Γ ⊢[PRAAx] GaussianRationalHorner.canonical Q := sum_canonical _ _ _
  have read : Γ ⊢[PRAAx] qmul I (qmul c Q) ≐ Q :=
    (GaussianReciprocalHorner.qmul_associative I c Q).eqSymm.eqTrans
      ((qmul_congr cancel (.eqRefl _)).eqTrans
        ((GaussianRationalPowerAlgebra.qmul_commutative qone Q).eqTrans (GaussianReciprocalHorner.qmul_one_right Q can)))
  exact distance_congr (.eqRefl _) read (.eqRefl _) (.eqRefl _) rescale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinPowerSum
