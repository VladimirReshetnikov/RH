import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiReciprocalStepName
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiGaugeValueName

/-! A divided difference of the actual Jacobi chart values is itself
a native Gaussian point. Its arithmetic program uses the native
reciprocal of the physical signed step. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiQuotientName

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianFastValueCut (exponent)
open GaussianNameArithmetic (addF addData add_at add_fast multiplyF multiplyData multiply_at multiply_fast multiplyModulus)
open GaussianNameRingLaws (negativeF negativeData negative_at negative_fast)
open GaussianRationalHorner (qzero qadd qmul qadd_canonical qmul_canonical canonical canonical_unique)
open GaussianRationalMetric (qsub qsub_canonical)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open TerminalVacuumJacobiSignedGeometry (displacement size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def differenceF : PR 2 :=
  addF TerminalVacuumJacobiGaugeValueName.nameF (negativeF TerminalVacuumJacobiGaugeValueName.nameF)

def differenceData (N d H : PTm n) (a b u v : ZT n) :=
  addData (TerminalVacuumJacobiGaugeValueName.data N d H (a+u) (b+v))
    (negativeData (TerminalVacuumJacobiGaugeValueName.data N d H a b))

def nameF : PR 2 := multiplyF TerminalVacuumJacobiReciprocalStepName.nameF differenceF

def nameData (N d H : PTm n) (a b u v : ZT n) :=
  multiplyData TerminalVacuumJacobiReciprocalStepName.nameF differenceF
    (TerminalVacuumJacobiReciprocalStepName.nameData d N u v) (differenceData N d H a b u v)

def reciprocalClock (k N d H : PTm n) (a b u v : ZT n) :=
  exponent (multiplyModulus TerminalVacuumJacobiReciprocalStepName.nameF differenceF
    (TerminalVacuumJacobiReciprocalStepName.nameData d N u v) (differenceData N d H a b u v)) k

def endpointClock (k N d H : PTm n) (a b u v : ZT n) :=
  exponent two (reciprocalClock k N d H a b u v)

def baseClock (k N d H : PTm n) (a b u v : ZT n) :=
  exponent (one+one) (endpointClock k N d H a b u v)

private theorem recode_fixed (z : PTm n) (can : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] GaussianFastValueCut.recode z ≐ z :=
  canonical_unique _ _ _ _ (GaussianFastValueCut.recode_canonical z) can
    (GaussianRationalL1.raw_den_positive z) (GaussianFastValueCut.recode_represents z) (GaussianRationalL1.raw_represents z)

private theorem difference_at (p N d H : PTm n) (a b u v : ZT n) :
    Γ ⊢[PRAAx] ap2 differenceF p (differenceData N d H a b u v) ≐
      qsub (ap2 TerminalVacuumJacobiGaugeValueName.nameF (exponent two p)
        (TerminalVacuumJacobiGaugeValueName.data N d H (a+u) (b+v)))
      (ap2 TerminalVacuumJacobiGaugeValueName.nameF (exponent (one+one) (exponent two p))
        (TerminalVacuumJacobiGaugeValueName.data N d H a b)) := by
  let f := TerminalVacuumJacobiGaugeValueName.nameF
  let x := TerminalVacuumJacobiGaugeValueName.data N d H a b
  let y := TerminalVacuumJacobiGaugeValueName.data N d H (a+u) (b+v)
  let q := exponent two p
  let s := exponent (one+one) q
  let Y := ap2 f q y
  let X := ap2 f s x
  let Z := ap2 (negativeF f) q (negativeData x)
  have neg : Γ ⊢[PRAAx] Z ≐ qsub qzero X :=
    (negative_at f x q).eqTrans (recode_fixed _ (qsub_canonical _ _))
  have add := (add_at (Γ := Γ) f (negativeF f) y (negativeData x) p).eqTrans (recode_fixed _ (qadd_canonical Y Z))
  have law : Γ ⊢[PRAAx] qadd Y (qsub qzero X) ≐ qsub Y X := by ipra_gauss_eq
  exact add.eqTrans ((qadd_congr (.eqRefl _) neg).eqTrans law)

/-- The arithmetic divided difference is a native point name when
the signed step is nonzero. -/
theorem point_name (N d H : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (size u v)) :
    Γ ⊢[PRAAx] pointCN nameF (nameData N d H a b u v) := by
  have old := TerminalVacuumJacobiGaugeValueName.point_name N d H a b hN hd
  have new := TerminalVacuumJacobiGaugeValueName.point_name N d H (a+u) (b+v) hN hd
  exact multiply_fast _ _ _ _ (TerminalVacuumJacobiReciprocalStepName.point_name d N u v hN hd step)
    (add_fast _ _ _ _ new (negative_fast _ _ old))

/-- Every quotient sample reads the exact literal expression at the
three computed native observation indices. -/
theorem name_at (k N d H : PTm n) (a b u v : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    let r := TerminalVacuumJacobiReciprocalStepName.cmClock N (reciprocalClock k N d H a b u v) v
    let X := ap2 TerminalVacuumJacobiGaugeValueName.nameF (baseClock k N d H a b u v)
      (TerminalVacuumJacobiGaugeValueName.data N d H a b)
    let Y := ap2 TerminalVacuumJacobiGaugeValueName.nameF (endpointClock k N d H a b u v)
      (TerminalVacuumJacobiGaugeValueName.data N d H (a+u) (b+v))
    Γ ⊢[PRAAx] ap2 nameF k (nameData N d H a b u v) ≐ qmul (reciprocal (displacement d r N u v)) (qsub Y X) := by
  intro r X Y
  let p := reciprocalClock k N d H a b u v
  let f := TerminalVacuumJacobiReciprocalStepName.nameF
  let x := TerminalVacuumJacobiReciprocalStepName.nameData d N u v
  let y := differenceData N d H a b u v
  have mul := (multiply_at (Γ := Γ) f differenceF x y k).eqTrans
    (recode_fixed _ (qmul_canonical (ap2 f p x) (ap2 differenceF p y)))
  exact mul.eqTrans (qmul_congr (TerminalVacuumJacobiReciprocalStepName.name_at p d N u v hN)
    (difference_at p N d H a b u v))

/-- All primitive observations in the named quotient have reached
its requested external precision. -/
theorem clocks_late (k N d H : PTm n) (a b u v : ZT n) :
    let p := reciprocalClock k N d H a b u v
    let r := TerminalVacuumJacobiReciprocalStepName.cmClock N p v
    Γ ⊢[PRAAx] le k (baseClock k N d H a b u v) ⋏ le k (endpointClock k N d H a b u v) ⋏ le k r := by
  intro p r
  let q := endpointClock k N d H a b u v
  have hp : Γ ⊢[PRAAx] le k p := le_add_right _ _
  have hq : Γ ⊢[PRAAx] le k q := le_trans hp (le_add_right _ _)
  exact .andI (le_trans hq (le_add_right _ _))
    (.andI hq (le_trans hp (TerminalVacuumJacobiReciprocalStepName.cmClock_late N p v)))

#print axioms point_name
#print axioms name_at
#print axioms clocks_late

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiQuotientName
