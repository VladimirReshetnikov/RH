import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianTensorGrid
import IPRADerivations.Analysis.Names.FiniteOperations.Products.Families.GaussianNamedFiniteProductFamilyCongruence
import IPRADerivations.Analysis.Names.FiniteOperations.Products.Identities.GaussianNamedRepeatedProduct

/-! The finite `2D`-coordinate Gaussian box converges as the named product
of `D` identical complex-coordinate masses. The two clocks below are
those of the original name and do not depend on a chosen cube point. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianTensorMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEvenMomentWholeLine (sample sample_at original_literal_whole)
open GaussianEuclideanDistanceName (pointCN shift_pointCN)
open GaussianFastValueCut (exponent)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_at multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianNamedFiniteProductFamily (rowF radius productData regularRows)
open GaussianNamedFiniteProductFamilyCongruence (equalRows family_product_cross)
open GaussianNamedFiniteProductName (clock name_at)
open GaussianNamedRepeatedProduct (repeatF sample_power)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalPowerAlgebra (power_product power_add)
open GaussianRationalReciprocal (power)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTupleExpansion (tupleSum)
open TerminalSchurGaussianTensorGrid (axisData tensorBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev axisF : PR 2 := GaussianEvenMomentWholeLine.nameF
abbrev pairF : PR 2 := multiplyF axisF axisF
abbrev normalizedF : PR 2 := multiplyF constantF GaussianGammaHalfPiName.nameF

def axisPoint (a b : PTm n) := GaussianEvenMomentWholeLine.data zero (a*a) (b*b)
def pairPoint (a b : PTm n) := multiplyData axisF axisF (axisPoint a b) (axisPoint a b)
def normalizedPoint (a b x : PTm n) := multiplyData constantF GaussianGammaHalfPiName.nameF (fraction (b*b) (a*a)) x

abbrev tensorF : PR 2 := GaussianNamedFiniteProductName.nameF (rowF pairF (var 1))
abbrev comparisonF : PR 2 := GaussianNamedFiniteProductName.nameF (rowF normalizedF (var 1))

def data (a b D : PTm n) := productData pairF (var 1) D (pairPoint a b)
def comparisonData (a b D x : PTm n) := productData normalizedF (var 1) D (normalizedPoint a b x)

def pairClock (a b D p : PTm n) := clock D (radius pairF (var 1) D (pairPoint a b)) one p

def axisClock (a b D p : PTm n) :=
  exponent (multiplyModulus axisF axisF (axisPoint a b) (axisPoint a b)) (pairClock a b D p)

private theorem repeat_read (f : PR 2) : rowF f (var 1 : PTm 2) = repeatF f := by
  simp [rowF,repeatF,inst2]

/-- Read the two original real-axis observations at their common pair clock. -/
theorem pair_at (a b k : PTm n) :
    let y := axisPoint a b
    let p := exponent (multiplyModulus axisF axisF y y) k
    Γ ⊢[PRAAx] ap2 pairF k (pairPoint a b) ≐
      qmul (sample p zero (a*a) (b*b)) (sample p zero (a*a) (b*b)) := by
  intro y p
  let s := sample p zero (a*a) (b*b)
  have square : Γ ⊢[PRAAx] GaussianFastValueCut.recode (qmul s s) ≐ qmul s s :=
    GaussianExponentialReference.recode_fixed _ (qmul_canonical s s)
  have same := sample_at (Γ := Γ) p zero (a*a) (b*b)
  exact (multiply_at axisF axisF y y k).eqTrans ((GaussianNameArithmetic.recode_congr (qmul_congr same same)).eqTrans square)

/-- At the same observation clock for each complex pair, its power is
exactly the sum of the original cells in the double-dimensional box. -/
theorem pair_power_at (a b D j : PTm n) :
    let u := exponent (multiplyModulus axisF axisF (axisPoint a b) (axisPoint a b)) j
    let k := GaussianEvenMomentWholeLine.clock u
    let c := a*a
    let d := b*b
    let M := GaussianEvenMomentWholeLine.count k zero c d
    let C := GaussianEvenMomentWholeLine.span k zero c d
    let E := GaussianEvenMomentWholeLine.lowerDenominator k zero c d
    let q := GaussianEvenMomentWholeLine.query k zero c d
    Γ ⊢[PRAAx] power (ap2 pairF j (pairPoint a b)) D ≐ tupleSum tensorBody M (two*D) (axisData q M one C E c d) := by
  intro u k c d M C E q
  let s := sample u zero c d
  have pair_eq : Γ ⊢[PRAAx] ap2 pairF j (pairPoint a b) ≐ qmul s s := pair_at a b j
  have same : Γ ⊢[PRAAx] power (ap2 pairF j (pairPoint a b)) D ≐ power (qmul s s) D := by
    ipra_congr (power (var 0) (var 1) : PTm 2) with [pair_eq,.eqRefl D]
  have twice : Γ ⊢[PRAAx] qmul (power s D) (power s D) ≐ power s (two*D) :=
    (power_add s D D).eqSymm.eqTrans (by
      ipra_congr (power (var 0) (var 1) : PTm 2) with [.eqRefl s,by ipra_ring])
  have grid := TerminalSchurGaussianTensorGrid.tensor (Γ := Γ) q M one C E c d (two*D)
  exact same.eqTrans ((power_product s s D).eqTrans (twice.eqTrans grid.eqSymm))

/-- Read back each tensor observation as a sum of the literal cells on
its original axis clock and in its full real dimension. -/
theorem tensor_sample_at (a b D p : PTm n) :
    let k := GaussianEvenMomentWholeLine.clock (axisClock a b D p)
    let c := a*a
    let d := b*b
    let M := GaussianEvenMomentWholeLine.count k zero c d
    let C := GaussianEvenMomentWholeLine.span k zero c d
    let E := GaussianEvenMomentWholeLine.lowerDenominator k zero c d
    let q := GaussianEvenMomentWholeLine.query k zero c d
    Γ ⊢[PRAAx] ap2 tensorF p (data a b D) ≐ tupleSum tensorBody M (two*D) (axisData q M one C E c d) := by
  intro k c d M C E q
  let y := pairPoint a b
  let j := pairClock a b D p
  have raw := name_at (Γ := Γ) (rowF pairF (var 1)) p D (radius pairF (var 1) D y) one y
  rw [repeat_read] at raw
  exact raw.eqTrans ((sample_power pairF j D y).eqTrans (pair_power_at a b D j))

private theorem constant_rows (f : PR 2) (D x : PTm n) (reg : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] regularRows f (var 1) D x :=
  .allI (.impI (shift_pointCN reg).wk)

/-- The cofinal name of the original finite boxes equals the product of
`D` copies of the corrected π-scaled complex-coordinate mass. -/
theorem cross (a b D x : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] crossEquivalent tensorF comparisonF (data a b D) (comparisonData a b D x) := by
  let y := axisPoint a b
  let z := pairPoint a b
  let w := normalizedPoint a b x
  have mass := TerminalSchurGaussianMass.whole_square a b x ha hb
  have r₁ : Γ ⊢[PRAAx] pointCN pairF z := cross_trans _ _ _ _ _ _ mass (cross_symm _ _ _ _ mass)
  have r₂ : Γ ⊢[PRAAx] pointCN normalizedF w :=
    multiply_fast _ _ _ _ (constant_regular _) (GaussianGammaHalfPiName.name_regular x)
  refine family_product_cross pairF normalizedF (var 1) (var 1) D z w
    (constant_rows _ _ _ r₁) (constant_rows _ _ _ r₂) ?_
  unfold equalRows
  ipra_enter [_inside] with [ha,hb] using [z,w,axisPoint,pairPoint,normalizedPoint,
    GaussianNameArithmetic.subst_multiplyData,GaussianEvenMomentWholeLine.subst_data,
    GaussianPositiveRationalLogarithm.subst_fraction,subst_inst2]
  exact TerminalSchurGaussianMass.whole_square (Syn.shift a) (Syn.shift b) (Syn.shift x) ha hb

#print axioms tensor_sample_at
#print axioms cross

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianTensorMass
