import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianTensorMass
import IPRADerivations.Analysis.Names.FiniteOperations.Products.Families.GaussianNamedConstantFamilyProduct
import IPRADerivations.Analysis.Trigonometry.SineProducts.Bounds.GaussianSineReflectionLower

/-! The Gaussian box uses the original normalized complex volume: one
factor of 1/π per pair of real axes. Both the exact quadrature readback and
the normalized whole-space mass use the same name for that density. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianComplexMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN shift_pointCN)
open GaussianFastValueCut (exponent)
open GaussianGammaAdjacentCutoff (multiply_cross)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianGammaWeierstrassApproximant (constant_data_cross)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_at multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_symm cross_trans)
open GaussianNameRingLaws (multiply_associative multiply_unit_right)
open GaussianNamedFiniteProductFamily (rowF radius productData regularRows)
open GaussianNamedFiniteProductFamilyCongruence (equalRows family_product_cross)
open GaussianNamedFiniteProductName (clock name_at nameF)
open GaussianNamedRepeatedProduct (repeatF sample_power)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianRationalHorner (qmul qmul_canonical)
open GaussianRationalPowerAlgebra (power_product)
open GaussianRationalReciprocal (power)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTupleExpansion (tupleSum)
open TerminalSchurGaussianTensorGrid (axisData tensorBody)
open TerminalSchurGaussianTensorMass (axisF axisPoint pairF pairPoint normalizedF normalizedPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev piF : PR 2 := GaussianGammaHalfPiName.nameF
abbrev densityF : PR 2 := GaussianNameReciprocal.nameF piF
abbrev complexF : PR 2 := multiplyF pairF densityF
abbrev boxF : PR 2 := nameF (rowF complexF (var 1))

def densityPoint (x : PTm n) := GaussianNameReciprocal.nameData zero x
def complexPoint (a b x : PTm n) := multiplyData pairF densityF (pairPoint a b) (densityPoint x)
def data (a b D x : PTm n) := productData complexF (var 1) D (complexPoint a b x)
def pairClock (a b D x p : PTm n) := clock D (radius complexF (var 1) D (complexPoint a b x)) one p

def componentClock (a b D x p : PTm n) :=
  exponent (multiplyModulus pairF densityF (pairPoint a b) (densityPoint x)) (pairClock a b D x p)

private theorem pi_apart (x : PTm n) : Γ ⊢[PRAAx] GaussianNameReciprocal.apart piF zero x := by
  let p := GaussianNameReciprocal.anchor (zero : PTm n)
  have lower := GaussianSineReflectionLower.original_pi_sample_lower (Γ := Γ) p x
  have apart := GaussianRationalLowerBounds.name_lower (ap2 piF p x) two one (le_succ_self one) (le_refl one) lower
  exact GaussianNameReciprocal.lower_congr (.eqRefl _) (pw_zero two).eqSymm apart

/-- On a single complex coordinate the original density cancels the π
from the two axis integrals. -/
theorem coordinate (a b x : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] crossEquivalent complexF constantF (complexPoint a b x) (fraction (b*b) (a*a)) := by
  let r := fraction (b*b) (a*a)
  let u := pairPoint a b
  let v := normalizedPoint a b x
  let y := densityPoint x
  let g := multiplyF piF densityF
  let z := multiplyData piF densityF x y
  have rp := GaussianGammaHalfPiName.name_regular (Γ := Γ) x
  have rd := GaussianNameReciprocal.name_fast piF zero x rp (pi_apart x)
  have rr := constant_regular (Γ := Γ) r
  have rv : Γ ⊢[PRAAx] pointCN normalizedF v := multiply_fast _ _ _ _ rr rp
  have mass := TerminalSchurGaussianMass.whole_square a b x ha hb
  have ru : Γ ⊢[PRAAx] pointCN pairF u := cross_trans _ _ _ _ _ _ mass (cross_symm _ _ _ _ mass)
  have mul := multiply_cross pairF normalizedF densityF densityF u v y y ru rv rd rd
    mass (cross_refl _ _ rd)
  have assoc := multiply_associative constantF piF densityF r x y rr rp rd
  have unit := multiply_unit_right constantF g r z x rr (multiply_fast _ _ _ _ rp rd)
    (GaussianNameReciprocal.product_one piF zero x rp (pi_apart x))
  exact cross_trans _ _ _ _ _ _ mul (cross_trans _ _ _ _ _ _ assoc unit)

private theorem repeat_read (f : PR 2) : rowF f (var 1 : PTm 2) = repeatF f := by
  simp [rowF,repeatF,inst2]

private theorem complex_sample (a b x j : PTm n) :
    let u := pairPoint a b
    let y := densityPoint x
    let k := exponent (multiplyModulus pairF densityF u y) j
    Γ ⊢[PRAAx] ap2 complexF j (complexPoint a b x) ≐ qmul (ap2 pairF k u) (ap2 densityF k y) := by
  intro u y k
  exact (multiply_at pairF densityF u y j).eqTrans
    (GaussianExponentialReference.recode_fixed _ (qmul_canonical _ _))

/-- Each sampled integral really is the original finite box weighted by
the D-th power of the one observed complex volume density. -/
theorem sample_at (a b D x p : PTm n) :
    let j := componentClock a b D x p
    let u := exponent (multiplyModulus axisF axisF (axisPoint a b) (axisPoint a b)) j
    let k := GaussianEvenMomentWholeLine.clock u
    let c := a*a
    let d := b*b
    let M := GaussianEvenMomentWholeLine.count k zero c d
    let C := GaussianEvenMomentWholeLine.span k zero c d
    let E := GaussianEvenMomentWholeLine.lowerDenominator k zero c d
    let q := GaussianEvenMomentWholeLine.query k zero c d
    Γ ⊢[PRAAx] ap2 boxF p (data a b D x) ≐
      qmul (tupleSum tensorBody M (two*D) (axisData q M one C E c d)) (power (ap2 densityF j (densityPoint x)) D) := by
  intro j u k c d M C E q
  let y := complexPoint a b x
  let r := pairClock a b D x p
  let A := ap2 pairF j (pairPoint a b)
  let B := ap2 densityF j (densityPoint x)
  have sample := name_at (Γ := Γ) (rowF complexF (var 1)) p D (radius complexF (var 1) D y) one y
  rw [repeat_read] at sample
  have entry : Γ ⊢[PRAAx] ap2 complexF r y ≐ qmul A B := complex_sample a b x r
  have power_eq : Γ ⊢[PRAAx] power (ap2 complexF r y) D ≐ power (qmul A B) D := by
    ipra_congr (power (var 0) (var 1) : PTm 2) with [entry,.eqRefl D]
  have grid := TerminalSchurGaussianTensorMass.pair_power_at (Γ := Γ) a b D j
  exact sample.eqTrans ((sample_power complexF r D y).eqTrans
    (power_eq.eqTrans ((power_product A B D).eqTrans (qmul_congr grid (.eqRefl (power B D))))))

private theorem constant_power (r D : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFiniteProduct.qprod (var 1 : PTm 2) D r ≐ power r D := by
  let C := constantF
  have fold := GaussianNamedConstantFamilyProduct.sample_equals_fold (Γ := Γ) (var 1) zero D r
  have power_eq : Γ ⊢[PRAAx] power (ap2 C zero r) D ≐ power r D := by
    ipra_congr (power (var 0) (var 1) : PTm 2) with [constant_at zero r,.eqRefl D]
  rw [repeat_read] at fold
  exact fold.eqSymm.eqTrans ((sample_power C zero D r).eqTrans power_eq)

/-- The computed normalized whole-space mass in D complex coordinates is
the D-th power of the reciprocal Gaussian coefficient. -/
theorem cross (a b D x : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] crossEquivalent boxF constantF (data a b D x) (power (fraction (b*b) (a*a)) D) := by
  let q := fraction (b*b) (a*a)
  let y := complexPoint a b x
  have coord := coordinate a b x ha hb
  have r₁ : Γ ⊢[PRAAx] pointCN complexF y := cross_trans _ _ _ _ _ _ coord (cross_symm _ _ _ _ coord)
  have reg₁ : Γ ⊢[PRAAx] regularRows complexF (var 1) D y := .allI (.impI (shift_pointCN r₁).wk)
  have reg₂ := GaussianNamedConstantFamilyProduct.constant_rows_regular (Γ := Γ) (var 1) D q
  have entries : Γ ⊢[PRAAx] equalRows complexF constantF (var 1) (var 1) D y q := by
    unfold equalRows
    ipra_enter [_inside] with [ha,hb] using [y,q,complexPoint,densityPoint,pairPoint,axisPoint,
      GaussianNameArithmetic.subst_multiplyData,GaussianNameReciprocal.subst_nameData,
      GaussianEvenMomentWholeLine.subst_data,GaussianPositiveRationalLogarithm.subst_fraction,subst_inst2]
    exact coordinate (Syn.shift a) (Syn.shift b) (Syn.shift x) ha hb
  have family := family_product_cross complexF constantF (var 1) (var 1) D y q reg₁ reg₂ entries
  have fold := GaussianNamedConstantFamilyProduct.constant_product_cross (Γ := Γ) (var 1) D q
  exact cross_trans _ _ _ _ _ _ family (cross_trans _ _ _ _ _ _ fold
    (constant_data_cross _ _ (constant_power q D)))

#print axioms sample_at
#print axioms cross

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianComplexMass
