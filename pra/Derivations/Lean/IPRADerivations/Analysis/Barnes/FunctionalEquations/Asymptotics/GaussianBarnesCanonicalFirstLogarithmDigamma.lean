import IPRADerivations.Analysis.Barnes.FunctionalEquations.Asymptotics.GaussianBarnesCanonicalFirstLogarithmDigammaSeries
import IPRADerivations.Analysis.Barnes.FunctionalEquations.Asymptotics.GaussianBarnesCanonicalFirstLogarithmConstant
import IPRADerivations.Analysis.Barnes.Logarithms.PositiveAxis.FirstDerivative.GaussianBarnesCanonicalPositiveFirstLogarithmPrefactor
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics

/-!
# The original positive Barnes logarithmic derivative and digamma

Let `x=(A-B)/B`. The original first logarithmic derivative at the Barnes
argument `A/B` agrees with `(log(2π)-1)/2 + x*(ψ(A/B)-1)`. Its fixed
constant is also expressed directly by the original Stirling constant
minus one half.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalFirstLogarithmDigamma

open LeanProofs.ConciseIPRA LeanProofs.IPRA
open GaussianBarnesCanonicalFirstLogarithmDigammaPrefix (coordinate)
open GaussianBarnesCanonicalFirstLogarithmDigammaSeries
  (unscaledF unscaledData unscaled_regular scaledF scaledData series_cross)
open GaussianBarnesCanonicalPositiveFirstLogarithm (prefactorData)
open GaussianBarnesCanonicalPositiveSecondLogarithm (coefficientF coefficientData coefficient_regular)
open GaussianBarnesCanonicalPrefactor (quadraticCoefficientF quadraticCoefficientData)
open GaussianBarnesCanonicalPrefactorExponentDerivative (exponentOf twicePoint add_entries scale_entries)
open GaussianBarnesCanonicalPrefactorInverse (exponentF)
open GaussianBarnesCanonicalThirdLogarithmRows (center)
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaCanonicalExponent (constantF constant_regular gamma_regular)
open GaussianNameArithmetic (addF addData add_fast multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_symm)
open GaussianNameRingLaws (oneF one_fast)
open GaussianRationalHorner (qzero qadd qadd_canonical ofGaussian_canonical)
open GaussianRationalSyntheticDivision (qone qone_canonical qadd_congr qmul_zero_right)
open GaussianReciprocalHorner (qadd_commutative qadd_zero_right qmul_one_right)
open ConciseIPRA.PTm (zero)
open Syn
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "E" => exponentF
local notation "D" => GaussianGammaDigammaNative.nameF
local notation "C" => constantF
local notation "K" => coefficientF
local notation "disk" => GaussianBarnesCanonicalLogCofinal.source
local notation "d" => GaussianGammaDigammaNative.data

def baseData : PTm n := exponentOf qone qzero

def slopeF : PR 2 := GaussianNamedDifference.nameF D oneF

def slopeData (A B : PTm n) : PTm n := GaussianNamedDifference.data (d A B) zero

def nameF : PR 2 := addF E (multiplyF C slopeF)

def data (A B : PTm n) : PTm n :=
  addData baseData (multiplyData C slopeF (coordinate A B) (slopeData A B))

private theorem base_regular : Γ ⊢[PRAAx] pointCN E (baseData : PTm n) :=
  GaussianBarnesCanonicalPrefactorExponentDerivative.regular qone qzero

private theorem slope_regular (A B : PTm n) (hs : Γ ⊢[PRAAx] GaussianStirlingGammaLogarithm.source A B) :
    Γ ⊢[PRAAx] pointCN slopeF (slopeData A B) :=
  GaussianNamedDifference.name_regular _ _ _ _ (GaussianGammaDigammaNative.name_regular A B hs) (one_fast _)

theorem regular (A B : PTm n) (hs : Γ ⊢[PRAAx] GaussianStirlingGammaLogarithm.source A B) :
    Γ ⊢[PRAAx] pointCN nameF (data A B) :=
  add_fast _ _ _ _ base_regular (multiply_fast _ _ _ _ (constant_regular _) (slope_regular A B hs))

theorem prefactor_split (A B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] crossEquivalent E (addF E (multiplyF C K)) (prefactorData A B)
      (addData baseData (multiplyData C K (coordinate A B) coefficientData)) := by
  let c := coordinate A B
  let t := twicePoint (center A B) B
  let w : PTm n := qadd qone qone
  have _hc := constant_regular (Γ := Γ) c
  have _hU := GaussianBarnesCanonicalPrefactorExponentDerivative.regular (Γ := Γ) qzero w
  have _h0 := GaussianBarnesCanonicalPrefactorExponentDerivative.regular (Γ := Γ) qzero t
  have oneEntry := qmul_one_right c (ofGaussian_canonical (center A B) B hB)
  have twice : Γ ⊢[PRAAx] GaussianRationalHorner.qmul c w ≐ t :=
    (GaussianRationalCoefficientScaling.qmul_add c qone qone).eqTrans (qadd_congr oneEntry oneEntry)
  have _shift := scale_entries c qzero w qzero t (qmul_zero_right c) twice
  have _plus : Γ ⊢[PRAAx] crossEquivalent E (addF E E) (prefactorData A B)
      (addData baseData (exponentOf qzero t)) :=
    cross_symm _ _ _ _ (add_entries (Γ := Γ) qone qzero qzero t qone t (qadd_zero_right qone qone_canonical)
      ((qadd_commutative qzero t).eqTrans (qadd_zero_right t (qadd_canonical _ _))))
  have _hBase := base_regular (Γ := Γ)
  have _hCoeff := coefficient_regular (Γ := Γ)
  have _hBasis := GaussianBarnesCanonicalPositiveFirstLogarithmPrefactor.basis (Γ := Γ)
  ipra_name_ring

theorem cancel_gamma (A B : PTm n) (hs : Γ ⊢[PRAAx] GaussianStirlingGammaLogarithm.source A B) :
    Γ ⊢[PRAAx] crossEquivalent (addF K unscaledF) slopeF
      (addData coefficientData (unscaledData A B)) (slopeData A B) := by
  have _hg := gamma_regular (Γ := Γ) (n := n)
  have _hv := GaussianGammaDigammaNative.name_regular A B hs
  ipra_name_ring using [coefficientF, coefficientData, quadraticCoefficientF, quadraticCoefficientData,
    unscaledF, unscaledData, slopeF, slopeData]

theorem original_cross (A B R : PTm n) (hs : Γ ⊢[PRAAx] GaussianStirlingGammaLogarithm.source A B)
    (h : Γ ⊢[PRAAx] disk (center A B) R B) :
    Γ ⊢[PRAAx] crossEquivalent GaussianBarnesCanonicalPositiveFirstLogarithm.nameF nameF
      (GaussianBarnesCanonicalPositiveFirstLogarithm.data A B R) (data A B) := by
  have _hBase := base_regular (Γ := Γ)
  have _hK := coefficient_regular (Γ := Γ)
  have _hU := unscaled_regular A B hs
  have _hPre := prefactor_split A B hs.andE₂
  have _hSer := series_cross A B R hs h
  have _hCan := cancel_gamma A B hs
  ipra_name_ring using [GaussianBarnesCanonicalPositiveFirstLogarithm.nameF,
    GaussianBarnesCanonicalPositiveFirstLogarithm.data, scaledF, scaledData, nameF, data]

def explicitF : PR 2 := addF GaussianBarnesCanonicalFirstLogarithmConstant.nameF (multiplyF C slopeF)

def explicitData (A B : PTm n) : PTm n :=
  addData GaussianBarnesCanonicalFirstLogarithmConstant.data
    (multiplyData C slopeF (coordinate A B) (slopeData A B))

theorem explicit_cross (A B R : PTm n) (hs : Γ ⊢[PRAAx] GaussianStirlingGammaLogarithm.source A B)
    (h : Γ ⊢[PRAAx] disk (center A B) R B) :
    Γ ⊢[PRAAx] crossEquivalent GaussianBarnesCanonicalPositiveFirstLogarithm.nameF explicitF
      (GaussianBarnesCanonicalPositiveFirstLogarithm.data A B R) (explicitData A B) := by
  have _hOrig := original_cross A B R hs h
  have _hFixed : Γ ⊢[PRAAx] crossEquivalent E GaussianBarnesCanonicalFirstLogarithmConstant.nameF
      baseData GaussianBarnesCanonicalFirstLogarithmConstant.data :=
    GaussianBarnesCanonicalFirstLogarithmConstant.original_cross
  have _hSlope := slope_regular A B hs
  ipra_name_ring using [nameF, data, explicitF, explicitData]

theorem actual_Barnes_first_logarithm_digamma_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
    (let A := var 0; let B := var 1; let R := var 2
     (GaussianStirlingGammaLogarithm.source A B ⋏ disk (center A B) R B) ⟶
       crossEquivalent GaussianBarnesCanonicalPositiveFirstLogarithm.nameF explicitF
         (GaussianBarnesCanonicalPositiveFirstLogarithm.data A B R) (explicitData A B)) :=
  closeUniv 3 (.impI (explicit_cross _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂))

end LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalFirstLogarithmDigamma
