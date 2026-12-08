import IPRADerivations.Analysis.Barnes.FunctionalEquations.Hyperfactorial.Named.GaussianBarnesCanonicalNamedHyperfactorial
import IPRADerivations.Analysis.Gamma.EulerProducts.LogGamma.Recurrence.GaussianLogGammaEulerNamedRecurrence
import IPRADerivations.Analysis.Gamma.FunctionalEquations.Recurrence.GaussianNamedGammaHalfShift
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! # The hyperfactorial exponent recurrence on actual regular names -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalNamedHyperfactorialExponentStep

open_ipra
open GaussianBarnesCanonicalNamedHyperfactorial (exponentF exponentData exponent_regular)
open GaussianBarnesCanonicalOrdinaryUpperGrowth (minusOne)
open GaussianEulerNamedShiftInput (shiftF shiftData)
open GaussianLogGammaEulerNamed (source)
open GaussianNameArithmetic (addF addData multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent)
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianNamedGammaHalfShift (constant_sum)
open GaussianRationalHorner (qadd qzero)
open GaussianRationalSyntheticDivision (qone)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "L" => GaussianLogGammaEulerNamed.nameF
local notation "Ld" => GaussianLogGammaEulerNamed.data
local notation "T" => GaussianRightHalfPlaneLogarithmNamed.nameF
local notation "Td" => GaussianRightHalfPlaneLogarithmNamed.data

def stepExponentF (f : PR 2) : PR 2 := multiplyF f (T f)
def stepExponentData (f : PR 2) (x M R : PTm n) : PTm n := multiplyData f (T f) x (Td x M R)
def incrementF (f : PR 2) : PR 2 := addF (L f) (stepExponentF f)
def incrementData (f : PR 2) (x M R : PTm n) : PTm n := addData (Ld x M R) (stepExponentData f x M R)
def totalF (f : PR 2) : PR 2 := addF (exponentF f) (incrementF f)
def totalData (f : PR 2) (x M R : PTm n) : PTm n := addData (exponentData f x M R) (incrementData f x M R)

private theorem unit_sum : Γ ⊢[PRAAx] qadd (qone : PTm n) minusOne ≐ qzero := by
  ipra_gauss_eq using [minusOne, qone, GaussianRationalReciprocal.qone]

theorem shifted_center_is_input (f : PR 2) (x : PTm n) (hx : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] crossEquivalent (addF (shiftF f) constantF) f (addData (shiftData x) minusOne) x := by
  dsimp only [shiftF, shiftData]
  ipra_name_ring with [hx, constant_sum (Γ := Γ) (qone : PTm n) minusOne qzero unit_sum]

theorem restored_center (f : PR 2) (x : PTm n) (hx : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] crossEquivalent (shiftF (addF f constantF)) f (shiftData (addData x minusOne)) x := by
  dsimp only [shiftF, shiftData]
  ipra_name_ring with [hx, constant_sum (Γ := Γ) (minusOne : PTm n) qone qzero
    ((GaussianReciprocalHorner.qadd_commutative _ _).eqTrans unit_sum)]

theorem logarithm_sum (f : PR 2) (x M R S : PTm n) (h : Γ ⊢[PRAAx] source f x M R)
    (hS : Γ ⊢[PRAAx] le (GaussianNamedRightHalfPlane.radius (shiftF f) (shiftData x)) S) :
    Γ ⊢[PRAAx] crossEquivalent (L (shiftF f)) (addF (L f) (T f)) (Ld (shiftData x) M S)
      (addData (Ld x M R) (Td x M R)) := by
  have hlShift := GaussianLogGammaEulerNamed.name_regular (shiftF f) (shiftData x) M S
    (GaussianLogGammaEulerShiftedChart.shift_source f x M R S h hS)
  have hrec := GaussianLogGammaEulerNamedRecurrence.recurrence f x M R S h hS
  dsimp only [GaussianLogGammaEulerNamedRecurrence.nameF,
    GaussianLogGammaEulerNamedRecurrence.data] at hrec
  ipra_name_ring with [hlShift, GaussianLogGammaEulerNamed.name_regular f x M R h,
    GaussianRightHalfPlaneLogarithmNamed.name_regular f x M R h, hrec]

theorem step_exponent_regular (f : PR 2) (x M R : PTm n) (h : Γ ⊢[PRAAx] source f x M R) :
    Γ ⊢[PRAAx] pointCN (stepExponentF f) (stepExponentData f x M R) :=
  multiply_fast _ _ _ _ h.andE₁.andE₁ (GaussianRightHalfPlaneLogarithmNamed.name_regular f x M R h)

theorem exponent_step (f : PR 2) (x M R S : PTm n) (h : Γ ⊢[PRAAx] source f x M R)
    (hS : Γ ⊢[PRAAx] le (GaussianNamedRightHalfPlane.radius (shiftF f) (shiftData x)) S) :
    Γ ⊢[PRAAx] crossEquivalent (exponentF (shiftF f)) (totalF f) (exponentData (shiftF f) (shiftData x) M S)
      (totalData f x M R) := by
  have hx := h.andE₁.andE₁
  have hlShift := GaussianLogGammaEulerNamed.name_regular (shiftF f) (shiftData x) M S
    (GaussianLogGammaEulerShiftedChart.shift_source f x M R S h hS)
  have hlog := logarithm_sum f x M R S h hS
  have hsum := constant_sum (Γ := Γ) (qone : PTm n) minusOne qzero unit_sum
  dsimp only [shiftF, shiftData] at hlShift hlog
  dsimp only [exponentF, exponentData, totalF, totalData, incrementF, incrementData,
    stepExponentF, stepExponentData, shiftF, shiftData]
  ipra_name_ring with [hx, hlShift, GaussianLogGammaEulerNamed.name_regular f x M R h,
    GaussianRightHalfPlaneLogarithmNamed.name_regular f x M R h, hsum, hlog]

theorem actual_original_named_Barnes_hyperfactorial_exponent_step_closed (f : PR 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 4
      (let x := var 0; let M := var 1; let R := var 2; let S := var 3
       source f x M R ⟶ le (GaussianNamedRightHalfPlane.radius (shiftF f) (shiftData x)) S ⟶
         crossEquivalent (exponentF (shiftF f)) (totalF f) (exponentData (shiftF f) (shiftData x) M S)
          (totalData f x M R)) :=
  closeUniv 4 (.impI (.impI (exponent_step f _ _ _ _ Prf.hyp0.wk Prf.hyp0)))

end LeanProofs.IPRA.Analysis.GaussianBarnesCanonicalNamedHyperfactorialExponentStep
