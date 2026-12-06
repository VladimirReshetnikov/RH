import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFractionalCenteredBound
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderFractionalPowerEnvelope

/-! At a dyadic sample, the original later harmonic mesh is divisible
by its denominator. The enclosing integer bound therefore transfers
to the same exact centered smoothed remainder at the dyadic point. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderDyadicCutoffBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeModelGuard (totient_positive)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (positive_product)
open PrimeRemainderFractionalCenteredBound
  (fractionalDen fractionalPos fractionalNeg fractional_remainder_against_ceiling integer_readback)
open PrimeRemainderFractionalPowerEnvelope (interpolated_power_budget)
open PrimeRemainderHarmonicBound (SmoothingData remainderDen remainderPos remainderNeg)
open PrimeRemainderWindowIntegerSmoothing (atCutoff)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Taking the next integer quotient puts the sample in a half-open
unit interval, including when the sample itself is integral. -/
def rightCutoff (a b : PTm n) : PTm n := succ (quo a b)

theorem right_cutoff_bounds (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    let k := rightCutoff a b
    Γ ⊢[PRAAx] le one k ⋏ le a (k*b) ⋏ le (k*b) (a+b) := by
  intro k
  let p := quo a b
  have denom : Γ ⊢[PRAAx] b ≐ succ (pred b) := RationalIntegerNormalization.positive_form hb
  have upper : Γ ⊢[PRAAx] le a (k*b) :=
    le_congr (.eqRefl _) (mul_comm b k) (le_of_lt (Division.lt_mul_succ_quo denom))
  have gap : Γ ⊢[PRAAx] le (k*b) (a+b) :=
    le_congr ((mul_comm k b).eqTrans (mul_succ b p)).eqSymm (.eqRefl _)
      (add_le_add_right b (Division.mul_quo_le denom))
  exact .andI (Common.one_le_succ p) (.andI upper gap)

/-- The actual stored harmonic mesh is a positive multiple of the
chosen dyadic sample denominator as soon as its log clock reaches it. -/
def meshFactor (p v : PTm n) : PTm n := num 4*unit (monus p v)

theorem dyadic_mesh_factor (p v : PTm n) (h : Γ ⊢[PRAAx] le v p) :
    Γ ⊢[PRAAx] le one (meshFactor p v) ⋏
      (GammaEulerConstantName.mesh p ≐ unit v*meshFactor p v) := by
  let t := monus p v
  have read : Γ ⊢[PRAAx] unit p ≐ unit v*unit t :=
    (congrAp2 powF (eq_add_of_le h) (.eqRefl two)).eqTrans (pw_add two v t)
  exact .andI (positive_product _ _ (Common.one_le_succ (num 3)) (unit_positive t))
    ((congrMul (.eqRefl (num 4)) read).eqTrans (by unfold meshFactor; dsimp only [t]; ipra_ring))

/-- Transfer the original integer near power estimate to a dyadic
sample at least one. The needed ceiling and mesh multiple are computed
from the sample and the original log clock. -/
theorem dyadic_fractional_power_budget (data : SmoothingData) (a v p j x cneg cpos : PTm n)
    (ha : Γ ⊢[PRAAx] le (unit v) a) (hp : Γ ⊢[PRAAx] le v p)
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.modulus x))
    (mesh : Γ ⊢[PRAAx] scalarAt data.mesh x ≐ GammaEulerConstantName.mesh p) :
    let b := unit v
    let k := rightCutoff a b
    let g := atCutoff data
    let y := pairT k x
    let D := remainderDen g y
    let E := monus (remainderPos g y cneg) (remainderNeg g y cpos)
    let m := meshFactor p v
    let R := monus (fractionalPos data a b k x cneg) (fractionalNeg data a b m x cpos)
    let Q := fractionalDen data a x
    let t := succ j
    let w := two*t
    (Γ ⊢[PRAAx] le k (scalarAt data.cutoff x)) →
    (Γ ⊢[PRAAx] le (pw k t*pw E w) (pw D w*k)) →
    (Γ ⊢[PRAAx] le (pw a j*pw R w) (pw b j*pw (two*Q) w)) := by
  intro b k g y D E m R Q t w hK near
  have hb := unit_positive (Γ := Γ) v
  have cut := right_cutoff_bounds a b hb
  have factor := dyadic_mesh_factor p v hp
  have meshRead : Γ ⊢[PRAAx] scalarAt data.mesh x ≐ b*m := mesh.eqTrans factor.andE₂
  have moved := fractional_remainder_against_ceiling data a b m k x cneg cpos meshRead factor.andE₁ ha hq
    cut.andE₂.andE₁ cut.andE₂.andE₂ hK
  have hDen := (integer_readback data b m k x cneg cpos meshRead).andE₁
  have V := positive_product k (fact k) cut.andE₁ (GammaEulerMesh.factorial_positive k)
  have hD : Γ ⊢[PRAAx] le one D := le_congr (.eqRefl _) hDen.eqSymm
    (positive_product _ _ (positive_product _ _ (totient_positive _ hq) V) (GammaEulerMesh.factorial_positive _))
  exact interpolated_power_budget a b k E D R Q j hb ha cut.andE₁ hD cut.andE₂.andE₁ near moved

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderDyadicCutoffBound
