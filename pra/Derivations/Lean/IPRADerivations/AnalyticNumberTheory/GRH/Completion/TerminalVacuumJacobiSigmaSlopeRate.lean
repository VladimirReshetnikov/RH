import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSlopeProduct

/-! Control the rotating origin quotient. All three tolerances
are set before selecting the displacement denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 390000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeRate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianFastValueCut (exponent name_canonical)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (qone)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumJacobiNamedLattice (phaseF)
open TerminalVacuumJacobiSigmaSlopePhase (spin spin_close spin_bound)
open TerminalVacuumJacobiSigmaSlopeProduct (product innerF inner inner_close)
open TerminalVacuumJacobiSignedGeometry (size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "rotRadius" => TerminalVacuumJacobiSigmaSlopePhase.radius
local notation "baseRadius" => TerminalVacuumJacobiSigmaUnweightedRate.radius
local notation "baseClock" => TerminalVacuumJacobiSigmaUnweightedRate.clock

abbrev targetF := multiplyF phaseF innerF

def target (m d H : PTm n) (a b u v : ZT n) :=
  multiplyData phaseF innerF (spin m a b u v) (inner m d H a b)

def cost (d : PTm n) :=
  pw (num 3) (num 8)*(two*one+TerminalVacuumJacobiSigmaWeightDecay.cost (one+d))+
    TerminalVacuumJacobiSigmaWeightPhase.cost

def bits (d t : PTm n) := t+binaryLength (cost d*unit t)
def radius (d H t : PTm n) (u v : ZT n) :=
  let p := bits d t
  p+rotRadius p u v+baseRadius d H p
def clock (m d H t : PTm n) (a b : ZT n) :=
  let p := bits d t
  p+baseClock m d H p a b

theorem target_close (m d H t j : PTm n) (a b u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d) (hH : Γ ⊢[PRAAx] le one H)
    (step : Γ ⊢[PRAAx] le one (size a b))
    (small : Γ ⊢[PRAAx] le (unit (radius d H t u v)*size a b) m)
    (late : Γ ⊢[PRAAx] le (clock m d H t a b) j) :
    Γ ⊢[PRAAx] distanceBounded (ap2 targetF j (target m d H a b u v)) qone one (unit t) := by
  let p := bits d t
  let k := exponent (multiplyModulus phaseF innerF (spin m a b u v) (inner m d H a b)) j
  have hk : Γ ⊢[PRAAx] le (p+baseClock m d H p a b) k := le_trans late (le_add_right _ _)
  have hp := le_trans (le_add_right _ _) hk
  have floor (q : PTm n) (h : Γ ⊢[PRAAx] le q (radius d H t u v)) :
      Γ ⊢[PRAAx] le (unit q*size a b) m := le_trans (mul_le_mul_right _ (unit_monotone h)) small
  have rot := spin_close m p k a b u v hm
    (floor _ (le_trans (le_add_left _ _) (le_add_right _ _))) hp
  have pair := inner_close m d H p k a b hm hd hH step
    (floor _ (le_trans (le_add_right _ _) (le_add_right _ _))) (floor _ (le_add_left _ _))
    hp (le_trans (le_add_left _ _) hk)
  have paid : Γ ⊢[PRAAx] le (cost d*unit t) (one*unit p) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm
      (le_trans (binary_length_correct _).andE₁ (unit_monotone (le_add_left _ _)))
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive p) (unit_positive t) paid
    (product phaseF innerF _ _ j _ _ _ p (name_canonical _ _ _ _) (spin_bound _ _ _ _ _ _ hm) rot pair)

#print axioms target_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaSlopeRate
