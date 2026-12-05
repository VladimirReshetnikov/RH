import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalNegativeRate
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalActiveMeshEntry
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderVariableFiniteEulerName

/-! Choose the prime entry and root precision from the finite cutoff
cap and fine physical mesh. The coarse geometric denominator can
then be chosen arbitrarily late. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalEntrySchedule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRootAdequacySchedule (binary_power_budget)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrimeRemainderDirectTwistedColumn (twistCost)
open PrimeRemainderRationalNegativeRate (factorCost literalFactorCost)
open PrimeRemainderRationalRateGap (nodeGapCost)
open PrimeRemainderVariableFiniteEulerName (realRootClock)
open RetainedVaryingEulerCutoffClock (clock_accepts_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def entryError (C : PTm n) : PTm n := num 5*(num 8*C)+binaryLength C*(twistCost+two)

def entryPrecision (r C : PTm n) : PTm n := r+binaryLength (C*entryError C)

def rootPrice (b C e : PTm n) : PTm n := (pw C b*b)*(two*pw (unit e) b)

def rootPrecision (b C e : PTm n) : PTm n := binaryLength (rootPrice b C e)

def coarseEntryPrice (A Q i H e : PTm n) : PTm n :=
  let m := Q+A*i
  let E := nodeGapCost A i
  let R := m+E
  let B := R*(Q*(Q*R))+Q*E+m*m
  (A*H*B+m*A)*(two*pw (unit e) (A*Q))

def coarseFloor (A Q T H e : PTm n) : PTm n :=
  A + (coarseEntryPrice A Q T H e + (unit e*literalFactorCost A T +
    (A*unit e + (A*nodeGapCost A T)*unit e)))

private theorem node_gap_cost_mono (A i T : PTm n) (hi : Γ ⊢[PRAAx] le i T) :
    Γ ⊢[PRAAx] le (nodeGapCost A i) (nodeGapCost A T) := by
  let C := num 3*A*A+A
  change Γ ⊢[PRAAx] le ((i*(i*(two*A)))*(C+A)+i*C) ((T*(T*(two*A)))*(C+A)+T*C)
  exact add_le_add₂ (mul_le_mul_right (C+A) (Common.mul_le_mul hi (mul_le_mul_right (two*A) hi)))
    (mul_le_mul_right C hi)

private theorem negative_cost_mono (A i T : PTm n) (hi : Γ ⊢[PRAAx] le i T) :
    Γ ⊢[PRAAx] le (literalFactorCost A i) (literalFactorCost A T) := by
  let c := one+A*i
  let C := one+A*T
  let e := nodeGapCost A i
  let E := nodeGapCost A T
  let F := A*A
  have ec : Γ ⊢[PRAAx] le e E := node_gap_cost_mono A i T hi
  have cc : Γ ⊢[PRAAx] le c C := add_le_add_left one (mul_le_mul_left A hi)
  change Γ ⊢[PRAAx] le (factorCost A c e F) (factorCost A C E F)
  exact add_le_add₂ ec (Common.mul_le_mul cc
    (add_le_add₂ ec (add_le_add_left F (mul_le_mul_left A (add_le_add₂ ec cc)))))

private theorem entry_price_mono (A Q i T H e : PTm n) (hi : Γ ⊢[PRAAx] le i T) :
    Γ ⊢[PRAAx] le (coarseEntryPrice A Q i H e) (coarseEntryPrice A Q T H e) := by
  have m := add_le_add_left Q (mul_le_mul_left A hi)
  have E := node_gap_cost_mono A i T hi
  have R := add_le_add₂ m E
  have B := add_le_add₂ (add_le_add₂ (Common.mul_le_mul R (mul_le_mul_left Q (mul_le_mul_left Q R)))
    (mul_le_mul_left Q E)) (Common.mul_le_mul m m)
  exact mul_le_mul_right (two*pw (unit e) (A*Q)) (add_le_add₂ (mul_le_mul_left (A*H) B) (mul_le_mul_right A m))

/-- Pay the actual number of active rows from the fixed cutoff cap,
independently of the coarse geometric denominator. -/
theorem entry_precision_payment (r C X : PTm n) (hX : Γ ⊢[PRAAx] le X C) :
    Γ ⊢[PRAAx] le ((X*entryError C)*unit r) (unit (entryPrecision r C)) :=
  le_trans (mul_le_mul_right (unit r) (mul_le_mul_right (entryError C) hX))
    (binary_power_budget (C*entryError C) r)

/-- The same later root floor pays all actual retained integers and
every positive mesh increment of this fine vertex row. -/
theorem root_precision_payment (b C e X floor p m : PTm n)
    (h : Γ ⊢[PRAAx] le (rootPrecision b C e) floor) :
    Γ ⊢[PRAAx] le (rootPrice b C e) (unit (realRootClock X floor p b m)) := by
  have accepted := clock_accepts_floor (Γ := Γ) X (floor+p) p (b+m) b zero zero b
  exact le_trans (binary_length_correct (rootPrice b C e)).andE₁
    (pw_le_pw_exp Common.one_le_two (le_trans h (le_trans (le_add_right floor p) accepted)))

/-- One independently later coarse denominator pays the positive
root input, negative suffix, and inverse mass uniformly over the
entire fixed fine mesh. -/
theorem coarse_floor_payments (A Q i T H e S : PTm n) (hi : Γ ⊢[PRAAx] le i T)
    (hQ : Γ ⊢[PRAAx] le one Q) (hS : Γ ⊢[PRAAx] le (coarseFloor A Q T H e) S) :
    Γ ⊢[PRAAx] le A (S*Q) ⋏ le (coarseEntryPrice A Q i H e) (succ S) ⋏
      le (unit e*literalFactorCost A i) S ⋏ le (A*unit e) (succ S) ⋏
      le ((A*nodeGapCost A i)*unit e) S := by
  let B := coarseEntryPrice A Q T H e
  let C := unit e*literalFactorCost A T
  let D := A*unit e
  let E := (A*nodeGapCost A T)*unit e
  have tail : Γ ⊢[PRAAx] le (B+(C+(D+E))) S := le_trans (le_add_left _ _) hS
  have last : Γ ⊢[PRAAx] le (C+(D+E)) S := le_trans (le_add_left _ _) tail
  have endPair : Γ ⊢[PRAAx] le (D+E) S := le_trans (le_add_left _ _) last
  have hA : Γ ⊢[PRAAx] le A S := le_trans (le_add_right _ _) hS
  have hSQ : Γ ⊢[PRAAx] le S (S*Q) :=
    le_congr (Common.mul_one_right S) (.eqRefl _) (mul_le_mul_left S hQ)
  have entry := le_trans (entry_price_mono A Q i T H e hi)
    (le_trans (le_add_right _ _) (le_trans tail (le_succ_self S)))
  have negative := le_trans (mul_le_mul_left (unit e) (negative_cost_mono A i T hi))
    (le_trans (le_add_right _ _) last)
  have lead : Γ ⊢[PRAAx] le D (succ S) :=
    le_trans (le_add_right _ _) (le_trans endPair (le_succ_self S))
  have inverseMonotone := mul_le_mul_right (unit e) (mul_le_mul_left A (node_gap_cost_mono A i T hi))
  have inverse := le_trans inverseMonotone (le_trans (le_add_left _ _) endPair)
  exact .andI (le_trans hA hSQ) (.andI entry (.andI negative (.andI lead inverse)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalEntrySchedule
