import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddMeshSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddModeDecay
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryOddAccuracy

/-! Fix the reciprocal prefix before freezing the root of π. Once its
cost W is known, the later grid pays W on every observation as well as
the spatial and reciprocal tails. All choices are terms of iPRA. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryOddSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open GaussianFourierOddPeriodizationTail (clockCost)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TwistThetaOddFejerFunding (modeFloor accuracyFloor panelFloor)
open TwistThetaOddMeshSchedule (blocks modes accuracy funded)
open TwistThetaOddModeDecay (cap)
open TwistThetaOddPeriodizedCofinalFourier (grid piClock)
open TwistThetaSqrtPiSnapshot (rootDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The prefix must extend the requested length S and pay its own tail. -/
def prefixLength (P S t : PTm n) : PTm n := succ (S+cap P (num 16)*unit t)

theorem prefix_guards (P S t : PTm n) :
    let F := prefixLength P S t
    Γ ⊢[PRAAx] le one F ⋏ le S F ⋏ le (cap P (num 16)*unit t) F :=
  .andI (Common.one_le_succ _) (.andI (le_trans (le_add_right _ _) (le_succ_self _))
    (le_trans (le_add_left _ _) (le_succ_self _)))

private theorem paid {W k : PTm n} (h : Γ ⊢[PRAAx] le (binaryLength W) k) :
    Γ ⊢[PRAAx] le W (unit k) :=
  le_trans (binary_length_correct W).andE₁ (unit_monotone h)

def snapshot (R W : PTm n) : PTm n := R+binaryLength W

theorem snapshot_guards (R W : PTm n) :
    let h := snapshot R W
    Γ ⊢[PRAAx] le R h ⋏ le W (rootDenominator h) ⋏ le W (unit h) := by
  intro h
  have fund : Γ ⊢[PRAAx] le W (unit h) := paid (le_add_left _ _)
  exact .andI (le_add_right _ _) (.andI
    (le_trans fund (unit_monotone (le_trans (le_succ_self h) (le_succ_self _)))) fund)

/-- Extra modes suppress the contribution of short Cesàro prefixes. -/
def count (P t F c d : PTm n) : PTm n :=
  blocks t c d (F+two*F*F*cap P (num 16)*unit t)

theorem count_guards (P t F c d : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    let j := count P t F c d
    let J := P*j
    Γ ⊢[PRAAx] le one j ⋏ le F J ⋏ le (two*F*F*cap P (num 16)*unit t) J ⋏ le (modeFloor t c d) J := by
  intro j J
  ipra_rcases modes P t c d (F+two*F*F*cap P (num 16)*unit t) hP as ⟨hj, hm, size⟩
  exact .andI hj (.andI (le_trans (le_add_right _ _) size) (.andI (le_trans (le_add_left _ _) size) hm))

def floor (K R W p q d J : PTm n) : PTm n :=
  K + (p+q+R) + (binaryLength W+binaryLength (clockCost d J))

private theorem clock_guards (K R W p q d J v : PTm n)
    (hv : Γ ⊢[PRAAx] le (floor K R W p q d J) v) :
    Γ ⊢[PRAAx] le p v ⋏ le q v ⋏ le R v ⋏ le W (unit v) ⋏ le (clockCost d J) (unit v) := by
  have times : Γ ⊢[PRAAx] le (p+q+R) v := le_trans (le_add_left _ _) (le_trans (le_add_right _ _) hv)
  have sums : Γ ⊢[PRAAx] le (p+q) v := le_trans (le_add_right _ _) times
  have costs : Γ ⊢[PRAAx] le (binaryLength W+binaryLength (clockCost d J)) v := le_trans (le_add_left _ _) hv
  exact .andI (le_trans (le_add_right _ _) sums) (.andI (le_trans (le_add_left _ _) sums)
    (.andI (le_trans (le_add_left _ _) times)
      (.andI (paid (le_trans (le_add_right _ _) costs)) (paid (le_trans (le_add_left _ _) costs)))))

/-- K and R come from the spatial prefix. W comes from the reciprocal
prefix and can be used on all three observations of the grid. -/
theorem grid_guards (t J c d x K R W p q : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hm : Γ ⊢[PRAAx] le (modeFloor t c d) J) :
    let B := floor K R W p q d J
    let a := accuracy t J c d B
    let M := panelFloor t a J c d
    let g := grid M a J c d x
    Γ ⊢[PRAAx] le (accuracyFloor t J c d) a ⋏ le K g.height ⋏ le (clockCost c g.height) (unit g.clock) ⋏
      le W (unit g.cutoff) ⋏ le W (unit (piClock a J c d x)) ⋏ le p g.clock ⋏ le q g.clock ⋏
      le R g.clock ⋏ le W (unit g.clock) ⋏ le (clockCost d J) (unit g.clock) := by
  intro B a M g
  ipra_rcases funded t J c d x B hd hm as ⟨enough, cut, height, pi, clock, tail⟩
  have heightFloor : Γ ⊢[PRAAx] le K B := le_trans (le_add_right _ _) (le_add_right _ _)
  have costFloor : Γ ⊢[PRAAx] le (binaryLength W) B := le_trans (le_add_right _ _) (le_add_left _ _)
  exact .andI enough (.andI (le_trans heightFloor height) (.andI tail
    (.andI (paid (le_trans costFloor cut)) (.andI (paid (le_trans costFloor pi))
      (clock_guards K R W p q d J g.clock clock)))))

#print axioms prefix_guards
#print axioms snapshot_guards
#print axioms count_guards
#print axioms grid_guards

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryOddSchedule
