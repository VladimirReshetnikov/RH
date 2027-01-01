import IPRADerivations.Combinatorics.HookProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeCofinalMargin

/-! # Hook product for the terminal branching diagram

In `New.Data.exists_isBranchingMap` the target rank is `k+m*(5r+1)-1`
and the height threshold is `k`. In the leading wedge of
`New.GL.exists_smul_weylKernel_mul_eq_toPoly` the first `k-1` rows
are removed. Thus the remaining positive heights are `i+1` for
`i < pred (m*(5r+1))`. Their multiplicities are the old counts at
height `k+i`, common to all places. Each place contributes a separate
hook product.

This bounds the classical hook product. Identifying it with the Fock
pairing used by the integral map, or proving integrality independently,
is a separate representation-theoretic step. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Combinatorics.HookProduct (boxes size_at hooks subst_hooks positive copies_bound)
open FinalLevelPlaceCount (fullCount full_count_eq)
open PrimeRemainderAdmissibleRanks (auxiliaryRank nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data placeCount_positive)
open TerminalRateHeckeBudget (cofinal_rank_bounds)
open private boxRow row from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchBoxes

variable {n : ℕ} {Γ : List (Fm PTm n)}

def flatMultiplicity : PTm 2 := columns (var 1) (var 0)

def hookMultiplier (m r f : PTm n) :=
  pw (hooks flatMultiplicity (pred (m*(num 5*r+one))) r) f

ipra_subst hookMultiplier [subst_hooks,pw]

theorem flat_at (i r : PTm n) :
    inst2 flatMultiplicity i r = columns r i := by simp [flatMultiplicity,inst2,subst_columns]

theorem flat_boxes (k m r f : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le (f * boxes flatMultiplicity (pred (m*(num 5*r+one))) r) (tallBoxes k m r f) := by
  refine mul_le_mul_left f (sum_le_params _ boxRow _ _ _ ?_)
  ipra_enter [_hi] with [hk]
  rw [size_at,flat_at]
  exact le_congr (.eqRefl _) (row _ _ _).eqSymm
    (mul_le_mul_right _ (le_congr (by ipra_ring) (.eqRefl _) (add_le_add₂ hk (le_refl _))))

theorem hook_positive (m r f : PTm n) :
    Γ ⊢[PRAAx] le one (hookMultiplier m r f) :=
  pw_one_le (positive _ _ _) f

theorem hook_bound (k m r f L : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (hf : Γ ⊢[PRAAx] le one f) (hL : Γ ⊢[PRAAx] le one L)
    (budget : Γ ⊢[PRAAx] le (tallBoxes k m r f) L) :
    Γ ⊢[PRAAx] le (hookMultiplier m r f * hookMultiplier m r f) (squaredCost L) := by
  have cap : Γ ⊢[PRAAx] le (hookMultiplier m r f) (pw L L) :=
    copies_bound _ _ hf hL (le_trans (flat_boxes k m r f hk) budget)
  have cube := le_trans cap (le_base_pw (Common.one_le_succ two))
  exact le_congr (.eqRefl _) (Common.pw_two _).eqSymm (Common.mul_le_mul cube cube)

variable {Δ : List (Fm PTm 1)} (s : Inputs) (x t B : PTm 1)

def branchHook := hookMultiplier (nearRank x) (auxiliaryRank x) (fullCount s.leftModulus x)

theorem hook_expense (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Δ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Δ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (hB : Δ ⊢[PRAAx] le one B) :
    Δ ⊢[PRAAx] le one (branchHook s x) ⋏ le (branchHook s x * branchHook s x) (expense s x t B) := by
  have hk := (cofinal_rank_bounds s x t B zero srcF srcG (le_trans (le_add_right _ _) large) hB).andE₁
  have fp := placeCount_positive s x t B zero srcF.andE₁
  have h := cofinal s x t B zero srcF srcG six large hB
  have cost := hook_bound _ _ _ _ _ hk fp h.andE₂.andE₁ h.andE₁
  have full := full_count_eq s.leftModulus x srcF.andE₁ six
  refine .andI (hook_positive _ _ _) ?_
  unfold branchHook hookMultiplier
  ipra_rw [full]
  exact cost

#print axioms subst_hookMultiplier
#print axioms flat_at
#print axioms flat_boxes
#print axioms hook_positive
#print axioms hook_bound
#print axioms hook_expense

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
