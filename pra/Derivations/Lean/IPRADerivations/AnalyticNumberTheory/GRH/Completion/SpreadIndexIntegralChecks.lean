import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedIndex

/-! # Local index data for lifts integral on the whole ramified lattice

Use the identity level map and a zero-precision augmentation. This
special case needs no exceptional denominator allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalCyclicAction (onIntegralRamified onGenerated_of_integral onRamified_of_integral
  onPreimage_of_clear)
open RationalLocalClearing (clearCost cost_integral colClearMat_integral)
open RationalLocalModuleLength (modLen)
open RationalLocalOptimalCarry (integralRect_transpose)
open RationalLocalSharpMinors (integralRect_augMat)
open RationalMatrixAlgebra (identityMat integralRect_identityMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p H V F T m s d f : PTm n}

def identityLevel (I : Index n) (s : PTm n) : LevelMap n :=
  ⟨identityMat s, identityMat s, s, zero, succ I.a, zero⟩

def identityAugmentation (s : PTm n) : Augmentation n := ⟨s, identityMat s, zero⟩

theorem identity_level_checks (I : Index n) (f s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (steps : Γ ⊢[PRAAx] le one (I.steps*I.b)) :
    Γ ⊢[PRAAx] levelChecks I (identityLevel I s) p f s := by
  dsimp only [levelChecks,identityLevel]
  have free : Γ ⊢[PRAAx] le (clearCost p (identityMat s) s s) zero :=
    le_congr (cost_integral _ _ _ _ hp (integralRect_identityMat _ _ hp)).eqSymm (.eqRefl _) (zero_le _)
  have fit : Γ ⊢[PRAAx] le (one * I.a) (I.steps * I.b * succ I.a) :=
    Common.mul_le_mul steps (le_succ_self _)
  exact .andI (Common.one_le_succ _) (.andI (le_congr (mul_zero _).eqSymm (.eqRefl _) (zero_le _))
    (.andI fit (.andI free free)))

theorem identity_kernel (p s : PTm n) :
    Γ ⊢[PRAAx] kernelLength (identityAugmentation s) p s ≐ zero := by
  dsimp only [kernelLength,identityAugmentation,modLen]
  exact le_antisymm (le_congr (.eqRefl _) (mul_zero s) (Common.monus_le_self _ _)) (zero_le _)

theorem integral_checks (I : Index n) (hp : Γ ⊢[PRAAx] prime p)
    (steps : Γ ⊢[PRAAx] le one (I.steps*I.b))
    (h : Γ ⊢[PRAAx] onIntegralRamified p H V F T m s d f) :
    Γ ⊢[PRAAx] checks I (identityLevel I s) (identityAugmentation s) p H V F T m s d f := by
  have localLevel := identity_level_checks I f s hp steps
  have entry := integralRect_identityMat p s hp
  have aug := integralRect_transpose _ _ _ _ (integralRect_augMat p (identityMat s) s s zero hp entry)
  have pre := onRamified_of_integral hp
    (colClearMat_integral p (levelMap (identityLevel I s) s) s s hp) h
  unfold checks
  refine .andI (.impI (Prf.andI localLevel (onPreimage_of_clear hp pre)).wk) ?_
  refine .impI (.andI (.impI ?_) (.impI h.wk.wk))
  exact .andI entry.wk.wk (.andI (le_congr (identity_kernel _ _).eqSymm (.eqRefl _) (zero_le _))
    (onGenerated_of_integral hp aug h).wk.wk)

#print axioms identity_level_checks
#print axioms identity_kernel
#print axioms integral_checks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
