import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionLocalScalar

/-! Add an eventual lower bound on the packed cutoff. The extra guard holds throughout an interval whenever its lower endpoint pays the bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianExponentialReference (unit_monotone)
open SignedGammaWindowSelection.Grid (scalarAt)
open NearRowsCofinal (cutoffCoordinate)
open NearRowsMeshTransfer (interval)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem shifted_dyadic (j d : PTm n) :
    Γ ⊢[PRAAx] le d (unit (j + d)) :=
  le_trans (le_trans (le_succ_self _) (RationalClosure.succ_le_two_pow _))
    (unit_monotone (le_add_left _ _))

theorem eventual_interval (G : Fm PTm 1) (k : PTm 1) (j L x : PTm n)
    (floor : Γ ⊢[PRAAx] le (scalarAt k x) (unit j))
    (guards : Γ ⊢[PRAAx] interval G j L x) :
    Γ ⊢[PRAAx] interval (G ⋏ le (scalarAt k (sndT (var 0))) cutoffCoordinate) j L x := by
  ipra_enter [lo,hi] with [floor] using [subst_unit]
  simp only [SignedGammaWindowSelection.Grid.subst_scalarAt] at floor
  have a := (guards.allOpen.wk.wk.impE lo).impE hi
  refine .andI a ?_
  exact le_congr (NearRowsBlockGrid.agree_lift k (var 0) (Syn.shift x)).eqSymm
    (NearRowsBlockGrid.cutoff_coordinate_at (var 0) (Syn.shift x)).eqSymm (le_trans floor lo)

theorem combine_guards (G H P : Fm PTm 1) (h : [G,H] ⊢[PRAAx] P) :
    [G ⋏ H] ⊢[PRAAx] P :=
  ((Prf.impI (Prf.impI h)).ofNil.impE Prf.hyp0.andE₂).impE Prf.hyp0.andE₁

#print axioms shifted_dyadic
#print axioms eventual_interval
#print axioms combine_guards

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
