import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSampleChanges
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartIntegral
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedStandardMass

/-! # One weight tolerance for all tests on a sample list

Matching deep codes control the original residue, every standard
cell and every selected cell on a scaled lattice. Entries assigned
zero weight after replacement require no congruence. -/

set_option autoImplicit false
set_option maxHeartbeats 1370000
set_option maxRecDepth 27200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalFiniteSum (near subst_near uniformError)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B K W H V : PTm 2}
  {p a m N y w z u T i L x X r j : PTm n}

theorem sampleChanges.coarse (j : PTm n) (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le one T)
    (h : Γ ⊢[PRAAx] sampleChanges K W H V p a m N y w z u (succ N * T)) :
    Γ ⊢[PRAAx] near (coarseIntegral K W p m N y w j) (coarseIntegral H V p m N z u j) T := by
  have hd := Common.one_le_mul _ _ (Common.one_le_succ N) ht
  apply uniformError.bound ht
  unfold uniformError
  ipra_enter [hi] with [hp,hd,h] using [Fermat.subst_prime,subst_sampleChanges,subst_near,
    subst_inst2,subst_coarseArgs]
  ipra_scope k _ _ shifting [p,a,m,y,w,z,u,j]
  exact near.congr (coarseTerms_at K W p' m' y' w' j' k).eqSymm
    (coarseTerms_at H V p' m' z' u' j' k).eqSymm
    (sampleChange.residue j' hp hd (deepDepth_pos a') (sampleChanges.atIndex h hi))

theorem sampleChanges.standard (j : PTm n) (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le one T)
    (h : Γ ⊢[PRAAx] sampleChanges K W H V p a m N y w z u (succ N * T)) :
    Γ ⊢[PRAAx] near (standardMass K W p a m N y w j) (standardMass H V p a m N z u j) T := by
  have hd := Common.one_le_mul _ _ (Common.one_le_succ N) ht
  apply uniformError.bound ht
  unfold uniformError
  ipra_enter [hi] with [hp,hd,h] using [Fermat.subst_prime,subst_sampleChanges,subst_near,
    subst_inst2,subst_pairT,subst_standardArgs]
  ipra_scope k _ _ shifting [p,a,m,N,y,w,z,u,j]
  exact near.congr (standardTerms_at K W p' a' m' N' y' w' j' k).eqSymm
    (standardTerms_at H V p' a' m' N' z' u' j' k).eqSymm
    (sampleChange.residue j' hp hd (le_add_left _ a') (sampleChanges.atIndex h hi))

theorem sampleChanges.cell (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le one T)
    (hit : Γ ⊢[PRAAx] chartHit F G B p a m L x X i r j)
    (h : Γ ⊢[PRAAx] sampleChanges K W H V p a m N y w z u (succ N * T)) :
    Γ ⊢[PRAAx] near (cellMass K W p a m (fstT r) N y w j)
      (cellMass H V p a m (fstT r) N z u j) T := by
  have hd := Common.one_le_mul _ _ (Common.one_le_succ N) ht
  refine near.congr (cellMass_selectedTerms K W p a m (fstT r) N y w j).eqSymm
    (cellMass_selectedTerms H V p a m (fstT r) N z u j).eqSymm (uniformError.bound ht ?_)
  unfold uniformError
  ipra_enter [hi] with [hp,hd,hit,h] using [Fermat.subst_prime,subst_sampleChanges,subst_chartHit,
    subst_near,subst_inst2,subst_pairT,subst_sampleArgs,subst_fstT]
  ipra_scope k _ _ shifting [p,a,m,r,y,w,z,u,j]
  exact near.congr (selectedTerms_at K W p' a' m' (fstT r') y' w' j' k).eqSymm
    (selectedTerms_at H V p' a' m' (fstT r') z' u' j' k).eqSymm
    (sampleChange.cell hp hd hit (sampleChanges.atIndex h hi))

#print axioms sampleChanges.coarse
#print axioms sampleChanges.standard
#print axioms sampleChanges.cell

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
