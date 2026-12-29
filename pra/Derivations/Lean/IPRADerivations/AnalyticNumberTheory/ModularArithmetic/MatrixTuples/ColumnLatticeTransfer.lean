import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnLatticeComparison
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSampleMassChanges
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalUniformDistance

/-! # Stability of the lattice comparison under sample replacement

The two cell masses may both change. Allow a quarter of the target
tolerance for each change and for the original comparison.
A single bound on the input weights works for all records. -/

set_option autoImplicit false
set_option maxHeartbeats 1230000
set_option maxRecDepth 25800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open PackedRectangle (sampleChanges subst_sampleChanges pieceLimit subst_pieceLimit
  pieceModulus subst_pieceModulus subst_size subst_pieceResidue subst_chartHit subst_cellMass
  subst_standardMass orbitMinimum subst_orbitMinimum)
open RationalFiniteSum (near subst_near)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B K W H V : PTm 2}
  {p a m L x N y w z u T i r : PTm n}

theorem matchedCells.replace (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le one T)
    (old : Γ ⊢[PRAAx] matchedCells F G B K W p a m L x N y w i r (two*(two*T)))
    (h : Γ ⊢[PRAAx] sampleChanges K W H V p a m N y w z u (succ N * (two*(two*T)))) :
    Γ ⊢[PRAAx] matchedCells F G B H V p a m L x N z u i r T := by
  have hd := Common.one_le_two_mul _ (Common.one_le_two_mul _ ht)
  unfold matchedCells
  ipra_enter [hj,hit] with [hp,ht,hd,old,h] using [Fermat.subst_prime,subst_matchedCells,
    subst_sampleChanges,subst_size,subst_pieceModulus,subst_chartHit,subst_pieceResidue,
    subst_fstT,subst_near,subst_cellMass,subst_standardMass,subst_orbitMinimum]
  ipra_scope j _ _ shifting [p,a,m]
  exact near.transport ht (sampleChanges.cell hp hd hit h) (matchedCells.atIndex old hj hit)
    (sampleChanges.standard (orbitMinimum (pieceModulus p' a') m' j) hp hd h)

theorem latticeComparison.replace (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le one T)
    (old : Γ ⊢[PRAAx] latticeComparison F G B K W p a m L x N y w (two*(two*T)))
    (h : Γ ⊢[PRAAx] sampleChanges K W H V p a m N y w z u (succ N * (two*(two*T)))) :
    Γ ⊢[PRAAx] latticeComparison F G B H V p a m L x N z u T := by
  unfold latticeComparison
  ipra_enter [hv] with [hp,ht,h] using [Fermat.subst_prime,subst_sampleChanges,
    subst_pieceLimit,subst_matchedCells,subst_ap2]
  have e := old.allOpen.wk.impE hv
  simp only [Syn.shift,PTm.subst_mul,InductTactics.subst_two] at e
  exact matchedCells.replace hp ht e h

#print axioms matchedCells.replace
#print axioms latticeComparison.replace

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
