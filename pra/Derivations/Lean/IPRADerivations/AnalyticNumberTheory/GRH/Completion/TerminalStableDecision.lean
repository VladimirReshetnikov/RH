import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableCharged

/-! The trace-pairing pivot test decides existence of an invariant local lattice without a bound on its basis. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalLatticeSource (integers subst_integers)
open TerminalLatticeBlocks (satisfiesMonic ascending subst_ascending)
open TerminalLatticeSpan (extend nonsingular representation subst_monic)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalIndexedCompanion (unit subst_unit companion subst_companion)
open TerminalLatticeCyclic (local_generator replace_product initial_prefix exact_moments integer_rank annihilates)
open TerminalIndexSplit (chargedAction subst_chargedAction charged_central charged_matrix charged_vector
  vectorWitness arithmeticTable arithmetic_at primeRectangle sourceOperator)
open TerminalLatticeDescent (settled limit bounded)
open TerminalTraceRecovery (hankel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (s : SourceData) (τ h r : PTm 1) (a : Data 1)

def deadline (p x : PTm n) :=
  let m := scalarAt a.degree x
  limit p (hankel (scalarAt (arithmeticTable a) x) m) m

theorem decides (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (i : Γ ⊢[PRAAx] integers (scalarAt a.modulus x) (scalarAt a.degree x))
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test (scalarAt a.modulus x) (scalarAt a.degree x)) :
    let Y := chargedAction s τ h r a p x
    let m := scalarAt a.degree x
    Γ ⊢[PRAAx] Fm.iff (admits p Y m) (settled p Y m (deadline a p x)) := by
  intro Y m
  refine .andI ?_ (.impI (of_settled _ _ _ _ hp.wk .hyp0))
  ipra_enter [w] with [hp,hm,i,rank]
  have b := rectangle s τ h r a p x hp hm i w
  have t := TerminalIndexSplit.rectangle_moments s τ h r a (arithmeticTable a) p x
    (sourceOperator (scalarAt a.modulus x) m) m hm hm
    (by rw [arithmetic_at]; exact integer_rank _ _ hm i rank)
    (by rw [arithmetic_at]; exact initial_prefix _ _ _ _ (exact_moments _ _ i))
    (by
      rw [show scalarAt a.F x = TerminalCrossScalar.rows (scalarAt a.modulus x) m from
        TerminalCrossScalar.subst_rows (fun _ => x) _ _]
      exact annihilates _ _ hm) b
  exact bounded _ _ _ _ hp hm t.andE₁ t.andE₂

#print axioms decides

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStable
