import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceConverse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceFinite

/-! Above the computed floor, one grid can replace any other.
This gives the converse for all the actual nonsimple primes
without a compatibility hypothesis between labellings. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalLatticeSource (integers subst_integers finiteCost subst_finiteCost
  positiveReadings subst_positiveReadings finite_positive)
open TerminalTraceRecovery (hankel subst_hankel)
open TerminalLatticeDescent (limit subst_limit)
open TerminalStandardBasis (simple)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2)

theorem reading_of_short (p x k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (int : Γ ⊢[PRAAx] integers (scalarAt a.modulus x) (scalarAt a.degree x))
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test (scalarAt a.modulus x) (scalarAt a.degree x))
    (hk : Γ ⊢[PRAAx] le (readingCost s τ h r a p x) k)
    (w : Γ ⊢[PRAAx] shortTest s τ h r a p x) :
    Γ ⊢[PRAAx] readingTest s τ h r a p x k := by
  unfold shortTest chargedAction at w
  unfold readingCost at hk
  unfold readingTest
  rw [show scalarAt (a.A r) x = RationalMonicScalarNorm.multiplicationMatrix
        (scalarAt a.F x) (scalarAt (a.H r) x) (scalarAt a.degree x) from
        RationalMonicScalarNorm.subst_multiplicationMatrix (fun _ => x) _ _ _] at w
  rw [show scalarAt (a.H r) x = TerminalCorrectedElement.element
        (scalarAt a.F x) (scalarAt a.D x) (scalarAt a.G x) (scalarAt a.Z x)
        (scalarAt a.degree x) (scalarAt (a.auxiliary r) x) from
        TerminalStandardCutoff.subst_element (fun _ => x) _ _ _ _ _ _,
      show scalarAt a.F x = TerminalCrossScalar.rows (scalarAt a.modulus x) (scalarAt a.degree x) from
        TerminalCrossScalar.subst_rows (fun _ => x) _ _] at hk w ⊢
  exact TerminalLatticeSource.readings_of_positive _ _ _ _ _ _ _ _ _ _ hp hm int rank hk w

theorem short_finite (N x k : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (int : Γ ⊢[PRAAx] integers (scalarAt a.modulus x) (scalarAt a.degree x))
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test (scalarAt a.modulus x) (scalarAt a.degree x))
    (hk : Γ ⊢[PRAAx] le (readingBudget s τ h r a N x) k)
    (b : Γ ⊢[PRAAx] shortNeeded s P τ h r a g w N x) :
    Γ ⊢[PRAAx] readingNeeded s P τ h r a g w N x k := by
  unfold readingNeeded
  ipra_enter [hi,hp,bad] with [hm,int,rank,hk] using [subst_scalarAt,subst_integers,subst_readingBudget]
  ipra_scope p sh Δ shifting [x,k,N]
  have e := ((b.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  exact reading_of_short s τ h r a p x' k' hp hm int rank
    (le_trans (reading_paid s τ h r a p N' x' hi) hk) e

theorem change_budget (N x k l : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (int : Γ ⊢[PRAAx] integers (scalarAt a.modulus x) (scalarAt a.degree x))
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test (scalarAt a.modulus x) (scalarAt a.degree x))
    (hk : Γ ⊢[PRAAx] le (readingBudget s τ h r a N x) k)
    (hl : Γ ⊢[PRAAx] le (readingBudget s τ h r a N x) l)
    (b : Γ ⊢[PRAAx] readingNeeded s P τ h r a g w N x k) :
    Γ ⊢[PRAAx] readingNeeded s P τ h r a g w N x l :=
  short_finite _ _ _ _ _ _ _ _ _ _ _ hm int rank hl
    (finite_short _ _ _ _ _ _ _ _ _ _ _ hm int rank hk b)

#print axioms reading_of_short
#print axioms short_finite
#print axioms change_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
