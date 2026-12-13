import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceBudget

/-! One computed grid for all exceptional-prime columns.
Only proximity of the positively indexed, rescaled complex sums
is left, with no separate numerical or local-trace hypotheses. -/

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

def readingNeeded (N x k : PTm n) :=
  let z := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w)
      (var 0) z (scalarAt (a.A r) z) (scalarAt a.degree z)) ⟶
    readingTest s τ h r a (var 0) z (Syn.shift k))

theorem finite_short (N x k : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (int : Γ ⊢[PRAAx] integers (scalarAt a.modulus x) (scalarAt a.degree x))
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test (scalarAt a.modulus x) (scalarAt a.degree x))
    (hk : Γ ⊢[PRAAx] le (readingBudget s τ h r a N x) k)
    (b : Γ ⊢[PRAAx] readingNeeded s P τ h r a g w N x k) :
    Γ ⊢[PRAAx] shortNeeded s P τ h r a g w N x := by
  unfold shortNeeded
  ipra_enter [hi,hp,bad] with [hm,int,rank,hk] using [subst_scalarAt,subst_integers,subst_readingBudget]
  ipra_scope p sh Δ shifting [x,k,N]
  have e := ((b.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  exact short_of_reading s τ h r a p x' k' hp hm int rank
    (le_trans (reading_paid s τ h r a p N' x' hi) hk) e

theorem reading_columns (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (int : Γ ⊢[PRAAx] integers (scalarAt a.modulus x) (scalarAt a.degree x))
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test (scalarAt a.modulus x) (scalarAt a.degree x))
    (b : Γ ⊢[PRAAx] readingNeeded s P τ h r a g w N x (readingBudget s τ h r a N x)) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (observationProgram a (arithmeticTable a)))) N x :=
  short_columns _ _ _ _ _ _ _ _ _ _ hm int rank
    (finite_short _ _ _ _ _ _ _ _ _ _ _ hm int rank (le_refl _) b)

#print axioms finite_short
#print axioms reading_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
