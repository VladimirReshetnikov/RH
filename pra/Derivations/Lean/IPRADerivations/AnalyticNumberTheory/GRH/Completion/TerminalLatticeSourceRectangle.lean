import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourcePivot

/-! Replacing the labelled observations by the fixed integral
companion preserves every exceptional-prime rectangle, in both
directions. The test uses only the Hankel matrix of the table. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalLatticeSource (integers observed_agreement observed_limit)
open TerminalTraceRecovery (hankel subst_hankel)
open TerminalLatticeDescent (limit subst_limit subst_run)
open TerminalLatticeJoint (rectangle localTrace subst_localTrace)
open TerminalStandardBasis (at_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2) (u : PTm 1)

theorem same_rectangles (T U : PTm 1) (N x A d : PTm n)
    (e : Γ ⊢[PRAAx] hankel (scalarAt T x) (scalarAt a.degree x) ≐
      hankel (scalarAt U x) (scalarAt a.degree x))
    (b : Γ ⊢[PRAAx] rectangleNeeded s P τ h r a g w T N x A d) :
    Γ ⊢[PRAAx] rectangleNeeded s P τ h r a g w U N x A d := by
  unfold rectangleNeeded
  ipra_enter [hi,hp,bad] with [e] using [subst_hankel,subst_scalarAt]
  have c := ((b.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  unfold primeRectangle rectangle at c ⊢
  ipra_rw [e] at c using [subst_limit,subst_localTrace]
  exact c

theorem observed_hankel (x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (int : Γ ⊢[PRAAx] integers (scalarAt a.modulus x) (scalarAt a.degree x))
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test (scalarAt a.modulus x) (scalarAt a.degree x)) :
    Γ ⊢[PRAAx] hankel (scalarAt (observedTable a u) x) (scalarAt a.degree x) ≐
      hankel (scalarAt (arithmeticTable a) x) (scalarAt a.degree x) := by
  rw [observedTable_at,arithmetic_at]
  exact (observed_agreement _ _ _ hm int rank).andE₁

theorem arithmetic_of_observed (N x A d : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (int : Γ ⊢[PRAAx] integers (scalarAt a.modulus x) (scalarAt a.degree x))
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test (scalarAt a.modulus x) (scalarAt a.degree x))
    (b : Γ ⊢[PRAAx] rectangleNeeded s P τ h r a g w (observedTable a u) N x A d) :
    Γ ⊢[PRAAx] rectangleNeeded s P τ h r a g w (arithmeticTable a) N x A d :=
  same_rectangles _ _ _ _ _ _ _ _ _ _ _ _ _ _ (observed_hankel a u x hm int rank) b

theorem observed_of_arithmetic (N x A d : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (int : Γ ⊢[PRAAx] integers (scalarAt a.modulus x) (scalarAt a.degree x))
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test (scalarAt a.modulus x) (scalarAt a.degree x))
    (b : Γ ⊢[PRAAx] rectangleNeeded s P τ h r a g w (arithmeticTable a) N x A d) :
    Γ ⊢[PRAAx] rectangleNeeded s P τ h r a g w (observedTable a u) N x A d :=
  same_rectangles _ _ _ _ _ _ _ _ _ _ _ _ _ _ (observed_hankel a u x hm int rank).eqSymm b

#print axioms arithmetic_of_observed
#print axioms observed_of_arithmetic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
