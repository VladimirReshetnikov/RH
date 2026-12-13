import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourcePositive

/-! A single primitive recursive budget for every exceptional prime.
The corrected element and the arithmetic Hankel tables determine
the horizon before the labelled grid is computed. -/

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

open private subst_cost from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeDirectProgram

def readingHorizon (p x : PTm n) :=
  limit p (hankel (scalarAt (arithmeticTable a) x) (scalarAt a.degree x)) (scalarAt a.degree x)

def readingCost (p x : PTm n) :=
  finiteCost p (directCost s τ h r p x) (scalarAt a.modulus x)
    (scalarAt (a.H r) x) (scalarAt a.degree x) (readingHorizon a p x)

def readingTest (p x k : PTm n) :=
  positiveReadings p (directCost s τ h r p x) (scalarAt a.modulus x)
    (scalarAt (a.H r) x) (scalarAt a.degree x) (readingHorizon a p x) k

def readingProgram : PTm 2 := readingCost s τ h r a (var 0) (var 1)
def readingBudget (N x : PTm n) := ap2 (sumF (readingProgram s τ h r a)) N x

ipra_subst readingHorizon [subst_scalarAt,subst_hankel,subst_limit]
ipra_subst readingCost [subst_cost,subst_scalarAt,subst_readingHorizon,subst_finiteCost]
ipra_subst readingTest [subst_cost,subst_scalarAt,subst_readingHorizon,subst_positiveReadings]
ipra_subst readingBudget

theorem reading_paid (p N x : PTm n) (hi : Γ ⊢[PRAAx] lt p N) :
    Γ ⊢[PRAAx] le (readingCost s τ h r a p x) (readingBudget s τ h r a N x) := by
  have e : inst2 (readingProgram s τ h r a) p x = readingCost s τ h r a p x := by
    simp only [inst2,readingProgram,subst_readingCost,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [← e]
  exact term_le_sum _ hi

theorem short_of_reading (p x k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (int : Γ ⊢[PRAAx] integers (scalarAt a.modulus x) (scalarAt a.degree x))
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test (scalarAt a.modulus x) (scalarAt a.degree x))
    (hk : Γ ⊢[PRAAx] le (readingCost s τ h r a p x) k)
    (w : Γ ⊢[PRAAx] readingTest s τ h r a p x k) :
    Γ ⊢[PRAAx] shortTest s τ h r a p x := by
  unfold shortTest chargedAction
  unfold readingCost at hk
  unfold readingTest at w
  rw [show scalarAt (a.A r) x = RationalMonicScalarNorm.multiplicationMatrix
        (scalarAt a.F x) (scalarAt (a.H r) x) (scalarAt a.degree x) from
        RationalMonicScalarNorm.subst_multiplicationMatrix (fun _ => x) _ _ _]
  rw [show scalarAt (a.H r) x = TerminalCorrectedElement.element
        (scalarAt a.F x) (scalarAt a.D x) (scalarAt a.G x) (scalarAt a.Z x)
        (scalarAt a.degree x) (scalarAt (a.auxiliary r) x) from
        TerminalStandardCutoff.subst_element (fun _ => x) _ _ _ _ _ _,
      show scalarAt a.F x = TerminalCrossScalar.rows (scalarAt a.modulus x) (scalarAt a.degree x) from
        TerminalCrossScalar.subst_rows (fun _ => x) _ _] at hk w ⊢
  exact finite_positive _ _ _ _ _ _ _ _ _ _ hp hm int rank hk w

#print axioms reading_paid
#print axioms short_of_reading

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
