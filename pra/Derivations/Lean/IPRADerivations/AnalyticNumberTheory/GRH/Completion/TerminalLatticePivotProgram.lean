import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotColumns

/-! Produce the basis at each exceptional prime by a single binary
primitive recursive program. The stopping time may depend on the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (scalarOne)
open RationalPrimeValuation (ratio)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalIndexEffective (request)
open TerminalIndexedCompanion (unit)
open TerminalIndexedMatrix (lift)
open TerminalLatticeSpan (scaled single representation extend nonsingular monic gainPos gainNeg gain_at)
open TerminalLatticeSlope (test)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalWeightedPair (atInput)
open TerminalLatticeDescent (run subst_run settled limit subst_limit bounded horizon floorTest finish)
open TerminalStandardBasis (simple exceptions chosen)
open private subst_cost from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeDirectProgram
variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData) (P τ h r : PTm 1)

variable (a : Data 1) (g v J : PTm 2)

def chargedAction (p x : PTm n) :=
  dilate (directCost s τ h r p x) (scalarAt (a.A r) x) (scalarAt a.degree x)

ipra_subst chargedAction [subst_dilate,subst_cost,subst_scalarAt]

def pivotProgram : PTm 2 :=
  run (var 0) (chargedAction s τ h r a (var 0) (var 1)) (scalarAt a.degree (var 1)) J

theorem pivotProgram_at (p x : PTm n) :
    inst2 (pivotProgram s τ h r a J) p x =
      run p (chargedAction s τ h r a p x) (scalarAt a.degree x) (inst2 J p x) := by
  simp only [inst2,pivotProgram,subst_run,subst_chargedAction,subst_scalarAt,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

def pivotNeeded (N x : PTm n) :=
  let z := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      (var 0) z (scalarAt (a.A r) z) (scalarAt a.degree z)) ⟶
    settled (var 0) (chargedAction s τ h r a (var 0) z) (scalarAt a.degree z) (inst2 J (var 0) z))

def pivotChoice :=
  chosen s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
    (a.A r) a.degree (pivotProgram s τ h r a J)

theorem all_pivot (N x : PTm n)
    (ht : Γ ⊢[PRAAx] pivotNeeded s P τ h r a g v J N x) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat v) (a.A r) a.degree
      (pivotChoice s P τ h r a g v J) N x := by
  refine TerminalStandardBasis.reduce _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
  dsimp only [exceptions]
  ipra_enter [hi,hp,bad]
  rw [pivotProgram_at]
  exact settled_columns s P τ h r (a.auxiliary r) g v _ _ _ _ _ hp
    (((ht.allOpen.wk.wk.wk.impE hi).impE hp).impE bad)

#print axioms pivotProgram_at
#print axioms all_pivot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
