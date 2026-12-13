import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassConductorDiscriminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassNativeRows

/-! The native row tests at an ordinary level need the split prime and size checks, local maps and the count comparison. The measured discriminant condition now follows at every rank. -/

set_option autoImplicit false
set_option maxHeartbeats 195000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction

open_ipra
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborCyclotomic (conductorLattice)
open SpreadNeighborSeries.Family.Regular (Structure)
open SpreadNeighborCoefficientCount (nativePayment nativeRows)

def traceRows (A : Program) (Y : Family) (Q : PTm 1) (B : Structure) (R P seed : PTm 1) (F G : PTm 2)
    (E radius K : PTm 1) (x Δ a k s : PTm n) :=
  let Z := conductorLattice Y Q
  let T := A.ordinaryTableAt Z R P seed
  let J := (A.marked Z).compiledProgram Z R P seed F G
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    let p := inst1 Y.split (pairT i (Syn.shift x))
    let f := inst1 Y.places (Syn.shift x)
    Primes.prime p ⋏ le (succ (num 4*f)) p ⋏
      J.localMaps Z.measured seed F G E i (Syn.shift x) ⋏
      nativePayment T Z.measured.compiled B radius K i (Syn.shift x) (Syn.shift Δ) (Syn.shift a))

theorem rows_of_level (A : Program) (Y : Family) (Q : PTm 1) (B : Structure)
    (R P seed : PTm 1) (F G : PTm 2) (E radius K : PTm 1) (x Δ a k s : PTm n)
    (hq : Γ ⊢[PRAAx] le one (inst1 Q x))
    (base : Γ ⊢[PRAAx] dvd (num 18480) (inst1 Q x))
    (width : Γ ⊢[PRAAx] inst1 Y.places x ≐ phi (inst1 Q x))
    (h : Γ ⊢[PRAAx] traceRows A Y Q B R P seed F G E radius K x Δ a k s) :
    Γ ⊢[PRAAx] nativeRows A (conductorLattice Y Q) B R P seed F G E radius K x Δ a k s := by
  ipra_enter [hj] with [hq,base,width] using [phi,subst_inst1,dvd]
  ipra_obtain ⟨hp,room,maps,pay⟩ := h.allOpen.wk.impE hj
  have u := lattice_guard Y Q (Syn.shift x) hq base width hp room
  exact .andI hp (.andI room (.andI u (.andI maps pay)))

#print axioms rows_of_level

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceReduction
