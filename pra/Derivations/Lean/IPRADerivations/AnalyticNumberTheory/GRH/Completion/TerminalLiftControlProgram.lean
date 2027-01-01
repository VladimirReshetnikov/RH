import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftColumnAddress
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftComputedScalar
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse

/-! # Constructing the lift controls at a query

The observation retains the query in the trace data. This lets one
program read the two radius terms and the ordering tables at every
edge. The first component of the edge supplies the current level.
The conjugate, direction and quadrature inputs may depend on both
class labels and the observation. Reduce the requested index to the
totient interval and attach the quadratic sample allowance at this
level to the weight parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.PermutationBlocks (key subst_key)
open LeanProofs.IPRA.Foundations.PermutationTables (compose subst_compose)
open FinalLevelPlaceCount (fullCount)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianRationalPolarSample (numerator denominator subst_numerator subst_denominator)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCofinalPlaces (fixedPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open ReducedResidues (unitAction label subst_unitAction subst_label)
open TerminalGainArchChain (subst_finalRank)
open TerminalGainArchRowReserve (finalRank)
open TerminalGainCofinalSource (data)
open TerminalLiftDiagramReader (controls subst_controls)
open TerminalLiftPayload.Family (observationInput info labelReader label_read)
open TerminalTraceGram (Data)

variable {n : ℕ} {Γ : List (Fm PTm 1)}

private def inverseLabel (v Q : PTm n) := PowerResidue.inv v Q

private theorem subst_inverseLabel {m : ℕ} (σ : Fin n → PTm m) (v Q : PTm n) :
    Syn.subst σ (inverseLabel v Q) = inverseLabel (Syn.subst σ v) (Syn.subst σ Q) :=
  ModularArithmetic.subst_inv σ v Q

def assemble (x m u j Q f A H a b k r c extra p xπ z : PTm n) :=
  let N := finalRank m (succ j) u
  let v := label Q (rem r f)
  let α := compose (unitAction Q v) A f
  let β := compose H (unitAction Q (inverseLabel v Q)) f
  let out := pairT (numerator a c (unit k)) (key (N*N) α β)
  let limit := pw (num 3) (x * pw (Q*(N*N) + one) two) + one
  controls k out (denominator b c (unit k)) extra p xπ (pairT limit z)

ipra_subst assemble [subst_inverseLabel,rem,subst_ap2]

def queryReader (a : PTm 1) := labelReader (Syn.shift a)

theorem query_read (d : Data 1) (A T t a W J R y i l h V e b : PTm 1) :
    Γ ⊢[PRAAx] inst2 (queryReader b) e (observationInput t a W J R y i l h V (info d A T (var 0))) ≐ b := by
  have fixed : inst2 (Syn.shift b) e (var 0) = b := subst_shift_unary b e
  have h' := label_read (Γ := Γ) d A T t a W J R y i l h V (var 0) e (Syn.shift b)
  rw [fixed] at h'
  exact h'

def controlProgram (s : Inputs) (x t D k : PTm 1) (r c extra p xπ z : PTm 2) :=
  let q := s.leftModulus
  let Q := conductor q x
  let places := fixedPlaces s x t
  let (a,b) := liftRadius s x t D k
  assemble (queryReader x) (queryReader (data s x t one zero).rank) (queryReader (auxiliaryRank x)) (fstT (var 0))
    (queryReader Q) (queryReader (fullCount q x)) (queryReader (diagramOrder q Q places))
    (queryReader (inverseOrder q Q places)) (queryReader a) (queryReader b) (queryReader k)
    r c extra p xπ z

def weightLimit (s : Inputs) (x t j : PTm 1) :=
  pw (num 3) (TerminalLiftVacuumRoom.cost s x t j x) + one

theorem control_read (s : Inputs) (x t D k : PTm 1) (r c extra p xπ z : PTm 2)
    (d : Data 1) (A T t₀ a₀ J R y i l h V e j : PTm 1) (hj : Γ ⊢[PRAAx] fstT e ≐ j) :
    let o := observationInput t₀ a₀ x J R y i l h V (info d A T (var 0))
    let run := fun P => inst2 P e o
    Γ ⊢[PRAAx] run (controlProgram s x t D k r c extra p xπ z) ≐
      liftControls s x t D j k (rem (run r) (fullCount s.leftModulus x)) (run c)
        (run extra) (run p) (run xπ) (pairT (weightLimit s x t j) (run z)) := by
  intro o run
  have read (b : PTm 1) : Γ ⊢[PRAAx] Syn.subst ![e,o] (queryReader b) ≐ b :=
    query_read d A T t₀ a₀ x J R y i l h V e b
  simp only [run,controlProgram,inst2,subst_assemble,subst_fstT,Syn.subst_var,Matrix.cons_val_zero]
  ipra_rw [hj,read x,read (data s x t one zero).rank,read (auxiliaryRank x),read (conductor s.leftModulus x),
    read (fullCount s.leftModulus x),
    read (diagramOrder s.leftModulus (conductor s.leftModulus x) (fixedPlaces s x t)),
    read (inverseOrder s.leftModulus (conductor s.leftModulus x) (fixedPlaces s x t)),
    read (liftRadius s x t D k).1,read (liftRadius s x t D k).2,read k]
    using [subst_assemble]

#print axioms subst_assemble
#print axioms query_read
#print axioms control_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
