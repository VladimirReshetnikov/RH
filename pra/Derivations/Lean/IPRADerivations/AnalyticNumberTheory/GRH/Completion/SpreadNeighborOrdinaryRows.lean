import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborOrdinaryDensity

/-! Fix all targets from the reference vector. The maps on
marked lattices still use the stored ambient forms, but at each
rank the remaining numerical bound counts the ordinary system. -/

set_option autoImplicit false
set_option maxHeartbeats 185000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborMetricProgram (chart)
open SpreadNeighborShellSampling (density)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ordinaryTableAt (A : Program) (Z : Family) (R P seed : PTm 1) :=
  let Y := Z.measured.compiled
  let K := chart Y R P
  (K.prepared Y (A.marked Z).channels seed).sized seed

def ordinaryRows (A : Program) (Z : Family) (R P seed : PTm 1) (F G : PTm 2)
    (E radius : PTm 1) (x D a k s : PTm n) :=
  let B := A.ordinaryTableAt Z R P seed
  let Y := Z.measured.compiled.generated
  let Q := B.naturalCount Y radius
  let J := (A.marked Z).compiledProgram Z R P seed F G
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    let z := pairT i (Syn.shift x)
    let p := inst1 Z.split z
    let f := inst1 Z.places (Syn.shift x)
    Primes.prime p ⋏ le (succ (num 4*f)) p ⋏
      neg (rem (inst1 Z.measured.discriminant (Syn.shift x)) p ≐ zero) ⋏
      J.localMaps Z.measured seed F G E i (Syn.shift x) ⋏
      B.integralClasses Y (pairT (succ i) (Syn.shift x)) ⋏
      density B.compact Q p i f (Syn.shift x) (Syn.shift D) (Syn.shift a))

theorem box_of_ordinary (A : Program) (Z : Family) (R P seed : PTm 1) (F G : PTm 2)
    (E radius : PTm 1) (x D a k s : PTm n)
    (hf : Γ ⊢[PRAAx] le one (inst1 Z.places x))
    (h : Γ ⊢[PRAAx] A.ordinaryRows Z R P seed F G E radius x D a k s) :
    Γ ⊢[PRAAx] (A.marked Z).boxRows Z R P seed F G E radius x D a k s := by
  let B := A.ordinaryTableAt Z R P seed
  let Y := Z.measured.compiled.generated
  ipra_enter [hj] with [hf] using [subst_inst1]
  ipra_obtain ⟨hp,room,good,maps,sys,b⟩ := h.allOpen.wk.impE hj
  have v := B.ordinary_density Y rfl rfl rfl radius _ (Syn.shift k+var 0) _ (Syn.shift x) _ _ hf sys b
  exact .andI hp (.andI room (.andI good (.andI maps v)))

#print axioms box_of_ordinary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
