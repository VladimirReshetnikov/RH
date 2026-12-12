import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBoxTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDistinctRows

/-! A numeric lower count of the words in a centered box
replaces all trial programs, admissibility and separation tests.
The radius is arbitrary and may depend on the class. -/

set_option autoImplicit false
set_option maxHeartbeats 195000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborMetricProgram (chart)
open SpreadNeighborShellSampling (density)
open SpreadNeighborBox (trial check separated_box)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def boxRows (A : Program) (Z : Family) (R P seed : PTm 1) (F G : PTm 2)
    (E radius : PTm 1) (x D a k s : PTm n) :=
  let Y := Z.measured.compiled
  let K := chart Y R P
  let B := ((K.prepared Y A.channels seed).sized seed).compact
  let Q := SpreadNeighborBox.count (check B radius) radius Z.size
  let J := A.compiledProgram Z R P seed F G
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    let z := pairT i (Syn.shift x)
    let p := inst1 Z.split z
    let f := inst1 Z.places (Syn.shift x)
    Primes.prime p ⋏ le (succ (num 4*f)) p ⋏
      neg (rem (inst1 Z.measured.discriminant (Syn.shift x)) p ≐ zero) ⋏
      J.localMaps Z.measured seed F G E i (Syn.shift x) ⋏
      density B Q p i f (Syn.shift x) (Syn.shift D) (Syn.shift a))

def boxTable (A : Program) (Z : Family) (R P seed : PTm 1) :=
  let Y := Z.measured.compiled
  let K := chart Y R P
  ((K.prepared Y A.channels seed).sized seed).compact

theorem distinct_of_box (A : Program) (Z : Family) (R P seed : PTm 1) (F G : PTm 2)
    (E radius : PTm 1) (x D a k s : PTm n)
    (h : Γ ⊢[PRAAx] A.boxRows Z R P seed F G E radius x D a k s) :
    let B := A.boxTable Z R P seed
    let C := check B radius
    Γ ⊢[PRAAx] A.distinctRows Z R P seed F G E (trial C radius Z.size)
      (SpreadNeighborBox.count C radius Z.size) x D a k s := by
  intro B C
  refine .allI (.impI ?_)
  ipra_obtain ⟨hp,room,good,maps,b⟩ := h.allOpen.wk.impE Prf.hyp0
  exact .andI hp (.andI room (.andI good (.andI maps (.andI (separated_box B radius _) b))))

#print axioms distinct_of_box

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
