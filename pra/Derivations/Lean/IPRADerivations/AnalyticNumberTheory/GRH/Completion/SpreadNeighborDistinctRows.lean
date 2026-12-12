import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDistinctSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSampleDimension

/-! Supply the decoder of the sampled mass comparison at
all stages. Distinctness only refers to the represented vectors. -/

set_option autoImplicit false
set_option maxHeartbeats 195000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborMetricProgram (chart)
open SpreadNeighborShellSampling (separated density decoder counted)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def distinctRows (A : Program) (Z : Family) (R P seed : PTm 1) (F G : PTm 2)
    (E : PTm 1) (U Q : PTm 2) (x D a k s : PTm n) :=
  let Y := Z.measured.compiled
  let K := chart Y R P
  let B := ((K.prepared Y A.channels seed).sized seed).compact
  let J := A.compiledProgram Z R P seed F G
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    let z := pairT i (Syn.shift x)
    let p := inst1 Z.split z
    let f := inst1 Z.places (Syn.shift x)
    Primes.prime p ⋏ le (succ (num 4*f)) p ⋏
      neg (rem (inst1 Z.measured.discriminant (Syn.shift x)) p ≐ zero) ⋏
      J.localMaps Z.measured seed F G E i (Syn.shift x) ⋏
      separated B U Q (pairT (succ i) (Syn.shift x)) ⋏
      density B Q p i f (Syn.shift x) (Syn.shift D) (Syn.shift a))

theorem trial_of_distinct (A : Program) (Z : Family) (R P seed : PTm 1) (F G : PTm 2)
    (E : PTm 1) (U Q : PTm 2) (x D a k s : PTm n)
    (h : Γ ⊢[PRAAx] A.distinctRows Z R P seed F G E U Q x D a k s) :
    Γ ⊢[PRAAx] A.trialRows Z R P seed F G E U (decoder U Q Z.size) Q x D a k s := by
  refine .allI (.impI ?_)
  ipra_obtain ⟨hp,room,good,maps,distinct,b⟩ := h.allOpen.wk.impE Prf.hyp0
  exact .andI hp (.andI room (.andI good (.andI maps (.andI (counted distinct) b))))

#print axioms trial_of_distinct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
