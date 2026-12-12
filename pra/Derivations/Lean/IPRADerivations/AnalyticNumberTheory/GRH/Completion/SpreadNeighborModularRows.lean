import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborModularMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborBoxDimension

/-! Transfer the family of weighted finite congruence counts to
the box rows consumed by the marked class comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 195000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborMetricProgram (chart)
open SpreadNeighborShellSampling (density)
open SpreadNeighborBox (congruences systems density_of_modular)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def modularRows (A : Program) (Z : Family) (R P seed : PTm 1) (F G : PTm 2)
    (E radius : PTm 1) (x D a k s : PTm n) :=
  let Y := Z.measured.compiled
  let K := chart Y R P
  let B := ((K.prepared Y A.channels seed).sized seed).compact
  let Q := SpreadNeighborBox.count (congruences B radius) radius Z.size
  let J := A.compiledProgram Z R P seed F G
  Fm.all (lt (var 0) (Syn.shift s) ⟶
    let i := Syn.shift k+var 0
    let z := pairT i (Syn.shift x)
    let p := inst1 Z.split z
    let f := inst1 Z.places (Syn.shift x)
    Primes.prime p ⋏ le (succ (num 4*f)) p ⋏
      neg (rem (inst1 Z.measured.discriminant (Syn.shift x)) p ≐ zero) ⋏
      J.localMaps Z.measured seed F G E i (Syn.shift x) ⋏
      systems B (pairT (succ i) (Syn.shift x)) ⋏
      density B Q p i f (Syn.shift x) (Syn.shift D) (Syn.shift a))

theorem box_of_modular (A : Program) (Z : Family) (R P seed : PTm 1) (F G : PTm 2)
    (E radius : PTm 1) (x D a k s : PTm n)
    (h : Γ ⊢[PRAAx] A.modularRows Z R P seed F G E radius x D a k s) :
    Γ ⊢[PRAAx] A.boxRows Z R P seed F G E radius x D a k s := by
  refine .allI (.impI ?_)
  ipra_obtain ⟨hp,room,good,maps,sys,b⟩ := h.allOpen.wk.impE Prf.hyp0
  exact .andI hp (.andI room (.andI good (.andI maps
    (density_of_modular (A.boxTable Z R P seed) radius _ _ _ _ _ _ sys b))))

#print axioms box_of_modular

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
