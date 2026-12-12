import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborFourierDensity

/-! Substitute the Fourier count at each rank. The remaining
lower bound is an inequality on computed finite sums. -/

set_option autoImplicit false
set_option maxHeartbeats 185000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborTraceFamily (Family)
open SpreadNeighborShellSampling (density)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fourierRows (A : Program) (Z : Family) (R P seed : PTm 1) (F G : PTm 2)
    (E radius : PTm 1) (x D a k s : PTm n) :=
  let B := A.ordinaryTableAt Z R P seed
  let Y := Z.measured.compiled.generated
  let Q := B.fourierCount Y radius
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

theorem ordinary_of_fourier (A : Program) (Z : Family) (R P seed : PTm 1) (F G : PTm 2)
    (E radius : PTm 1) (x D a k s : PTm n)
    (h : Γ ⊢[PRAAx] A.fourierRows Z R P seed F G E radius x D a k s) :
    Γ ⊢[PRAAx] A.ordinaryRows Z R P seed F G E radius x D a k s := by
  let B := A.ordinaryTableAt Z R P seed
  let Y := Z.measured.compiled.generated
  refine .allI (.impI ?_)
  ipra_obtain ⟨hp,room,good,maps,sys,b⟩ := h.allOpen.wk.impE Prf.hyp0
  exact .andI hp (.andI room (.andI good (.andI maps (.andI sys
    (B.density_of_fourier Y radius _ _ _ _ _ _ b)))))

#print axioms ordinary_of_fourier

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
