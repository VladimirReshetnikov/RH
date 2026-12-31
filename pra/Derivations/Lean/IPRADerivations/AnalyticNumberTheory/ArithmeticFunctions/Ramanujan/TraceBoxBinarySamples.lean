import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxBinaryCharacter

/-! # Exact agreement of root samples for two trace calculations

Even before the approximation bound applies, common denominators
and equal bits force the two calls to the root program to use the
same arguments. The evaluation precision is arbitrary. -/

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox

open_ipra
open GRH.CharacterRootObservation (rootSample subst_rootSample)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sameTraceSamples (A B G : QBody) (f h : ZB) (M L N P T d C u v g x y p : PTm n) :=
  let H := traceDenominator d C P * two
  let a := movedTrace A G f h M L N T u g x y
  let b := movedTrace B G f h M L N T v g x y
  rootSample p H (remainder (-a) H) ≐ rootSample p H (remainder (-b) H) ⋏
    rootSample p H (remainder a H) ≐ rootSample p H (remainder b H)

theorem same_trace_samples (p : PTm n)
    {A B G : QBody} {f h : ZB} {M L N P T d C u v g x y bit r s : PTm n}
    (a : Γ ⊢[PRAAx] binaryCharacter A G f h M L N P T d C u g x y bit r s)
    (b : Γ ⊢[PRAAx] binaryCharacter B G f h M L N P T d C v g x y bit r s) :
    Γ ⊢[PRAAx] sameTraceSamples A B G f h M L N P T d C u v g x y p := by
  have lift {i j H : PTm n} (e : Γ ⊢[PRAAx] i ≐ j) :
      Γ ⊢[PRAAx] rootSample p H i ≐ rootSample p H j := by
    ipra_rw [e] using [subst_rootSample]
  have l := a.andE₁.andE₂
  have r := b.andE₁.andE₂
  exact .andI (lift (l.andE₁.eqTrans r.andE₁.eqSymm)) (lift (l.andE₂.eqTrans r.andE₂.eqSymm))

#print axioms same_trace_samples

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
