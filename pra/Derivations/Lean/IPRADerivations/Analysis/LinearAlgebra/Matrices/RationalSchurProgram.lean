import IPRADerivations.Combinatorics.WeightedTests.SpreadSchurCancellation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurCoefficients

/-! # A projected operator sum with two frame cutoffs

The scalar test only uses the two local denominators. The forward
and reverse tables may have different coordinate grids. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Analysis.SchurSum

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
  (Direction subst_shareDen subst_shareData)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalIndependentColumns (isometries)
open RationalMatrixAlgebra (matEq matMul)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {H m L Q Z N f w x D R : PTm n} {c F : PTm 2}

def program (s t : Direction n) (c F : PTm 2) (N f w x D R : PTm n) : SchurSum n :=
  ⟨c,F,s.body,t.body,N,w,x,s.args N f,t.args N f,s.den N*t.den N*D,R⟩

def liftDir (s : Direction n) : Direction (n+1) :=
  ⟨s.tag,s.addr,s.frame,s.cutoff,s.kernel,Syn.shift s.z,Syn.shift s.a,
    Syn.shift s.h,Syn.shift s.v,Syn.shift s.m,Syn.shift s.q⟩

def localPrices (s t : Direction n) (c : PTm 2) (N f w D R : PTm n) :=
  let i := var (n := n+1) 0
  let X := inst2 c i (Syn.shift w)
  let a := liftDir s
  let b := liftDir t
  Fm.all (lt i (Syn.shift N) ⟶
    le (a.divisor i (Syn.shift N)*b.divisor i (Syn.shift N)*Syn.shift D*pw (zabs (numeratorOf X)) two)
      (a.value i (Syn.shift f)*b.value i (Syn.shift f)*Syn.shift R*pw (denominatorOf X) two))

theorem from_local (s t : Direction n)
    (pos : Γ ⊢[PRAAx] le one D)
    (iso : Γ ⊢[PRAAx] isometries F H N m x)
    (coeff : Γ ⊢[PRAAx] localPrices s t c N f w D R)
    (eq : Γ ⊢[PRAAx] matEq (matMul (matMul L ((program s t c F N f w x D R).value m) m m m)
      Q m m m) Z m m) :
    Γ ⊢[PRAAx] (program s t c F N f w x D R).represents H m L Q Z := by
  refine of_prices _ (Common.one_le_mul _ _
    (Common.one_le_mul _ _ (s.den_pos N) (t.den_pos N)) pos) iso ?_ eq
  unfold prices
  dsimp only [program,Direction.den,Direction.args]
  ipra_enter [hi] using [subst_shareDen,subst_shareData]
  exact (liftDir s).price (liftDir t) hi (coeff.allOpen.wk.impE hi)

#print axioms from_local

end LeanProofs.IPRA.Analysis.SchurSum
