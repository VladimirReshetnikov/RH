import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceKernelNumerator
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianSignedDivisibility

/-! # Divisibility of the signed trace action

The image of a signed column under the trace kernel vanishes modulo
D precisely when each of the original arithmetic numerators has
scalar residue zero. The modulus D can differ from the conductor P. -/

set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Analysis
open GRH.SpreadNeighborCyclotomic (coded)
open GRH.TerminalVacuumZetaCoordinate (numerator subst_data)
open GRH.SpreadNeighborIntegralResidue (holds subst_holds)
open GaussianSignedDivisibility (holds_of_zero zero_of_holds)
open GaussianRationalFiniteSum (subst_sum)
open LeanProofs.IPRA.ZB (action actionArgs testDiv)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst readsColumn [coded,ZB.val,GaussianSignedScalar.subst_signed,
  subst_inst2,Syn.shift_subst,Syn.subst_shift]

def numeratorsZero (f : PTm 2) (P N x D : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    holds (numerator f (Syn.shift P) (var 0) (Syn.shift N) (Syn.shift x)) (Syn.shift D) zero)

ipra_subst numeratorsZero [Syn.shift_subst,Syn.subst_shift,subst_holds,numerator,subst_sum,subst_data]

theorem numerators_zero_at (f : PTm 2) (P N x D k : PTm n)
    (h : Γ ⊢[PRAAx] numeratorsZero f P N x D) (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] holds (numerator f P k N x) D zero := by
  unfold numeratorsZero at h
  ipra_elim h at k with [hk] using [subst_holds,numerator,subst_sum,subst_data]

theorem numerator_holds (f : PTm 2) (b : ZB) (P k N x y D : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hN : Γ ⊢[PRAAx] le N P)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] readsColumn f b N x y)
    (t : Γ ⊢[PRAAx] le one (testDiv (action traceKernel b) N (actionArgs N P y) D))
    (hk : Γ ⊢[PRAAx] lt k N) :
    Γ ⊢[PRAAx] holds (numerator f P k N x) D zero :=
  holds_of_zero ((action traceKernel b).val k (actionArgs N P y)) hD
    (numerator_action f b P k N x y hp (lt_of_lt_of_le hk hN) h)
    (ZB.divides_at (action traceKernel b) N (actionArgs N P y) D k t hk)

theorem numerators_of_testDiv (f : PTm 2) (b : ZB) (P N x y D : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hN : Γ ⊢[PRAAx] le N P)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] readsColumn f b N x y)
    (t : Γ ⊢[PRAAx] le one (testDiv (action traceKernel b) N (actionArgs N P y) D)) :
    Γ ⊢[PRAAx] numeratorsZero f P N x D := by
  unfold numeratorsZero
  ipra_enter [hk] with [hp,hN,hD,h,t] using [subst_readsColumn,ZB.subst_testDiv,ZB.subst_actionArgs]
  ipra_scope k sh Δ
  exact numerator_holds f b (sh P) k (sh N) (sh x) (sh y) (sh D) hp hN hD h t hk

theorem testDiv_of_numerators (f : PTm 2) (b : ZB) (P N x y D : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hN : Γ ⊢[PRAAx] le N P)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] readsColumn f b N x y)
    (t : Γ ⊢[PRAAx] numeratorsZero f P N x D) :
    Γ ⊢[PRAAx] le one (testDiv (action traceKernel b) N (actionArgs N P y) D) := by
  refine ZB.testDiv_of_all (action traceKernel b) N (actionArgs N P y) D ?_
  unfold numeratorsZero at t
  ipra_enter [hk] with [hp,hN,hD,h] using [subst_readsColumn,ZB.subst_actionArgs]
  ipra_scope k sh Δ
  have e := numerator_action f b (sh P) k (sh N) (sh x) (sh y) hp (lt_of_lt_of_le hk hN) h
  exact zero_of_holds ((action traceKernel b).val k (actionArgs (sh N) (sh P) (sh y)))
    hD e t.allImpOpen

theorem testDiv_iff_numerators (f : PTm 2) (b : ZB) (P N x y D : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hN : Γ ⊢[PRAAx] le N P)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] readsColumn f b N x y) :
    Γ ⊢[PRAAx] Fm.iff (le one (testDiv (action traceKernel b) N (actionArgs N P y) D))
      (numeratorsZero f P N x D) :=
  .andI (.impI (numerators_of_testDiv f b P N x y D hp.wk hN.wk hD.wk h.wk Prf.hyp0))
    (.impI (testDiv_of_numerators f b P N x y D hp.wk hN.wk hD.wk h.wk Prf.hyp0))

theorem testDiv_iff_numerators_closed (f : PTm 2) (b : ZB) :
    let P : PTm 5 := succ (var 0)
    let N : PTm 5 := var 1
    let x : PTm 5 := var 2
    let y : PTm 5 := var 3
    let D : PTm 5 := succ (var 4)
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
      (le N P ⋏ readsColumn f b N x y ⟶
        Fm.iff (le one (testDiv (action traceKernel b) N (actionArgs N P y) D))
          (numeratorsZero f P N x D)) :=
  closeUniv 5 (.impI (testDiv_iff_numerators f b _ _ _ _ _
    (Common.one_le_succ _) Prf.hyp0.andE₁ (Common.one_le_succ _) Prf.hyp0.andE₂))

#print axioms numerators_zero_at
#print axioms numerator_holds
#print axioms numerators_of_testDiv
#print axioms testDiv_of_numerators
#print axioms testDiv_iff_numerators
#print axioms testDiv_iff_numerators_closed

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
