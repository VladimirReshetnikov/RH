import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.Convolution
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.CoordinateNumerator
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceKernel
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerAlgebra
import IPRADerivations.Foundations.SignedSymmetricAction

/-! # The signed Ramanujan action computes the shifted trace numerator

The conjugate shift gives the frequency i + (P − k). Periodicity
and symmetry turn this into entry (k,i) of the integer trace kernel.
The comparison works for signed coefficients of any length. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Analysis
open GRH.SpreadNeighborCyclotomic (coded coded_eq)
open GRH.TerminalVacuumZetaCoordinate (arithmetic arithmetic_shift data subst_data
  numerator exactBody exact_body_at)
open GRH.TerminalVacuumCyclotomicHornerTrace (arithmetic_signed)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianSignedScalar (signed_mul signed_sum)
open ShiftedDivisors (modSub)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem arithmetic_kernel (P k i : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] lt k P) :
    Γ ⊢[PRAAx] arithmetic P k i ≐ coded (traceKernel.val i (pairT k P)) := by
  have e := traceKernel_at (Γ := Γ) P i k
  unfold modSub at e
  ipra_rw [(Division.div_mod_of_lt (Common.pos_of_one_le hp) hk).andE₂] at e
    using [ZT.subst_eq,ZB.subst_val,subst_signed]
  refine (arithmetic_shift _ _ _ (le_of_lt hk)).eqTrans ((arithmetic_signed _ _).eqTrans ?_)
  exact (coded_eq (ZT.eq_trans (traceKernel_symm P k i hp)
    (ZT.eq_trans e (signed_mod hp _)))).eqSymm

/-- The scalar program and the signed column have the same entries. -/
def readsColumn (f : PTm 2) (b : ZB) (N x y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ coded (b.val (var 0) (Syn.shift y)))

private theorem term_dot (f : PTm 2) (b : ZB) (P k i x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] lt k P)
    (h : Γ ⊢[PRAAx] inst2 f i x ≐ coded (b.val i y)) :
    Γ ⊢[PRAAx] inst2 (exactBody f) i (data P k x) ≐
      coded ((ZB.dotBody traceKernel b).val i (pairT (pairT k P) y)) := by
  refine (exact_body_at _ _ _ _ _).eqTrans ((qmul_commutative _ _).eqTrans
    ((qmul_congr (arithmetic_kernel P k i hp hk) h).eqTrans ?_))
  exact (signed_mul _ _ _ _).eqTrans (coded_eq (ZB.dot_at traceKernel b (pairT k P) y i)).eqSymm

theorem numerator_dot (f : PTm 2) (b : ZB) (P k N x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] lt k P)
    (h : Γ ⊢[PRAAx] readsColumn f b N x y) :
    Γ ⊢[PRAAx] numerator f P k N x ≐ coded (ZB.dot traceKernel b N (pairT k P) y) := by
  let g := ZB.dotBody traceKernel b
  refine signed_sum (exactBody f) g.pos g.neg N (data P k x) (pairT (pairT k P) y) ?_
  unfold readsColumn at h
  ipra_enter [_hi] with [hp,hk] using [subst_data,subst_pairT]
  exact term_dot f b _ _ (var 0) _ _ hp hk h.allImpOpen

theorem numerator_action (f : PTm 2) (b : ZB) (P k N x y : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hk : Γ ⊢[PRAAx] lt k P)
    (h : Γ ⊢[PRAAx] readsColumn f b N x y) :
    Γ ⊢[PRAAx] numerator f P k N x ≐
      coded ((ZB.action traceKernel b).val k (ZB.actionArgs N P y)) :=
  (numerator_dot f b P k N x y hp hk h).eqTrans (coded_eq (ZB.action_at _ _ _ _ _ _)).eqSymm

theorem numerator_action_closed (f : PTm 2) (b : ZB) :
    let P : PTm 5 := var 0
    let k : PTm 5 := var 1
    let N : PTm 5 := var 2
    let x : PTm 5 := var 3
    let y : PTm 5 := var 4
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
      (le one P ⋏ lt k P ⋏ readsColumn f b N x y ⟶
        numerator f P k N x ≐ coded ((ZB.action traceKernel b).val k (ZB.actionArgs N P y))) :=
  closeUniv 5 (.impI (numerator_action f b _ _ _ _ _ Prf.hyp0.andE₁
    Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂))

#print axioms arithmetic_kernel
#print axioms numerator_dot
#print axioms numerator_action
#print axioms numerator_action_closed

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
