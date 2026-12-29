import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplitBit
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplitCover
import IPRADerivations.Foundations.SingleIndexSums

/-! # Counting how many records accept a given matrix

At an integral input, acceptance by one record excludes every
other position. The record tests include invertibility and act on
the original matrix through its code in the selected lattice. -/

set_option autoImplicit false
set_option maxHeartbeats 1170000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Foundations.BooleanBits (Bit)
open LeanProofs.IPRA.Foundations.SingleIndexSums (sum_supported_at)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (integralRect subst_integralRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2} {p a m L x K v : PTm n}

def indicatorArgs (p a m L x K : PTm n) := pairT (pairT (pairT p a) (pairT m L)) (pairT x K)

def splitIndicator (F G B : PTm 2) : PTm 2 :=
  let r := fstT (var 1)
  let p := fstT (fstT r)
  let a := sndT (fstT r)
  let m := fstT (sndT r)
  let limit := pieceLimit p a m
  splitBit F G B p a m (sndT (sndT r)) (fstT (sndT (var 1))) (sndT (sndT (var 1)))
    (quo (var 0) limit) (rem (var 0) limit)

def splitCount (F G B : PTm 2) (p a m L x K : PTm n) :=
  ap2 (sumF (splitIndicator F G B)) (L * pieceLimit p a m) (indicatorArgs p a m L x K)

ipra_subst indicatorArgs [subst_pairT]
ipra_subst splitCount [subst_ap2,subst_pieceLimit,subst_indicatorArgs]

theorem splitIndicator_at (F G B : PTm 2) (p a m L x K v : PTm n) :
    let b := pieceLimit p a m
    Γ ⊢[PRAAx] inst2 (splitIndicator F G B) v (indicatorArgs p a m L x K) ≐
      splitBit F G B p a m L x K (quo v b) (rem v b) := by
  ipra_eval! [splitIndicator,indicatorArgs,subst_splitBit,subst_pieceLimit,subst_ap2]

theorem splitIndicator_cases (F G B : PTm 2) (p a m L x K v : PTm n) :
    Γ ⊢[PRAAx] Bit (inst2 (splitIndicator F G B) v (indicatorArgs p a m L x K)) := by
  unfold Bit
  ipra_rw [splitIndicator_at]
  exact splitBit_cases _ _ _ _ _ _ _ _ _ _ _

theorem splitIndicator_pass (h : Γ ⊢[PRAAx] inst2 (splitIndicator F G B) v (indicatorArgs p a m L x K) ≐ one) :
    let b := pieceLimit p a m
    Γ ⊢[PRAAx] splitPass F G B p a m L x K (quo v b) (rem v b) :=
  ((splitBit_iff _ _ _ _ _ _ _ _ _ _ _).iffMp
    ((splitIndicator_at F G B p a m L x K v).eqSymm.eqTrans h)).andE₁

theorem splitIndicator_match (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (hv : Γ ⊢[PRAAx] lt v (L * pieceLimit p a m))
    (h : Γ ⊢[PRAAx] inst2 (splitIndicator F G B) v (indicatorArgs p a m L x K) ≐ one) :
    Γ ⊢[PRAAx] splitAt F G B p a m L x K v :=
  splitPass.matched hp tab (splitRow_lt hv) ik (splitIndicator_pass h)

theorem splitCount_of_hit (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) (ik : Γ ⊢[PRAAx] integralRect p K m m)
    (hv : Γ ⊢[PRAAx] lt v (L * pieceLimit p a m))
    (hit : Γ ⊢[PRAAx] inst2 (splitIndicator F G B) v (indicatorArgs p a m L x K) ≐ one) :
    Γ ⊢[PRAAx] splitCount F G B p a m L x K ≐ one := by
  have atV := splitIndicator_match hp tab ik hv hit
  refine (sum_supported_at (splitIndicator F G B) hv ?_).eqTrans hit
  ipra_enter [hj,ne] with [hp,tab,ik,atV] using [Fermat.subst_prime,subst_splitIntegrals,
    subst_integralRect,subst_splitAt,subst_pieceLimit,subst_indicatorArgs,subst_inst2]
  ipra_scope j _ Δ shifting [p,a,m,L,x,K]
  refine .orE (splitIndicator_cases F G B p' a' m' L' x' K' j) .hyp0 ?_
  exact .botE _ (ne.wk.impE (splitAt.unique atV.wk
    (splitIndicator_match hp.wk tab.wk ik.wk hj.wk .hyp0)))

#print axioms splitIndicator_at
#print axioms splitIndicator_cases
#print axioms splitIndicator_pass
#print axioms splitIndicator_match
#print axioms splitCount_of_hit

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
