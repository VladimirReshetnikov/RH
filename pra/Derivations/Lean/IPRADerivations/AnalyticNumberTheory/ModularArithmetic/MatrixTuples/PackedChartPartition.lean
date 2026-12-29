import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartIndicator
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplitCount
import IPRADerivations.Core.SumLemmas

/-! # Counting chart records at a prescribed residue

Each record first checks its own scaled lattice. After pulling back
to the input matrix, every term has the same residue test, which
can be taken outside the sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1220000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open Primes (prime)
open LeanProofs.IPRA.Foundations.BooleanBits (band)
open LeanProofs.IPRA.Analysis.RationalMatrixAlgebra (wellFormedRect subst_wellFormedRect isEq subst_isEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2} {p a m L x K : PTm n}

def chartPointArgs (p a m L x K X : PTm n) := pairT (indicatorArgs p a m L x K) X

def chartIndicator (F G B : PTm 2) : PTm 2 :=
  let r := fstT (fstT (var 1))
  let p := fstT (fstT r)
  let a := sndT (fstT r)
  let m := fstT (sndT r)
  let L := sndT (sndT r)
  let x := fstT (sndT (fstT (var 1)))
  let K := sndT (sndT (fstT (var 1)))
  let b := pieceLimit p a m
  let w := rem (var 0) b
  band (pieceIntegralBit p a m (fstT w) K)
    (chartBit F G B p a m L x (sndT (var 1)) (quo (var 0) b) w (pieceCode p a m (fstT w) K))

def chartPointCount (F G B : PTm 2) (p a m L x K X : PTm n) :=
  ap2 (sumF (chartIndicator F G B)) (L * pieceLimit p a m) (chartPointArgs p a m L x K X)

ipra_subst chartPointArgs [subst_pairT,subst_indicatorArgs]
ipra_subst chartPointCount [subst_ap2,subst_pieceLimit,subst_chartPointArgs]

theorem chartIndicator_at (F G B : PTm 2) (p a m L x K X v : PTm n) :
    let b := pieceLimit p a m
    let w := rem v b
    Γ ⊢[PRAAx] inst2 (chartIndicator F G B) v (chartPointArgs p a m L x K X) ≐
      band (pieceIntegralBit p a m (fstT w) K)
        (chartBit F G B p a m L x X (quo v b) w (pieceCode p a m (fstT w) K)) := by
  ipra_eval! [chartIndicator,chartPointArgs,indicatorArgs,band,subst_chartBit,subst_pieceIntegralBit,
    subst_pieceCode,subst_pieceLimit,subst_ap2]

theorem chartPointCount_eq (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x)
    (hk : Γ ⊢[PRAAx] wellFormedRect K m m) (X : PTm n) :
    Γ ⊢[PRAAx] chartPointCount F G B p a m L x K X ≐
      splitCount F G B p a m L x K * isEq (localPack p one m m K) X := by
  unfold chartPointCount splitCount
  refine Prf.eqTrans (sum_scale_bounded _ _ _ _ _ _ ?_) (mul_comm _ _)
  ipra_enter [hv] with [hp,tab,hk] using [Fermat.subst_prime,subst_splitIntegrals,
    subst_wellFormedRect,subst_pieceLimit,subst_inst2,subst_chartPointArgs,subst_indicatorArgs,
    subst_isEq,subst_localPack]
  ipra_scope v _ _ shifting [p,a,m,L,x,K,X]
  exact ipra_chain [chartIndicator_at F G B p' a' m' L' x' K' X' v,
    chartIndicator_eq hp tab (splitRow_lt hv) hk X' (rem v (pieceLimit p' a' m')),
    ← congrMul (splitIndicator_at F G B p' a' m' L' x' K' v) (.eqRefl _),mul_comm _ _]

theorem chartPointCount_of_one (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x)
    (hk : Γ ⊢[PRAAx] wellFormedRect K m m)
    (on : Γ ⊢[PRAAx] splitCount F G B p a m L x K ≐ one) (X : PTm n) :
    Γ ⊢[PRAAx] chartPointCount F G B p a m L x K X ≐ isEq (localPack p one m m K) X :=
  (chartPointCount_eq hp tab hk X).eqTrans (mul_eq_of_left_one on)

#print axioms chartIndicator_at
#print axioms chartPointCount_eq
#print axioms chartPointCount_of_one

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
