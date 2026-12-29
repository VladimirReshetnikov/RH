import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartPartition
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalNaturalIncidence

/-! # Integrating the chart partition against a finite distribution

An input and a signed rational weight are attached to every sample.
Assign each sample to every chart detecting it. On covered samples
the resulting sum over charts is exactly the original mass at X.
The hypothesis and the weights are independent of X. -/

set_option autoImplicit false
set_option maxHeartbeats 1290000
set_option maxRecDepth 26600

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_congr)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalFiniteSum (sum subst_sum)
open RationalMatrixAlgebra (wellFormedRect subst_wellFormedRect isEq subst_isEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B K : PTm 2} {p a m L x N y : PTm n}

def chartSupport (F G B K : PTm 2) (p a m L x N y : PTm n) :=
  let k := inst2 K (var 0) (Syn.shift y)
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    (wellFormedRect k (Syn.shift m) (Syn.shift m) ⋏
      splitCount F G B (Syn.shift p) (Syn.shift a) (Syn.shift m) (Syn.shift L)
        (Syn.shift x) k ≐ one))

ipra_subst chartSupport [Syn.shift_subst,Syn.subst_shift,subst_inst2,subst_wellFormedRect,
  subst_splitCount]

def chartInput (K : PTm 2) : PTm 2 :=
  let r := fstT (fstT (var 1))
  let t := sndT (fstT (var 1))
  chartPointArgs (fstT (fstT r)) (sndT (fstT r)) (fstT (sndT r)) (sndT (sndT r))
    (fstT t) (inst2 K (var 0) (sndT t)) (sndT (var 1))

def chartIntegral (F G B K W : PTm 2) (p a m L x N y u X : PTm n) :=
  RationalIncidence.total (chartIndicator F G B) (chartInput K) W N (L * pieceLimit p a m)
    (chartPointArgs p a m L x y X) u

def coarseArgs (p m y u X : PTm n) := pairT (pairT p m) (pairT (pairT y u) X)

def coarseTerms (K W : PTm 2) : PTm 2 :=
  let s := fstT (var 1)
  let t := sndT (var 1)
  let k := inst2 K (var 0) (fstT (fstT t))
  let test := isEq (localPack (fstT s) one (sndT s) (sndT s) k) (sndT t)
  multiply (natCode test) (inst2 W (var 0) (sndT (fstT t)))

def coarseIntegral (K W : PTm 2) (p m N y u X : PTm n) :=
  sum (coarseTerms K W) N (coarseArgs p m y u X)

ipra_subst chartIntegral [RationalIncidence.subst_total,subst_pieceLimit,subst_chartPointArgs]
ipra_subst coarseArgs [subst_pairT]
ipra_subst coarseIntegral [subst_sum,subst_coarseArgs]

theorem chartInput_at (K : PTm 2) (p a m L x y X i : PTm n) :
    Γ ⊢[PRAAx] inst2 (chartInput K) i (chartPointArgs p a m L x y X) ≐
      chartPointArgs p a m L x (inst2 K i y) X := by
  ipra_eval! [chartInput,chartPointArgs,indicatorArgs,subst_inst2]

theorem coarseTerms_at (K W : PTm 2) (p m y u X i : PTm n) :
    Γ ⊢[PRAAx] inst2 (coarseTerms K W) i (coarseArgs p m y u X) ≐
      multiply (natCode (isEq (localPack p one m m (inst2 K i y)) X)) (inst2 W i u) := by
  ipra_eval! [coarseTerms,coarseArgs,subst_multiply,subst_natCode,subst_isEq,subst_localPack,subst_inst2]

theorem chartIntegral_eq (W : PTm 2) (u X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x)
    (cover : Γ ⊢[PRAAx] chartSupport F G B K p a m L x N y) :
    Γ ⊢[PRAAx] chartIntegral F G B K W p a m L x N y u X ≐ coarseIntegral K W p m N y u X := by
  apply RationalIncidence.total_eq
  unfold chartSupport at cover
  ipra_enter [hi] with [hp,tab] using [Fermat.subst_prime,subst_splitIntegrals,subst_multiply,
    subst_natCode,subst_ap2,subst_pieceLimit,subst_inst2,subst_chartPointArgs,subst_coarseArgs]
  ipra_scope i _ _ shifting [p,a,m,L,x,y,u,X]
  ipra_obtain ⟨wf,on⟩ := cover.allOpen.wk.impE hi
  have count := (congrAp2 (sumF (chartIndicator F G B)) (.eqRefl _)
    (chartInput_at K p' a' m' L' x' y' X' i)).eqTrans (chartPointCount_of_one hp tab wf on X')
  exact (multiply_congr (natCode_congr count) (.eqRefl _)).eqTrans
    (coarseTerms_at K W p' m' y' u' X' i).eqSymm

#print axioms chartInput_at
#print axioms coarseTerms_at
#print axioms chartIntegral_eq

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
