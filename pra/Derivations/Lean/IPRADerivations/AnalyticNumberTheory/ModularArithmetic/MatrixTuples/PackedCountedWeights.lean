import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedLiftShape
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedChartIntegral
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSplitPartition
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalUniformDistance

/-! # Keeping the weights of covered residue classes

Use one weight per deep code. If the chart count is zero, replace
the weight by zero. The only error estimate needed at this stage
concerns those omitted classes. -/

set_option autoImplicit false
set_option maxHeartbeats 1190000
set_option maxRecDepth 24900

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalArithmetic (select subst_select select_zero select_one)
open RationalFiniteSum (near subst_near)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra (subst_wellFormedRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B W : PTm 2}
  {p a m L x w i D : PTm n}

def atomCount (F G B : PTm 2) (p a m L x i : PTm n) :=
  splitCount F G B p a m L x (inst2 deepLifts i (deepArgs p a m))

ipra_subst atomCount [subst_splitCount,subst_inst2,subst_deepArgs]

def countedWeights (F G B W : PTm 2) : PTm 2 :=
  let s := fstT (var 1)
  let t := sndT (var 1)
  let c := atomCount F G B (fstT (fstT s)) (sndT (fstT s)) (fstT (sndT s))
    (sndT (sndT s)) (fstT t) (var 0)
  select c scalarZero (inst2 W (var 0) (sndT t))

theorem countedWeights_at (F G B W : PTm 2) (p a m L x w i : PTm n) :
    Γ ⊢[PRAAx] inst2 (countedWeights F G B W) i (indicatorArgs p a m L x w) ≐
      select (atomCount F G B p a m L x i) scalarZero (inst2 W i w) := by
  ipra_eval! [countedWeights,indicatorArgs,subst_select,subst_atomCount,subst_inst2,subst_scalarZero]

def smallOutside (F G B W : PTm 2) (p a m L x w D : PTm n) :=
  Fm.all (lt (var 0) (deepSize (Syn.shift p) (Syn.shift a) (Syn.shift m)) ⟶
    atomCount F G B (Syn.shift p) (Syn.shift a) (Syn.shift m) (Syn.shift L) (Syn.shift x)
      (var 0) ≐ zero ⟶ near (inst2 W (var 0) (Syn.shift w)) scalarZero (Syn.shift D))

ipra_subst smallOutside [Syn.shift_subst,Syn.subst_shift,subst_deepSize,subst_atomCount,
  subst_near,subst_inst2,subst_scalarZero]

theorem smallOutside.atIndex (h : Γ ⊢[PRAAx] smallOutside F G B W p a m L x w D)
    (hi : Γ ⊢[PRAAx] lt i (deepSize p a m)) (off : Γ ⊢[PRAAx] atomCount F G B p a m L x i ≐ zero) :
    Γ ⊢[PRAAx] near (inst2 W i w) scalarZero D := by
  ipra_elim h at i with [hi,off] using [smallOutside,subst_deepSize,subst_atomCount,subst_near,
    subst_inst2,subst_scalarZero]

theorem countedWeights.support (W : PTm 2) (w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x) :
    Γ ⊢[PRAAx] weightedSupport F G B deepLifts (countedWeights F G B W) p a m L x
      (deepSize p a m) (deepArgs p a m) (indicatorArgs p a m L x w) := by
  unfold weightedSupport
  ipra_enter [_hi] with [hp,tab] using [Fermat.subst_prime,subst_splitIntegrals,subst_deepSize,
    subst_inst2,subst_indicatorArgs,subst_scalarZero,subst_wellFormedRect,subst_deepArgs,subst_splitCount]
  ipra_scope j _ Δ shifting [p,a,m,L,x,w]
  have wf := deepLifts.wellFormed (Γ := Δ) p' a' m' j
  have val := countedWeights_at (Γ := Δ) F G B W p' a' m' L' x' w' j
  ipra_cases (splitCount_bit hp tab wf) as [off,on] with [wf,val]
  · exact .orI₁ (val.eqTrans (select_zero _ _ _ off))
  exact .orI₂ (.andI wf on)

theorem smallOutside.changes (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one D)
    (tab : Γ ⊢[PRAAx] splitIntegrals F G B p a m L x)
    (h : Γ ⊢[PRAAx] smallOutside F G B W p a m L x w D) :
    Γ ⊢[PRAAx] codedChanges W deepLifts (countedWeights F G B W) p a m w
      (deepArgs p a m) (indicatorArgs p a m L x w) D := by
  unfold codedChanges
  ipra_enter [hi] with [hp,hd,tab,h] using [Fermat.subst_prime,subst_splitIntegrals,subst_smallOutside,
    subst_deepSize,subst_near,subst_inst2,subst_indicatorArgs,subst_deepArgs,subst_scalarZero,
    RationalMatrixAlgebra.subst_integralRect,subst_deepCode]
  ipra_scope j _ Δ shifting [p,a,m,L,x,w]
  refine .andI ?_ (.orI₁ (.andI (deepLifts.integral a' m' j hp) (deepLifts.deepCode hp hi)))
  have val := countedWeights_at (Γ := Δ) F G B W p' a' m' L' x' w' j
  ipra_cases (splitCount_bit hp tab (deepLifts.wellFormed p' a' m' j)) as [off,on] with [val,h,hi,hd]
  · exact near.congr (.eqRefl _) (val.eqTrans (select_zero _ _ _ off)).eqSymm
      (smallOutside.atIndex h hi off)
  exact near.of_eq hd (val.eqTrans (select_one _ _ _ on)).eqSymm

#print axioms countedWeights_at
#print axioms smallOutside.atIndex
#print axioms countedWeights.support
#print axioms smallOutside.changes

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
