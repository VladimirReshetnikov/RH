import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedDeepCount
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCountedWeights
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMatchingSupport

/-! # Certifying a deep residue by a matching sample

A single integral sample accepted exactly once certifies the same
multiplicity for the canonical lift of its code. Only the sample
has to match the block traces of a prototype. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 26500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra

open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockAlgebraDeterminant (isRatField)
open RationalMatrixAlgebra (integralRect subst_integralRect)
open RationalMatrixHorner (companionCoefficients)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)
open RationalFiniteSum (near subst_near)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalSplitColumn (unitBasisEigenrow splitAtEveryPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B H K J : PTm 2}
  {p a m L x i A E u h s R y t : PTm n}

def deepWitness (F G B : PTm 2) (p a m L x i : PTm n) :=
  let P := Syn.shift p
  let M := Syn.shift m
  Fm.ex (integralRect P (var 0) M M ⋏ deepCode P (Syn.shift a) M (var 0) ≐ Syn.shift i ⋏
    splitCount F G B P (Syn.shift a) M (Syn.shift L) (Syn.shift x) (var 0) ≐ one)

ipra_subst deepWitness [Syn.shift_subst,Syn.subst_shift,subst_integralRect,subst_deepCode,subst_splitCount]

theorem deepWitness.of_count (ia : Γ ⊢[PRAAx] integralRect p A m m)
    (code : Γ ⊢[PRAAx] deepCode p a m A ≐ i)
    (on : Γ ⊢[PRAAx] splitCount F G B p a m L x A ≐ one) :
    Γ ⊢[PRAAx] deepWitness F G B p a m L x i := by
  dsimp only [deepWitness]
  ipra_witness A using [subst_integralRect,subst_deepCode,subst_splitCount]
  exact ipra_and [ia,code,on]

theorem deepWitness.count (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i (deepSize p a m))
    (witness : Γ ⊢[PRAAx] deepWitness F G B p a m L x i) :
    Γ ⊢[PRAAx] splitCount F G B p a m L x (inst2 deepLifts i (deepArgs p a m)) ≐ one := by
  have integral := deepLifts.integral a m i hp
  have code := deepLifts.deepCode hp hi
  dsimp only [deepWitness] at witness
  ipra_obtain ⟨ia,index,on⟩ := witness with [hp,integral,code] using [Fermat.subst_prime,
    subst_integralRect,subst_deepCode,subst_splitCount,subst_inst2,subst_deepArgs]
  exact (deepCode.splitCount_eq F G B _ _ hp integral ia (code.eqTrans index.eqSymm)).eqTrans on

theorem matchingSample.deepWitness (hp : Γ ⊢[PRAAx] prime p)
    (field : Γ ⊢[PRAAx] isRatField E u h)
    (prec : Γ ⊢[PRAAx] le (pieceDepth a + pieceDepth a) s)
    (row : Γ ⊢[PRAAx] unitBasisEigenrow p s E u h R)
    (hm : Γ ⊢[PRAAx] le one (m*h))
    (fam : Γ ⊢[PRAAx] resolvedFamily G H p E u m h L x)
    (depth : Γ ⊢[PRAAx] le (sharedDepth G H p m h L x) a)
    (split : Γ ⊢[PRAAx] splitAtEveryPrecision p E u h)
    (on : Γ ⊢[PRAAx] matchingSample G K J p E u m h L x y t)
    (code : Γ ⊢[PRAAx] deepCode p a m (inst2 (localFamily K) t (readingContext p a m h u R y)) ≐ i) :
    Γ ⊢[PRAAx] deepWitness companionCoefficients (localFamily G) (sharedTests G H)
      p a m L (readingContext p a m h u R x) i := by
  ipra_obtain ⟨hj,ik,mk,inv,eq⟩ := on
  ipra_rw [localFamily_at] at code using [subst_deepCode]
  exact deepWitness.of_count (integral_rationalEvaluation hp row.andE₁ row.andE₂.andE₁ ik) code
    (resolvedFamily.fixedCount hp field prec row hm fam depth hj ik mk split eq inv)

def witnessedWeights (F G B W : PTm 2) (p a m L x w D : PTm n) :=
  Fm.all (lt (var 0) (deepSize (Syn.shift p) (Syn.shift a) (Syn.shift m)) ⟶
    near (inst2 W (var 0) (Syn.shift w)) scalarZero (Syn.shift D) ⋎
    deepWitness F G B (Syn.shift p) (Syn.shift a) (Syn.shift m) (Syn.shift L) (Syn.shift x) (var 0))

ipra_subst witnessedWeights [Syn.shift_subst,Syn.subst_shift,subst_deepSize,subst_near,
  subst_inst2,subst_scalarZero,subst_deepWitness]

theorem witnessedWeights.smallOutside {W : PTm 2} {w D : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] witnessedWeights F G B W p a m L x w D) :
    Γ ⊢[PRAAx] smallOutside F G B W p a m L x w D := by
  unfold PackedRectangle.smallOutside
  ipra_enter [hi,off] with [hp] using [Fermat.subst_prime,subst_deepSize,subst_atomCount,subst_near,
    subst_inst2,subst_scalarZero]
  refine .orE (h.allOpen.wk.wk.impE hi) .hyp0 ?_
  exact one_ne_zero _ ((deepWitness.count hp.wk hi.wk .hyp0).eqSymm.eqTrans off.wk)

#print axioms deepWitness.of_count
#print axioms deepWitness.count
#print axioms matchingSample.deepWitness
#print axioms witnessedWeights.smallOutside

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
