import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePairInput
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairPower

/-! # The common trace discriminant power for a pair of tested cuts

Compatibility identifies the two common widths. Reading the common
field dimension from the first side therefore gives the exponent for
both, with the joint value computed on the original lattice columns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockRank (count)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerBasis)
open RationalMetricGraph (powerBasis topForm)
open RationalStarAlgebraTraceForm (traceForm)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {h M H P N c d G u U V O t τ T f σ K : PTm n}

theorem joint_power (s : TracePair n) (x y : Side n) (Y : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hm : Γ ⊢[PRAAx] le one M)
    (price : Γ ⊢[PRAAx] s.priced x H h N c d)
    (ic : Γ ⊢[PRAAx] integerMatrix s.C h) (basis : Γ ⊢[PRAAx] integerBasis s.E h)
    (pow : Γ ⊢[PRAAx] powerBasis s.E h)
    (hg : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a u u h G)
    (ig : Γ ⊢[PRAAx] integerMatrix G (u*h))
    (hu : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a s.v s.v h U)
    (hv : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a s.v s.v h V)
    (ho : Γ ⊢[PRAAx] isBlockAlgMat s.E s.a u s.v h O) :
    let b := s.v*h
    let j := u*h
    let e := two*h
    let J := traceForm (s.trace h) G u h
    let X := s.tested x h
    let Y' := (s.replaceTests Y).tested y h
    let r := count (X.fieldMap H U V O s.v two h u) u s.v h
    let D := x.value y J j t M
    let Z := x.value y (traceForm (topForm s.E s.C h) G u h) j t M
    (Γ ⊢[PRAAx] symmetric P b) → (Γ ⊢[PRAAx] positivePivots P b) →
    (Γ ⊢[PRAAx] symmetric H b) → (Γ ⊢[PRAAx] positivePivots H b) →
    (Γ ⊢[PRAAx] symmetric J j) → (Γ ⊢[PRAAx] positivePivots J j) →
    (Γ ⊢[PRAAx] X.valid P H U V J O b j t e τ T M N f) →
    (Γ ⊢[PRAAx] Y'.valid P H U V J O b j t e σ T M N f) →
    (Γ ⊢[PRAAx] X.compatible Y' H U V K b e) →
    (Γ ⊢[PRAAx] x.cut.p ≐ h*r ⋏ y.cut.p ≐ h*r ⋏
      D ≐ Z * pw (s.discriminant h) r ⋏ le one Z) := by
  intro b j e J X Y' r D Z sp pp sh ph sj pj left right eq
  have reg := price.andE₁
  have rows := (s.exact_tests hh reg price.andE₂.andE₁).andE₁
  have power := X.pair_power Y' reg.andE₁ reg.andE₂.andE₁ ic basis pow hh hg ig hu hv ho rows hm
    sp pp sh ph sj pj left right eq
  have span := X.cut.projected_span Y'.cut sp pp left.andE₁ right.andE₁ left.andE₂.andE₁
    right.andE₂.andE₁ eq left.andE₂.andE₂.andE₂.andE₁ right.andE₂.andE₂.andE₂.andE₁
  exact .andI power.andE₁ (.andI (span.andE₁.eqSymm.eqTrans power.andE₁)
    (.andI power.andE₂.andE₁ power.andE₂.andE₂.andE₁))

#print axioms joint_power

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TracePair
