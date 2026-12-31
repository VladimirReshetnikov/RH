import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRegularGramEquality
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralComparison
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralUnitColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDoubleCoset

/-! # Comparing two local inverse frames through the translated images

For each block it is enough to approximate the inverse on the unit
column. Equality of Gram data then implies that the local transition
takes that column into the integral lattice. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 38000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalIntegralBlocks (integral_of_integer integer_integralShift)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalMatrixValuation (integralUnitColumns)
open RationalNegacyclic (integer_standard)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalProjectedEnergy (translated equalGramData subst_equalGramData blockGram subst_blockGram
  equal_images_at)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm (stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverseColumn (A U h s : PTm n) :=
  matMul (ratInv A (U*h)) (stdCol (U*h) (s*h)) (U*h) (U*h) one

ipra_subst inverseColumn [subst_matMul,subst_ratInv,subst_stdCol]

def nearInverse (p A : PTm n) (V : PTm 2) (U h t : PTm n) :=
  let r := fun v : PTm n => Syn.shift v
  Fm.all (lt (var 0) (r U) ⟶ integralRect (r p)
    (matSub (inverseColumn (r A) (r U) (r h) (var 0))
      (inst2 V (var 0) (r t)) (r U*r h) one) (r U*r h) one)

ipra_subst nearInverse [subst_integralRect,subst_matSub,subst_inverseColumn,subst_inst2]

theorem near_inverse_at {p A U h t s : PTm n} {V : PTm 2}
    (near : Γ ⊢[PRAAx] nearInverse p A V U h t) (hs : Γ ⊢[PRAAx] lt s U) :
    Γ ⊢[PRAAx] integralRect p (matSub (inverseColumn A U h s) (inst2 V s t) (U*h) one) (U*h) one := by
  ipra_elim near at s with [hs] using [nearInverse,subst_integralRect,subst_matSub,
    subst_inverseColumn,subst_inst2]

theorem inverse_difference (Y V : PTm 2) (H p A B U h x i j s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (blockGram H (inst2 Y i x) U h) (U*h)))
    (e : Γ ⊢[PRAAx] equalGramData Y V H U h x i j)
    (a : Γ ⊢[PRAAx] nearInverse p A V U h (pairT i x))
    (b : Γ ⊢[PRAAx] nearInverse p B V U h (pairT j x))
    (hs : Γ ⊢[PRAAx] lt s U) :
    Γ ⊢[PRAAx] integralRect p (matSub (inverseColumn A U h s) (inverseColumn B U h s)
      (U*h) one) (U*h) one := by
  have v := equal_images_at Y V H U h x i j s e.andE₂ hs
  have m := cancel_equal_images nz e.andE₁ v
  exact integral_difference hp
    (subtract_shift hp (near_inverse_at a hs) (integral_of_integer hp (integer_integralShift _ _)))
    (subtract_shift hp (near_inverse_at b hs) (integral_of_integer hp (integer_integralShift _ _))) m

theorem transition_columns (Y V : PTm 2) (H p A B U h x i j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hh : Γ ⊢[PRAAx] le one h)
    (nz : Γ ⊢[PRAAx] nonzero (determinant (blockGram H (inst2 Y i x) U h) (U*h)))
    (e : Γ ⊢[PRAAx] equalGramData Y V H U h x i j)
    (a : Γ ⊢[PRAAx] nearInverse p A V U h (pairT i x))
    (b : Γ ⊢[PRAAx] nearInverse p B V U h (pairT j x))
    (nb : Γ ⊢[PRAAx] nonzero (determinant B (U*h)))
    (ib : Γ ⊢[PRAAx] integralRect p B (U*h) (U*h)) :
    Γ ⊢[PRAAx] integralUnitColumns p (quotient B A (U*h)) U U h := by
  unfold integralUnitColumns
  ipra_enter [hs] with [hp,hh,nz,e,a,b,nb,ib] using [subst_prime,subst_nonzero,subst_determinant,
    subst_blockGram,subst_inst2,subst_equalGramData,subst_nearInverse,subst_pairT,
    subst_integralRect,subst_matMul,subst_quotient,subst_stdCol]
  have diff := inverse_difference Y V _ _ _ _ _ _ _ _ _ _ hp nz e a b hs
  have pos := lt_congr (add_zero _) (.eqRefl _) (Order.mul_add_lt_mul hs hh)
  exact integral_transition_image hp ib nb (integral_of_integer hp (integer_standard pos)) diff

#print axioms subst_nearInverse
#print axioms near_inverse_at
#print axioms inverse_difference
#print axioms transition_columns

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
