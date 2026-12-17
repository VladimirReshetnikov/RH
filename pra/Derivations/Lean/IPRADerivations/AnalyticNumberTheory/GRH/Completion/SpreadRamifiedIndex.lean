import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EffectiveIndexSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.SourceIndexEffectiveProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMinorRestriction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTrivialRestriction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPreimageRestriction
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerClearing

/-! # The ramified restriction at one slot of the effective index product

At the level use the preimage under a power followed by a change
of lattice. At an exceptional prime use the selected minor of the
augmented matrix. At every other prime use the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalCyclicAction (power cost_after_power onPreimage onGenerated onIntegralRamified
  pricedRestriction subst_pricedRestriction onRamified subst_onRamified minorRestriction
  priced_identity priced_clear priced_minor onRamified_identity onRamified_preimage ramified_minor)
open RationalLocalClearing (clearCost colClearMat)
open RationalLocalModuleLength (modLen)
open RationalLocalSharpMinors (augMat rightKerLattice)
open RationalMatrixAlgebra (matMul integralRect identityMat condVal condVal_zero condVal_one)
open GaussianRationalRowIndependence (transpose)
open SourceIndexArithmetic (supportBit factor)
open SourceIndexEffectiveProduct (numerator)
open SourceIndexProduct (exponent levelExponent)
open EffectiveIndexSupport (exceptional support_at_level support_off_level
  exponent_at_level exponent_off_level)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure Index (n : ℕ) where
  level : PTm n
  cutoff : PTm n
  disc : PTm n
  modulus : PTm n
  steps : PTm n
  a : PTm n
  b : PTm n

structure LevelMap (n : ℕ) where
  up : PTm n
  change : PTm n
  rows : PTm n
  iter : PTm n
  rank : PTm n
  cost : PTm n

structure Augmentation (n : ℕ) where
  rows : PTm n
  matrix : PTm n
  precision : PTm n

variable (I : Index n) (L : LevelMap n) (A : Augmentation n)

def marked (p : PTm n) := exceptional p I.cutoff I.disc I.modulus I.steps

def allowance (p f s : PTm n) :=
  supportBit p I.level I.cutoff I.disc I.modulus I.steps *
    exponent p I.level (numerator f I.a I.b s) (levelExponent I.steps f I.b s)

theorem slot (p f s : PTm n) :
    pw p (allowance I p f s) = factor p I.level I.cutoff I.disc I.modulus I.steps
      (exponent p I.level (numerator f I.a I.b s) (levelExponent I.steps f I.b s)) := rfl

def levelMap (s : PTm n) := matMul L.change (power L.up s L.iter) L.rows s s

def levelChecks (p f s : PTm n) :=
  le one L.rank ⋏ le (L.rank*L.cost) (s*(f*I.a)) ⋏
  le (succ L.iter*I.a) (I.steps*I.b*L.rank) ⋏
  le (clearCost p L.change L.rows s) L.cost ⋏ le (clearCost p L.up s s) L.cost

def augmented (p s : PTm n) :=
  transpose (augMat p A.matrix A.rows s A.precision) (A.rows+s) s

def kernelLength (p s : PTm n) :=
  modLen p (rightKerLattice p A.matrix A.rows s A.precision) s A.precision

def restriction (p s : PTm n) :=
  condVal (eqb p I.level) (colClearMat p (levelMap L s) L.rows s)
    (condVal (eqb (marked I p) one) (minorRestriction p A.matrix A.rows s A.precision)
      (identityMat s))

def checks (p H V F T m s d f : PTm n) :=
  (p ≐ I.level ⟶ levelChecks I L p f s ⋏ onPreimage p H V F (levelMap L s) T m s d f L.rows) ⋏
  (neg (p ≐ I.level) ⟶ (marked I p ≐ one ⟶
    integralRect p A.matrix A.rows s ⋏ le (kernelLength A p s) (quo (numerator f I.a I.b s) p) ⋏
    onGenerated p H V F (augmented A p s) T m s d f (A.rows+s)) ⋏
    (neg (marked I p ≐ one) ⟶ onIntegralRamified p H V F T m s d f))

variable {p f s H V F T m d : PTm n}

theorem level_cost (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] levelChecks I L p f s) :
    Γ ⊢[PRAAx] le (clearCost p (levelMap L s) L.rows s) (levelExponent I.steps f I.b s) := by
  unfold levelChecks at h
  ipra_rcases h as ⟨hr,degree,size,change,up⟩
  refine le_trans (cost_after_power (i := L.iter) hp change up) (Common.mul_cancel_le hr ?_)
  have bound := le_trans (mul_le_mul_left (succ L.iter) degree)
    (le_congr (a' := succ L.iter * (s * (f * I.a))) (by ipra_ring) (.eqRefl _)
      (mul_le_mul_left (s*f) size))
  unfold levelExponent
  exact le_congr (by ipra_ring) (by ipra_ring) bound

theorem allowance_level (f s : PTm n) (h : Γ ⊢[PRAAx] p ≐ I.level) :
    Γ ⊢[PRAAx] allowance I p f s ≐ levelExponent I.steps f I.b s := by
  have e := eqb_of_eq h
  exact (congrMul (support_at_level _ _ _ _ e) (exponent_at_level _ _ e)).eqTrans (one_mul _)

theorem allowance_marked (f s : PTm n) (h : Γ ⊢[PRAAx] neg (p ≐ I.level))
    (yes : Γ ⊢[PRAAx] marked I p ≐ one) :
    Γ ⊢[PRAAx] allowance I p f s ≐ quo (numerator f I.a I.b s) p := by
  have e := eqb_of_ne h
  exact (congrMul ((support_off_level _ _ _ _ e).eqTrans yes)
    (exponent_off_level _ _ e)).eqTrans (one_mul _)

theorem allowance_ordinary (f s : PTm n) (h : Γ ⊢[PRAAx] neg (p ≐ I.level))
    (no : Γ ⊢[PRAAx] neg (marked I p ≐ one)) :
    Γ ⊢[PRAAx] allowance I p f s ≐ zero := by
  have small : Γ ⊢[PRAAx] le (marked I p) one := EffectiveIndexSupport.exceptional_le_one _ _ _ _ _
  have eq := le_antisymm (Order.le_of_lt_succ (Order.lt_of_le_of_ne small no)) (zero_le _)
  exact mul_eq_zero_of_left ((support_off_level _ _ _ _ (eqb_of_ne h)).eqTrans eq)

theorem index_restriction (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] checks I L A p H V F T m s d f) :
    let K := restriction I L A p s
    Γ ⊢[PRAAx] pricedRestriction p K s (allowance I p f s) ⋏ onRamified p H V F K T m s d f := by
  dsimp only [restriction]
  unfold checks at h
  ipra_cases (eq_or_ne p I.level) as [level,off] with [hp,h]
  · have a := h.andE₁.impE level
    ipra_rw [condVal_one (eqb_of_eq level),allowance_level I f s level] using
      [subst_pricedRestriction,subst_onRamified]
    exact .andI (priced_clear hp (level_cost I L hp a.andE₁)) (onRamified_preimage hp a.andE₂)
  have a := h.andE₂.impE off
  ipra_rw [condVal_zero (eqb_of_ne off)] using [subst_pricedRestriction,subst_onRamified]
  ipra_cases (eq_or_ne (marked I p) one) as [yes,no] with [hp,off,a]
  · have b := a.andE₁.impE yes
    ipra_rw [condVal_one (eqb_of_eq yes),allowance_marked I f s off yes] using
      [subst_pricedRestriction,subst_onRamified]
    exact .andI (priced_minor hp b.andE₁ b.andE₂.andE₁) (ramified_minor hp b.andE₂.andE₂)
  ipra_rw [condVal_zero (eqb_of_ne no)] using [subst_pricedRestriction,subst_onRamified]
  exact .andI (priced_identity _ _ hp) (onRamified_identity hp (a.andE₂.impE no))

#print axioms level_cost
#print axioms allowance_ordinary
#print axioms index_restriction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
