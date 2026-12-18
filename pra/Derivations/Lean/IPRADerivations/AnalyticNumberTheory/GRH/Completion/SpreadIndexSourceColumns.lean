import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProductIntegrality
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicProbes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRamifiedIndex

/-! # One generator matrix for each local source test

At the level take the preimage lattice. At a marked prime keep the
entire augmented matrix, including redundant columns. Elsewhere use
the original frame. The three cases give one local integrality test
in addition to the numerical and lattice conditions. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalCyclicAction (commuting periodic sourceGenerators generated_of_generators
  generators_of_generated onPreimage_of_clear onIntegralRamified_of_identity
  onRamified_preimage onRamified_identity)
open RationalLocalClearing (colClearMat)
open RationalFullRankSolver (fullColumns)
open RationalMatrixAlgebra (matMul integralRect integral_product_congr identityMat
  condVal condVal_zero condVal_one)
open SourceIndexEffectiveProduct (numerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (I : Index n) (L : LevelMap n) (A : Augmentation n)

def columnCount (p s : PTm n) :=
  condVal (eqb p I.level) s (condVal (eqb (marked I p) one) (A.rows+s) s)

def localColumns (p F T s d f : PTm n) :=
  condVal (eqb p I.level)
    (sourceGenerators T F (colClearMat p (levelMap L s) L.rows s) s d f s)
    (condVal (eqb (marked I p) one)
      (sourceGenerators T F (augmented A p s) s d f (A.rows+s))
      (sourceGenerators T F (identityMat s) s d f s))

def localCosts (p f s : PTm n) :=
  (p ≐ I.level ⟶ levelChecks I L p f s) ⋏
  (neg (p ≐ I.level) ⟶ marked I p ≐ one ⟶
    integralRect p A.matrix A.rows s ⋏ le (kernelLength A p s) (quo (numerator f I.a I.b s) p))

def columnTests (p H V F T m s d f : PTm n) :=
  let k := columnCount I A p s
  localCosts I L A p f s ⋏ integralRect p
    (matMul (matMul H V m m s) (localColumns I L A p F T s d f) m s k) m k

variable {p f s H V F T m d : PTm n}

theorem checks_of_columns (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (comm : Γ ⊢[PRAAx] commuting T s f) (rank : Γ ⊢[PRAAx] fullColumns F s s)
    (h : Γ ⊢[PRAAx] columnTests I L A p H V F T m s d f) :
    Γ ⊢[PRAAx] checks I L A p H V F T m s d f := by
  dsimp only [columnTests,columnCount,localColumns] at h
  ipra_rcases h as ⟨cost,test⟩
  unfold checks
  refine .andI ?_ ?_
  · ipra_enter [level] with [hp,hd,comm,rank,cost,test]
    have test := integral_product_congr (condVal_one (eqb_of_eq level)) (condVal_one (eqb_of_eq level)) test
    exact .andI (cost.andE₁.impE level) (onPreimage_of_clear hp
      (generated_of_generators hp hd comm rank test))
  ipra_enter [off] with [hp,hd,comm,rank,cost,test]
  have test := integral_product_congr (condVal_zero (eqb_of_ne off)) (condVal_zero (eqb_of_ne off)) test
  refine .andI ?_ ?_
  · ipra_enter [yes] with [hp,hd,comm,rank,cost,test,off]
    have a := (cost.andE₂.impE off).impE yes
    have test := integral_product_congr (condVal_one (eqb_of_eq yes)) (condVal_one (eqb_of_eq yes)) test
    exact .andI a.andE₁ (.andI a.andE₂ (generated_of_generators hp hd comm rank test))
  ipra_enter [no] with [hp,hd,comm,rank,test]
  have test := integral_product_congr (condVal_zero (eqb_of_ne no)) (condVal_zero (eqb_of_ne no)) test
  exact onIntegralRamified_of_identity (generated_of_generators hp hd comm rank test)

theorem columns_of_checks (hp : Γ ⊢[PRAAx] prime p)
    (comm : Γ ⊢[PRAAx] commuting T s f) (per : Γ ⊢[PRAAx] periodic T s d f)
    (rank : Γ ⊢[PRAAx] fullColumns F s s)
    (h : Γ ⊢[PRAAx] checks I L A p H V F T m s d f) :
    Γ ⊢[PRAAx] columnTests I L A p H V F T m s d f := by
  unfold checks at h
  dsimp only [columnTests,columnCount,localColumns]
  refine .andI (.andI ?_ ?_) ?_
  · ipra_enter [level] with [h]
    exact (h.andE₁.impE level).andE₁
  · ipra_enter [off,yes] with [h]
    have a := (h.andE₂.impE off).andE₁.impE yes
    exact .andI a.andE₁ a.andE₂.andE₁
  ipra_cases (eq_or_ne p I.level) as [level,off] with [hp,comm,per,rank,h]
  · refine integral_product_congr (condVal_one (eqb_of_eq level)).eqSymm (condVal_one (eqb_of_eq level)).eqSymm ?_
    exact generators_of_generated hp comm per rank (onRamified_preimage hp (h.andE₁.impE level).andE₂)
  have a := h.andE₂.impE off
  refine integral_product_congr (condVal_zero (eqb_of_ne off)).eqSymm (condVal_zero (eqb_of_ne off)).eqSymm ?_
  ipra_cases (eq_or_ne (marked I p) one) as [yes,no] with [hp,comm,per,rank,a]
  · refine integral_product_congr (condVal_one (eqb_of_eq yes)).eqSymm (condVal_one (eqb_of_eq yes)).eqSymm ?_
    exact generators_of_generated hp comm per rank (a.andE₁.impE yes).andE₂.andE₂
  refine integral_product_congr (condVal_zero (eqb_of_ne no)).eqSymm (condVal_zero (eqb_of_ne no)).eqSymm ?_
  exact generators_of_generated hp comm per rank (onRamified_identity hp (a.andE₂.impE no))

#print axioms checks_of_columns
#print axioms columns_of_checks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
