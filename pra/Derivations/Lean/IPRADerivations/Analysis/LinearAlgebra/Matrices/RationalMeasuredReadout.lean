import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSquareTest
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRamifiedBudget
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTranslatedReadout

/-! # Square frames for rectangular measurements

The square frame and the measured rows generate the same local lattice.
An integral action on either set of generators therefore transports to
the other. Taking the local row basis constructs a frame directly from
a full-column measurement and its integral translates. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalCyclicAction (commuting periodic integralGauges candidates
  weightedProjection ramifiedScale pricedRestriction onRamified budget_on_ramified)
open RationalFullRankSolver (fullColumns full_of_recovery leftInverse)
open RationalGreedySubspaceSelection (translateBlockBody greedy199Param)
open RationalLocalLattice (rowBasis rowBasisCoord rowBasisSpan width_le row_basis_full
  rowBasis_span_eq rowBasisCoord_integral rowBasisSpan_integral)
open RationalMatrixAlgebra (integralRect matEq matMul matEq_refl)

structure Readout (n : ℕ) where
  F : PTm n
  forward : PTm n
  back : PTm n
  D : PTm 2
  z : PTm n

namespace Readout

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Readout n)

def checks (U : PTm 2) (p R L m N y : PTm n) :=
  fullColumns a.F m m ⋏ integralTranslates U a.D p a.F m m N y a.z ⋏
  matEq R (matMul a.forward a.F L m m) L m ⋏
  matEq a.F (matMul a.back R m L m) m m ⋏
  integralRect p a.forward L m ⋏ integralRect p a.back m L

variable {U D : PTm 2} {p R L m N y z : PTm n}

theorem measured_frame (h : Γ ⊢[PRAAx] a.checks U p R L m N y) :
    Γ ⊢[PRAAx] fullColumns a.F m m ⋏ integralTranslates U a.D p a.F m m N y a.z :=
  .andI h.andE₁ h.andE₂.andE₁

theorem recovery (h : Γ ⊢[PRAAx] a.checks U p R L m N y) :
    Γ ⊢[PRAAx] fullColumns a.F m m ⋏ matEq a.F (matMul a.back R m L m) m m ⋏
      integralRect p a.back m L := by
  unfold checks at h
  ipra_rcases h as ⟨rank,_,_,rb,_,hb⟩
  exact .andI rank (.andI rb hb)

theorem measured_translates (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] a.checks U p R L m N y) :
    Γ ⊢[PRAAx] fullColumns R L m ⋏ integralTranslates U (readoutBody a.D) p R L m N y
      (readoutData a.forward a.back L m a.z) := by
  unfold checks at h
  ipra_rcases h as ⟨rank,act,ra,rb,ha,hb⟩
  exact .andI (full_of_recovery rank rb) (integralTranslates_readout hp act ra rb ha hb)

theorem measured_budget {F T s d f P v c Z V K β G : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] a.checks U p R L m N y)
    (src : Γ ⊢[PRAAx] fullColumns F s s) (g : Γ ⊢[PRAAx] integralGauges p F T s f)
    (e : Γ ⊢[PRAAx] commuting T s f) (per : Γ ⊢[PRAAx] periodic T s d f)
    (proj : Γ ⊢[PRAAx] weightedProjection U p P v c m N y)
    (scale : Γ ⊢[PRAAx] ramifiedScale Z T c V m s f)
    (price : Γ ⊢[PRAAx] pricedRestriction p K s β)
    (test : Γ ⊢[PRAAx] onRamified p a.F V F K T m s d f) :
    Γ ⊢[PRAAx] fullColumns R L m ⋏ localBudget (translateBlockBody U) p R L N m s
      (greedy199Param G zero (matMul (candidates P Z T m s f) (leftInverse F s s) m s s) m s y) β := by
  have read := a.measured_translates hp h
  unfold checks at h
  ipra_rcases h as ⟨rank,act,ra,_,ha,_⟩
  exact .andI read.andE₁ (budget_on_ramified hp src g e per rank ra ha act read.andE₂
    proj scale price test)

/-- Compress an integral action on the measured rows to the local row basis. -/
def ofRows (D : PTm 2) (p R L m z : PTm n) : Readout n :=
  let A := rowBasisSpan p R L m
  let B := rowBasisCoord p R L m
  ⟨rowBasis p R L m, A, B, readoutBody D, readoutData B A m L z⟩

theorem ofRows_checks (hp : Γ ⊢[PRAAx] prime p) (rank : Γ ⊢[PRAAx] fullColumns R L m)
    (tr : Γ ⊢[PRAAx] integralTranslates U D p R L m N y z) :
    Γ ⊢[PRAAx] (ofRows D p R L m z).checks U p R L m N y := by
  have wide := width_le rank
  have ra := rowBasis_span_eq p R L m hp wide
  have rb : Γ ⊢[PRAAx] matEq (rowBasis p R L m) (matMul (rowBasisCoord p R L m) R m L m) m m :=
    matEq_refl _ _ _
  have ha := rowBasisSpan_integral p R L m hp wide
  have hb := rowBasisCoord_integral p R L m hp wide
  have act := integralTranslates_readout hp tr rb ra hb ha
  exact .andI (row_basis_full hp rank) (.andI act (.andI ra (.andI rb (.andI ha hb))))

#print axioms recovery
#print axioms measured_translates
#print axioms measured_budget
#print axioms ofRows_checks

end Readout

end LeanProofs.IPRA.Analysis.RationalLocalClearing
