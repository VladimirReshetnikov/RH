import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeBlocksCarry

/-! Two monic equations on the unit columns suffice to build a
common stable lattice. Extend first by A, then by Y. Commutation
preserves the first inclusion at the second extension. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open RationalDeterminantPrimeIntegral (integral integralMatrix subst_integralMatrix integral_normalize)
open RationalArgmin (denominator_positive)
open RationalArithmetic (recode_guard)
open RationalGaussianEmbedding (embed embed_recode)
open RationalRowSpanGaussianEmbedding (matrix_lookup matrix_shape)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalLatticeMap (carries)
open SpreadCodedPAdicIntegrality (qIntegral)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open TerminalIndexedCompanion (unit subst_unit)
open TerminalLatticeSpan (monic subst_monic commutes subst_commutes single double extend transfer
  inherit_map representation nonsingular)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def satisfiesMonic (p A s : PTm n) :=
  Fm.ex (monic (Syn.shift p) (Syn.shift A) (unit (Syn.shift s)) (Syn.shift s) (var 0))

ipra_subst satisfiesMonic [Syn.subst_shift,Syn.shift_subst]

theorem equation {p A s C : PTm n} (h : Γ ⊢[PRAAx] monic p A (unit s) s C) :
    Γ ⊢[PRAAx] satisfiesMonic p A s := by
  refine .exI C ?_
  simpa only [subst_monic,subst_unit,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero] using h

def common (p A Y B s : PTm n) :=
  nonzero (determinant B s) ⋏ stable p (lift B s) (lift A s) s ⋏ stable p (lift B s) (lift Y s) s
ipra_subst common

theorem extend_twice (p A Y s C E : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (k : Γ ⊢[PRAAx] commutes Y (lift A s) s)
    (a : Γ ⊢[PRAAx] monic p A (unit s) s C) (y : Γ ⊢[PRAAx] monic p Y (unit s) s E) :
    Γ ⊢[PRAAx] common p A Y (double p A Y s) s := by
  have b := (TerminalStandardPower.basis p s hp).andE₁
  have l := nonsingular p A (unit s) s hp b
  have r := nonsingular p Y (single p A s) s hp l
  have u := extend p A (unit s) s C hp b a.andE₁ a.andE₂
  have t := inherit_map p Y (single p A s) s (lift A s) (representation p A (unit s) s C) hp l k u
  have v := extend p Y (single p A s) s E hp l y.andE₁ (transfer _ _ _ _ y.andE₂)
  exact .andI r (.andI (of_carries hp t) (of_carries hp v))

theorem common_basis (p A Y s : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (k : Γ ⊢[PRAAx] commutes Y (lift A s) s)
    (a : Γ ⊢[PRAAx] satisfiesMonic p A s) (y : Γ ⊢[PRAAx] satisfiesMonic p Y s) :
    Γ ⊢[PRAAx] common p A Y (double p A Y s) s := by
  ipra_obtain h := a with [hp,k,y] using [Fermat.subst_prime,subst_commutes,subst_lift,
    subst_satisfiesMonic,subst_common,TerminalLatticeSpan.subst_double]
  ipra_obtain g := y with [hp,k,h] using [Fermat.subst_prime,subst_commutes,subst_lift,
    subst_monic,subst_unit,subst_common,TerminalLatticeSpan.subst_double]
  exact extend_twice _ _ _ _ _ _ hp k h g

#print axioms equation
#print axioms extend_twice
#print axioms common_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeBlocks
