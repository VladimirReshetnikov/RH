import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalMinor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedLattice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedCompanion

/-! At a prime where the original action is integral, the power
and every replacement determinant of the standard basis are integral.
The standard basis determinant has valuation zero. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStandardPower

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (formula)
open GaussianPolynomialDeterminantTerms (cell)
open Primes (prime)
open RationalArithmetic (select_zero select_one)
open RationalDeterminantPrimeIntegral (integral integralRow integralMatrix subst_integralMatrix
  determinant_integral denominator_valuation_zero)
open RationalGaussianEmbedding (scalarOne)
open RationalMatrixProductDeterminant (product subst_product)
open RationalMonicPlaceIntegralCertificate (denominatorSyntax)
open RationalPrimeValuation (value nonzero subst_value subst_nonzero subst_ratio)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open TerminalIndexedCompanion (unit integral_unit)
open TerminalIndexedLattice (at_cell compose)
open TerminalLocalCoefficient (transfer)
open TerminalLocalConjugation (subst_operator)
open TerminalLocalDirections (ratio_one)
open TerminalLocalMinor (test)
open TerminalLocalPower (start advance)
open TerminalLocalProfile (operator)
open TerminalLocalReplacement (replace lookup subst_replace)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem syntax_eq (p A m : PTm n) :
    formula (denominatorSyntax p A m) = integralMatrix p A m := rfl

theorem integral_operator (p A m F : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] integralMatrix p A m) :
    Γ ⊢[PRAAx] integralMatrix p (operator A m F) m := by
  let W := operator (Syn.shift A) (Syn.shift m) (var 0)
  let S := denominatorSyntax (Syn.shift p) W (Syn.shift m)
  have all : Γ ⊢[PRAAx] .all (integralMatrix (Syn.shift p) W (Syn.shift m)) := by
    change Γ ⊢[PRAAx] .all (formula S)
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S,W,syntax_eq,subst_integralMatrix,subst_operator,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      unfold operator
      ipra_rw [start A m scalarOne] using [subst_integralMatrix]
      exact integral_unit _ _ hp
    · simp only [S,W,syntax_eq,subst_integralMatrix,subst_operator,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      ipra_step [ih] with [hp,a] using [subst_integralMatrix,subst_operator,Fermat.subst_prime]
      unfold operator
      ipra_rw [advance (Syn.shift A) (Syn.shift m) scalarOne (var 0)] using [subst_integralMatrix]
      exact compose _ _ _ _ hp ih a
  ipra_elim all at F using [W,subst_integralMatrix,subst_operator]

theorem integral_replace (p B C m i j : PTm n)
    (b : Γ ⊢[PRAAx] integralMatrix p B m) (c : Γ ⊢[PRAAx] integralMatrix p C m)
    (hj : Γ ⊢[PRAAx] lt j m) : Γ ⊢[PRAAx] integralMatrix p (replace B C m i j) m := by
  unfold integralMatrix integralRow
  ipra_enter [ha,hk] with [b,c,hj] using [subst_integralMatrix,subst_replace]
  ipra_scope [a,k] sh Δ shifting [i,j]
  refine transfer _ (lookup _ _ _ _ _ _ _ ha hk) ?_
  ipra_rcases eq_or_ne k i' as eq | ne with *
  · exact transfer _ (select_one _ _ _ (eqb_of_eq eq)) (at_cell _ _ _ _ _ c ha hj)
  · exact transfer _ (select_zero _ _ _ (eqb_of_ne ne)) (at_cell _ _ _ _ _ b ha hk)

theorem basis (p m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero (determinant (unit m) m) ⋏
      ZT.eq (value p (determinant (unit m) m)) (ZT.ofNat zero) := by
  have v := TerminalLocalDiagonal.valuation p m zero zero hp
  dsimp only at v
  ipra_rw [ratio_one p] at v using [subst_nonzero,subst_determinant,subst_value,
    TerminalLocalDiagonal.subst_diagonal,ZT.subst_eq]
  refine .andI v.andE₁ (ZT.derive ?_)
  unfold unit
  rw [ZT.toZ_eq v.andE₂]
  simp only [ZT.toZ,ZT.ofNat,sub_self]

theorem minor (p A m F i j : PTm n) (d : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (a : Γ ⊢[PRAAx] integralMatrix p A m)
    (hj : Γ ⊢[PRAAx] lt j m) (hd : Γ ⊢[PRAAx] zle d (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] test p (unit m) (product (operator A m F) (unit m) m) m i j d := by
  let D := determinant (replace (unit m) (product (operator A m F) (unit m) m) m i j) m
  have b := integral_unit p m hp
  have r := integral_replace p _ _ m i j b (compose _ _ _ _ hp (integral_operator p A m F hp a) b) hj
  have v := denominator_valuation_zero p D hp (determinant_integral _ _ _ hp r)
  have z : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p D) :=
    le_congr ((zero_add _).eqTrans v).eqSymm (.eqRefl _) (zero_le _)
  apply Prf.impI
  exact Prf.wk (by ipra_zle zsl z + zsl hd with -ZT.toZ_eq (basis p m hp).andE₂)

#print axioms integral_operator
#print axioms minor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalStandardPower
