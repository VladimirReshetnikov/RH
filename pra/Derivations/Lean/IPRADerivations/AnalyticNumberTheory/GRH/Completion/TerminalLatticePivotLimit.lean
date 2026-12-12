import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotWindow

/-! The numerator valuation of one nonsingular observation matrix
bounds the length of a strictly decreasing chain of bases. -/

set_option autoImplicit false
set_option maxHeartbeats 325000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs subst_zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalArithmetic (select select_one select_zero subst_select)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalMatrixProductDeterminant (product subst_product)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open TerminalLocalReplacement (replace subst_replace)
open TerminalNewtonPrefix (subst_zle)
open TerminalIndexedCompanion (unit subst_unit)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalIndexedColumn (equal subst_equal)
open TerminalIndexedLattice (walk subst_walk at_cell)
open RationalDeterminantPrimeIntegral (integral integralMatrix integralRow subst_integralMatrix)
open RationalDeterminantPrimeIntegral (denominator_valuation_zero determinant_integral)
open RationalPrimeValuation (value_multiply congr_value)
open RationalMatrixProductDeterminant (determinant_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def limit (p G m : PTm n) := succ (order p G m).pos
ipra_subst limit

private theorem integral_order (p Y m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralMatrix p Y m) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (order p Y m) := by
  have hv := denominator_valuation_zero p (determinant Y m) hp (determinant_integral p Y m hp h)
  let v := order p Y m
  change Γ ⊢[PRAAx] le (zero+v.neg) (v.pos+zero)
  exact le_congr ((zero_add _).eqTrans hv).eqSymm (.eqRefl _) (zero_le _)

private theorem allowance (v : ZT n) :
    Γ ⊢[PRAAx] zle (-ZT.ofNat (succ v.pos) + ZT.ofNat one) (-v) := by
  change Γ ⊢[PRAAx] le (zero + one + v.pos) (v.neg + (succ v.pos + zero))
  ipra_le sl (zero_le v.neg)

theorem product_floor (p G B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hg : Γ ⊢[PRAAx] nonzero (determinant G m)) (hb : Γ ⊢[PRAAx] nonzero (determinant B m))
    (h : Γ ⊢[PRAAx] integralMatrix p (product G B m) m) :
    Γ ⊢[PRAAx] zle (-ZT.ofNat (limit p G m) + ZT.ofNat one) (order p B m) := by
  have u := value_multiply _ _ _ hp hg hb
  have e := congr_value _ _ _ hp u.andE₁ (determinant_product G B m)
  have a := integral_order _ _ _ hp h
  have b := allowance (Γ := Γ) (order p G m)
  unfold limit order
  unfold order at a b
  ipra_zle zsl a + zsl b with -ZT.toZ_eq e.andE₂ - ZT.toZ_eq u.andE₂

theorem bounded (p G X m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hg : Γ ⊢[PRAAx] nonzero (determinant G m))
    (h : Γ ⊢[PRAAx] horizon p G X m (limit p G m) zero) :
    Γ ⊢[PRAAx] settled p X m (limit p G m) := by
  let N := limit p G m
  have v := window p G X m N N hm h
  have g := guarded _ _ _ _ _ _ zero v (by ipra_le 0)
  unfold guard at g
  ipra_rw [TerminalIndexedLattice.start] at g using [subst_integralMatrix]
  exact finish _ _ _ _ hp (product_floor p G _ m hp hg (descent _ _ _ _ hp).andE₁ g)

#print axioms product_floor
#print axioms bounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent
