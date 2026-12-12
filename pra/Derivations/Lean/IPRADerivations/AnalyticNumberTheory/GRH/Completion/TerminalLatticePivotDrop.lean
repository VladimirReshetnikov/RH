import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotPrice

/-! Carry out a replacement only when it strictly lowers the
valuation. At a tie keep the basis unchanged. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def improves (a b : ZT n) := sg (monus (a.pos+b.neg) (b.pos+a.neg))
def move (p X B m : PTm n) := best p B (product X B m) m
def fixed (p X B m : PTm n) := zle (order p B m) (order p (move p X B m) m)
def pivot (p X B m : PTm n) :=
  let T := move p X B m
  select (improves (order p B m) (order p T m)) B T

ipra_subst improves [sg]
ipra_subst move
ipra_subst fixed
ipra_subst pivot

theorem stops (p X B m : PTm n) (h : Γ ⊢[PRAAx] fixed p X B m) :
    Γ ⊢[PRAAx] pivot p X B m ≐ B :=
  select_zero _ _ _ ((Common.congrSg h).eqTrans Signum.sg_zero)

private theorem decide (a b : ZT n) :
    Γ ⊢[PRAAx] zle a b ⋎ (improves a b ≐ one ⋏ zle (b + ZT.ofNat one) a) := by
  ipra_cases (lt_or_le (b.pos+a.neg) (a.pos+b.neg)) as [lt',le']
  · refine .orI₂ (.andI (Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ lt')) ?_)
    change _ ⊢[PRAAx] le (b.pos+one+a.neg) (a.pos+(b.neg+zero))
    ipra_le sl lt'
  · exact .orI₁ le'

theorem change (p X B m : PTm n) :
    Γ ⊢[PRAAx] fixed p X B m ⋎ (pivot p X B m ≐ move p X B m ⋏
      zle (order p (move p X B m) m + ZT.ofNat one) (order p B m)) := by
  ipra_cases (decide (order p B m) (order p (move p X B m) m)) as [a,b]
  · exact .orI₁ a
  · exact .orI₂ (.andI (select_one _ _ _ b.andE₁) b.andE₂)

theorem pivot_nonsingular (p X B m : PTm n)
    (h : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] nonzero (determinant (pivot p X B m) m) := by
  ipra_cases (change p X B m) as [a,b] with [h]
  · ipra_rw [stops p X B m a]
    exact h
  · ipra_rw [b.andE₁]
    exact safe_nonsingular _ _ _ _ h

#print axioms stops
#print axioms change
#print axioms pivot_nonsingular

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeDescent
