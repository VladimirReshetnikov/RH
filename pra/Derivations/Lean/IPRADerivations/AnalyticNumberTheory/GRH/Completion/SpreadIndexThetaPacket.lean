import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedDot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalThetaProjection

/-! # The local weight of a projected theta coordinate

There are three factors. The response table acts on the support
column first. The sum over the group acts on those results. Keep
all three weights separate until the two sums have been evaluated. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaPolynomial

open_ipra
open LeanProofs.IPRA.Analysis
open Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalIntegralColumns (weightedTail subst_weightedTail)
open RationalWeightedDot (column subst_column weighted_dot tail_column)
open RationalWeightedLocal (coefficients subst_coefficients)
open TerminalThetaProjection (classTable at_class subst_classTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p a b g A d N G X i j P t k : PTm n}

def actionBounds (p a g A d N G X : PTm n) :=
  column p g (group A) G (d+d) zero ⋏
  Fm.all (lt (var 0) (Syn.shift G) ⟶ weightedTail (Syn.shift p) (Syn.shift a)
    (response (Syn.shift A) (var 0)) (Syn.shift X) zero (Syn.shift N) (Syn.shift d))

ipra_subst actionBounds [subst_column,subst_group,subst_weightedTail,subst_response,
  Syn.subst_shift,Syn.shift_subst]

def packetBounds (p a b g A d N G X : PTm n) :=
  column p b (support A) X d zero ⋏ actionBounds p a g A d N G X

ipra_subst packetBounds [subst_column,subst_support,subst_actionBounds]

theorem chain_column (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] packetBounds p a b g A d N G X) :
    Γ ⊢[PRAAx] column p (multiply a b) (chains A d N G X) G (d+d) i := by
  unfold column
  have hs := h.andE₁
  ipra_enter [ht] with [hp,hi,hs] using [subst_prime,subst_column,subst_support,subst_multiply,
    subst_chains,subst_cell,subst_coefficients]
  ipra_rw [at_chain _ _ _ _ _ _ _ ht hi] using [subst_coefficients]
  exact weighted_dot hp (tail_column (h.andE₂.andE₂.allOpen.wk.impE ht) hi (zero_le _)) hs

theorem coordinate_bound (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] packetBounds p a b g A d N G X) :
    Γ ⊢[PRAAx] coefficients p (multiply (multiply a b) g) (coordinate A d N G X i)
      (succ (degree d)) :=
  weighted_dot hp (chain_column hp hi h) h.andE₂.andE₁

theorem class_column (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt j k)
    (h : Γ ⊢[PRAAx] packetBounds p a b g (cell P t j) d N G X) :
    Γ ⊢[PRAAx] column p (multiply (multiply a b) g) (classTable P d N k G X t) N (degree d) j := by
  unfold column
  ipra_enter [hi] with [hp,hj,h] using [subst_prime,subst_packetBounds,subst_multiply,
    subst_classTable,subst_cell,subst_degree,subst_coefficients]
  ipra_rw [at_class _ _ _ _ _ _ _ _ _ hi hj] using [subst_coefficients]
  exact coordinate_bound hp hi h

#print axioms chain_column
#print axioms coordinate_bound
#print axioms class_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaPolynomial
