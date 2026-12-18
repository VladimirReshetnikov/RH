import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicActionNorm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexNormRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexStackIdentity

/-! # Local Gram gain from two changes of columns

Work with the two original stacks. Charge the combined valuation
of their coordinate determinants against the index allowance.
The volume and gamma factors are handled separately by the norm rows. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalMonicRepresentation (value_change)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (ratio nonzero value)
open TerminalCorrectedGram (Data)
open TerminalCrossScalar (ready shaped)
open TerminalIndexSplit (changed det leftChange rightChange forward_of_stacks)
open TerminalWeightedPrice (integral price)

variable {n : ℕ} {Γ : List (Fm PTm n)} (z : Data n)

def indexNorm (A d : PTm n) := norm z.F (det z z.columnCount A d) z.degree

def gramNorm (L R : PTm n) := norm z.F (changed z L R).D z.degree

theorem stack_value (p L R A d B e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one z.degree)
    (l : Γ ⊢[PRAAx] leftChange z.left L z.entryDegree z.rowCount z.columnCount A d)
    (r : Γ ⊢[PRAAx] rightChange z.right R z.entryDegree z.rowCount z.columnCount B e)
    (hn : Γ ⊢[PRAAx] nonzero (gramNorm z L R)) :
    Γ ⊢[PRAAx] ZT.eq (value p (gramNorm z L R))
      (value p (indexNorm z B e)+(value p (indexNorm z A d)+value p (norm z.F z.D z.degree))) :=
  value_change p z.F (det z z.columnCount A d) (det z z.columnCount B e) z.D
    (changed z L R).D z.degree hp hm (shaped _ _) (ready _ _ _ _ _ hm).andE₂.andE₂
    (ready _ _ _ _ _ hm).andE₂.andE₂ (ready _ _ _ _ _ hm).andE₂.andE₂
    (ready _ _ _ _ _ hm).andE₂.andE₂ (forward_of_stacks z z.left z.right L R A d B e hm l r) hn

theorem gram_of_stacks (p k c L R A d B e : PTm n) (a : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one z.degree)
    (hr : Γ ⊢[PRAAx] le k z.columnCount)
    (l : Γ ⊢[PRAAx] leftChange z.left L z.entryDegree z.rowCount z.columnCount A d)
    (r : Γ ⊢[PRAAx] rightChange z.right R z.entryDegree z.rowCount z.columnCount B e)
    (hn : Γ ⊢[PRAAx] nonzero (gramNorm z L R))
    (cols : Γ ⊢[PRAAx] TerminalWeightedPrice.pair p (ratio p a.neg a.pos) k z.modulus z.degree L R
      z.rowCount z.columnCount z.entryDegree)
    (cap : Γ ⊢[PRAAx] zle (value p (indexNorm z A d)+value p (indexNorm z B e))
      (ZT.ofNat z.degree*ZT.ofNat (two*c))) :
    Γ ⊢[PRAAx] gram p k c a z := by
  have eq := stack_value z p L R A d B e hp hm l r hn
  have gain := price p z.degree (k+k) (gramNorm z L R) (-a) hp hn
    (integral _ _ _ _ _ _ _ _ _ _ hp hm hr cols)
  unfold gram
  ipra_zle zsl gain + zsl cap with -ZT.toZ_eq eq

#print axioms stack_value
#print axioms gram_of_stacks

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm
