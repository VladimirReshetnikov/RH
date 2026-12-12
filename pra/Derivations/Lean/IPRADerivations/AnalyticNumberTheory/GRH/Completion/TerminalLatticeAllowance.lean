import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeInverse

/-! The three coefficient tests refer only to the Gram element
and the two determinants. A single rational solver computes each
inverse before accounting for the allowed index. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open Primes (prime)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalPrimeValuation (ratio nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TerminalIndexSplit (scaleMatrix inside commute_scale)
open TerminalIndexedAction (action)
open TerminalIndexedMatrix (lift same mul trans symm compose refl assoc)
open TerminalInverseCheck (witness)
open TerminalInverseColumn (regular)
open TerminalLatticeMap (carries change_action)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open TerminalLatticeSlope (criterion test)
open TerminalCrossScalar (shaped)

def allowance (p F A D E m a b t : PTm n) :=
  test p a b (recurrence F A m) m ⋏
    test p t zero (recurrence F (witness F D m) m) m ⋏
    test p t zero (recurrence F (witness F E m) m) m

def localBasis (p F A D E c m t : PTm n) :=
  chargedBasis p F A (witness F D m) (witness F E m) c (ratio p t zero) m

private theorem from_slope_test (p F A c m a b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (ha : Γ ⊢[PRAAx] rowShape A m zero) (hc : Γ ⊢[PRAAx] c ≐ ratio p a b)
    (h : Γ ⊢[PRAAx] test p a b (recurrence F A m) m) :
    Γ ⊢[PRAAx] monic p (scaled F A c m) (TerminalIndexedCompanion.unit m) m
      (digitsAt p F A m a b) :=
  integral_relation p F A (scaled F A c m) m a b hp hm len hf (charged _ _ _ _ _ _ _ hm len hf ha hc)
    ((criterion _ _ _ _ _).iffMpr h)

theorem from_allowance (p F A D E c m a b t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (ha : Γ ⊢[PRAAx] rowShape A m zero) (hc : Γ ⊢[PRAAx] c ≐ ratio p a b)
    (h : Γ ⊢[PRAAx] allowance p F A D E m a b t) :
    Γ ⊢[PRAAx] chargedMaps p F A (witness F D m) (witness F E m) c (ratio p t zero) m
      (digitsAt p F A m a b) (digitsAt p F (witness F D m) m t zero)
      (digitsAt p F (witness F E m) m t zero) := by
  have x := from_slope_test p F A c m a b hp hm len hf ha hc h.andE₁
  have y := from_slope_test p F (witness F D m) (ratio p t zero) m t zero hp hm len hf
    (shaped _ _) (.eqRefl _) h.andE₂.andE₁
  have z := from_slope_test p F (witness F E m) (ratio p t zero) m t zero hp hm len hf
    (shaped _ _) (.eqRefl _) h.andE₂.andE₂
  exact charged_maps p F A (witness F D m) (witness F E m) c (ratio p t zero) m _ _ _
    hp hm hf ha (shaped _ _) (shaped _ _) (.andI x (.andI y z))

#print axioms from_allowance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
