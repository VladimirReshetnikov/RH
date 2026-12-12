import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeReadback

/-! The determinant countercharge is tested on X itself. Given a
constant-normalized relation ∑ Cⱼ X^(m−j) = 1, it suffices to pay
vₚ(Cⱼ) + (m−j)t ≥ 0. The zero coefficients are omitted. -/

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

open TerminalLatticeSlope (test criterion)
open TerminalIndexedHomogeneous (adjusted)
open TerminalCrossScalar (shaped)
open TerminalIndexSplit (inverse_action commute)
open TerminalInverseColumn (represented)

def originalPrice (p F D m C t : PTm n) :=
  constantRelation (multiplicationMatrix F D m) C m ⋏ test p t zero C m

theorem inverse_undo (F D m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (reg : Γ ⊢[PRAAx] regular (multiplicationMatrix F D m) m) :
    Γ ⊢[PRAAx] undo (multiplicationMatrix F D m) (multiplicationMatrix F (witness F D m) m) m := by
  have d := represented F D m hm hf hd
  have u := represented F (witness F D m) m hm hf (shaped _ _)
  have z := inverse_action F D m hm len hf hd reg
  exact trans (compose u d) (trans (commute F (witness F D m) D m) z)

theorem reciprocal (p F D m C t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (reg : Γ ⊢[PRAAx] regular (multiplicationMatrix F D m) m)
    (h : Γ ⊢[PRAAx] originalPrice p F D m C t) :
    Γ ⊢[PRAAx] monic p (scaled F (witness F D m) (ratio p t zero) m)
      (TerminalIndexedCompanion.unit m) m (adjusted p t zero C m) := by
  let U := witness F D m
  have r := reverse_relation _ _ C m (inverse_undo F D m hm len hf hd reg) h.andE₁
  have b := read_relation F U (multiplicationMatrix F U m) C m hm len hf
    (uncharged two F U m hm len hf (shaped _ _)) r
  have a := TerminalIndexedUniform.transport p F U m one t zero C hp len hf b
  have z := charged p F U (ratio p t zero) m t zero hm len hf (shaped _ _) (.eqRefl _)
  have i := TerminalIndexedHomogeneous.integral p t zero C m hp ((criterion _ _ _ _ _).iffMpr h.andE₂)
  exact .andI i (of_scalar p F U (scaled F U (ratio p t zero) m) m t zero _ hp hm len hf z a)

#print axioms inverse_undo
#print axioms reciprocal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
