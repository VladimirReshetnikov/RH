import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeDilation

/-! An integral action of the computed inverse multiplied by
the permitted index pᵗ supplies the inclusion pᵗ B ⊆ D B.
The two changes of basis may have different determinants. -/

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

theorem inside_of_inverse (p F D c m B U : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (reg : Γ ⊢[PRAAx] regular (multiplicationMatrix F D m) m)
    (h : Γ ⊢[PRAAx] carries p (gain F (witness F D m) c m) B B U m) :
    Γ ⊢[PRAAx] TerminalIndexSplit.inside p c (action F D m) B U m := by
  refine .andI h.andE₁ ?_
  have a := compose (refl (action F D m) m) (symm h.andE₂)
  have b := symm (assoc (Γ := Γ) (action F D m) (gain F (witness F D m) c m) (lift B m) m)
  have ab := trans a b
  unfold gain at ab
  have k := TerminalIndexSplit.inverse_action F D m hm len hf hd reg
  have e := compose (refl (scaleMatrix c m) m) k
  have f := trans (commute_scale (action F D m) c (action F (witness F D m) m) m) e
  have g := compose f (refl (lift B m) m)
  have i := trans (TerminalLatticeMap.identity p B m hp).andE₂ (TerminalLatticeNeutral.right B m)
  have j := compose (refl (scaleMatrix c m) m) i
  have v := trans (assoc (scaleMatrix c m) (lift (TerminalIndexedCompanion.unit m) m) (lift B m) m) j
  have finish := trans ab (trans g v)
  exact finish

#print axioms inside_of_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
