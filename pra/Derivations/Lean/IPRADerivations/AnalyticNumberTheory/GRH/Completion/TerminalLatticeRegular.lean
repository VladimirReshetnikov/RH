import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePreimage

/-! The unit preimage gives regularity of the entire multiplication
matrix. Thus the pre-inversion test needs no determinant nonzero
hypothesis, for either the change or the changed Gram matrix. -/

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

open RationalMonicSplitProduct (productRemainder)
open TerminalCrossScalar (rows)
open TerminalIndexedColumn (join restrict)
open TerminalIndexedCompanion (unit)
open TerminalInverseColumn (read represented first_column)
open TerminalIndexedHomogeneous (adjusted)

theorem regular_of_relation (F D m C : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (e : Γ ⊢[PRAAx] constantRelation (multiplicationMatrix F D m) C m) :
    Γ ⊢[PRAAx] regular (multiplicationMatrix F D m) m := by
  let X := multiplicationMatrix F D m
  let T := preimage X C m
  let W := rows (read T m) m
  let Y := action F W m
  let Z := productRemainder F D W m
  have u := TerminalIndexedAction.product F D W m hm len hf
  have v := compose (symm (represented F D m hm hf hd)) (refl Y m)
  have r := trans u v
  have w := TerminalIndexedColumn.compose (lift X m) (first_column (Γ := Γ) F T m)
  have z := join (restrict r) (join w (preimage_first X C m e))
  have id := TerminalInverseUnit.identity F Z m z
  have b := TerminalInverseUnit.identity F (TerminalLocalConstant.constant RationalGaussianEmbedding.scalarOne m) m
    (restrict (TerminalLatticeNeutral.constant_one F m hm))
  have d := trans (symm (TerminalLatticeNeutral.constant_one F m hm)) b
  have a := trans (trans d (symm id)) r
  have hi := TerminalInverseRank.regular_of_nonzero (unit m) m
    (TerminalStandardPower.basis two m (Γ := Γ) PhiLower.prime_two).andE₁
  exact TerminalIndexSplit.rank_factor (unit m) X Y m a hi

theorem original_paid (p F D m C t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (h : Γ ⊢[PRAAx] originalPrice p F D m C t) :
    Γ ⊢[PRAAx] regular (multiplicationMatrix F D m) m ⋏
      monic p (scaled F (witness F D m) (ratio p t zero) m)
        (unit m) m (adjusted p t zero C m) := by
  have a := regular_of_relation F D m C hm len hf hd h.andE₁
  exact .andI a (reciprocal _ _ _ _ _ _ hp hm len hf hd a h)

#print axioms regular_of_relation
#print axioms original_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
