import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexColumn

/-! Local membership of the scaled unit in each determinant image
supplies the two inverse prices on the ordinary prime branch. -/

set_option autoImplicit false
set_option maxHeartbeats 115000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open Primes (prime)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalPrimeValuation (ratio)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalCrossScalar (shaped ready)
open TerminalIndexedAction (action)
open TerminalIndexEffective (request)
open TerminalInverseColumn (regular)
open TerminalOriginalPrimeExponent (SourceData)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData) (τ h : PTm 1)

def containsUnit (a : Data n) (k p x A d Y : PTm n) :=
  onUnit p (action a.F (det a k A d) a.degree) Y a.degree (ratio p (request s one τ h p x) zero)

theorem price_of_unit (a : Data n) (k p x A d Y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (rk : Γ ⊢[PRAAx] regular (multiplicationMatrix a.F (det a k A d) a.degree) a.degree)
    (hit : Γ ⊢[PRAAx] containsUnit s τ h a k p x A d Y) :
    Γ ⊢[PRAAx] paid s τ h a k p x A d :=
  column_digits p a.F (det a k A d) Y a.degree (ratio p (request s one τ h p x) zero)
    hp hm (sequence_length _ _ _) (shaped _ _) (ready _ _ A k d hm).andE₂.andE₂ rk hit

theorem branch_of_units (r : PTm 1) (a : Data n) (p x L R A d B e U V : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (cols : Γ ⊢[PRAAx] TerminalWeightedPrice.pair p (scalar p (-s.rounded.val p x))
      (scalarAt r x) a.modulus a.degree L R a.rowCount a.columnCount a.entryDegree)
    (f : Γ ⊢[PRAAx] identity a (scalarAt r x) L R A d B e)
    (hy : Γ ⊢[PRAAx] nonsingular a L R)
    (l : Γ ⊢[PRAAx] containsUnit s τ h a (scalarAt r x) p x A d U)
    (b : Γ ⊢[PRAAx] containsUnit s τ h a (scalarAt r x) p x B e V) :
    Γ ⊢[PRAAx] branch s τ h r a p x L R A d B e := by
  have rk := ranks a (scalarAt r x) L R A d B e hm f hy
  have t := price_of_unit s τ h a (scalarAt r x) p x A d U hp hm rk.andE₁ l
  have u := price_of_unit s τ h a (scalarAt r x) p x B e V hp hm rk.andE₂.andE₁ b
  exact .andI cols (.andI f (.andI hy (.andI t u)))

#print axioms price_of_unit
#print axioms branch_of_units

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
