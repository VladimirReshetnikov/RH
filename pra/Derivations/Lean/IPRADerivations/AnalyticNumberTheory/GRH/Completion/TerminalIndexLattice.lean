import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexCoordinatePrice

/-! Price the actual corrected Gram action after two independent
determinant changes on a common local lattice. The basis need not
be integral or unimodular. Only the basis determinant must be
nonzero. The changed Gram action needs no rank test. -/

set_option autoImplicit false
set_option maxHeartbeats 165000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalMatrixProductDeterminant (product)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalPrimeValuation (nonzero ratio)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarPowerGaussianEmbedding (power)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalEffectiveColumns (columns)
open TerminalIndexEffective (request)
open TerminalIndexedAction (action)
open TerminalIndexedMatrix (lift compose refl)
open TerminalInverseColumn (represented)
open TerminalLocalProfile (operator)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalWeightedPair (atInput)
open TerminalWeightedScalar (matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  (s : SourceData) (P τ h r u : PTm 1) (G V : ZB)

def pulled (p x D B U m : PTm n) :=
  pullback D B U m ⋏ matrix p (ratio p (request s one τ h p x) zero) U m

def gained (p x Y B T m : PTm n) :=
  let k := scalarAt r x
  coordinates Y B T m ⋏ matrix p (power (scalar p (-s.rounded.val p x)) (k+k)) T m

theorem lattice_columns (a : Data n) (p x D E Y B T U W : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B a.degree))
    (f : Γ ⊢[PRAAx] forward a.F D E (a.H (scalarAt r x)) Y a.degree)
    (y : Γ ⊢[PRAAx] gained s r p x (action a.F Y a.degree) B T a.degree)
    (l : Γ ⊢[PRAAx] pulled s τ h p x (action a.F D a.degree) B U a.degree)
    (b : Γ ⊢[PRAAx] pulled s τ h p x (action a.F E a.degree) B W a.degree)
    (hf : Γ ⊢[PRAAx] fees s P τ h u G V p x a.degree
      (ZT.ofNat (request s P τ h p x)) (ZT.ofNat (request s P τ h p x))) :
    Γ ⊢[PRAAx] columns s P τ h r u G V p x B
      (product (operator (a.A (scalarAt r x)) a.degree (scalarAt P x)) B a.degree) a.degree := by
  let X := a.H (scalarAt r x)
  have c := paired_coordinates a.F D E X Y B T U W a.degree f y.andE₁ l.andE₁ b.andE₁
  have source := a.input_at (scalarAt r x) hm
  have act := represented a.F X a.degree hm source.andE₂.andE₁ source.andE₂.andE₂
  have t := compose act (refl (lift B a.degree) a.degree)
  unfold coordinates at c
  have eq := TerminalIndexedMatrix.trans t c
  have int := paired_price p (scalarAt r x) (request s one τ h p x) a.degree T U W
    (s.rounded.val p x) hp y.andE₂ l.andE₂ b.andE₂
  have fee := paired_funded s P τ h r u G V p x a.degree hp hf
  exact TerminalWeightedPaid.paid s P τ h r u G V p x _ (a.A (scalarAt r x)) B
    (restored T U W a.degree) a.degree hp hn fee.andE₁ eq int fee.andE₂

theorem local_basis (g v : PTm 2) (a : Data 1) (p x L R C d J e B T U W : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hn : Γ ⊢[PRAAx] nonzero (determinant B (scalarAt a.degree x)))
    (f : Γ ⊢[PRAAx] identity (atInput a x) (scalarAt r x) L R C d J e)
    (y : let z := atInput a x
         Γ ⊢[PRAAx] gained s r p x (action z.F (changed z L R).D z.degree) B T z.degree)
    (l : let z := atInput a x
         Γ ⊢[PRAAx] pulled s τ h p x (action z.F (det z (scalarAt r x) C d) z.degree) B U z.degree)
    (b : let z := atInput a x
         Γ ⊢[PRAAx] pulled s τ h p x (action z.F (det z (scalarAt r x) J e) z.degree) B W z.degree) :
    Γ ⊢[PRAAx] localAt s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat v) (a.A r) a.degree p x B := by
  dsimp only [localAt]
  rw [TerminalWeightedPair.read r a x]
  let z := atInput a x
  let k := scalarAt r x
  exact lattice_columns s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat v) z p x
    (det z k C d) (det z k J e) (changed z L R).D B T U W hp hm hn f y l b
    (both_fees s P τ h (a.auxiliary r) g v p x z.degree)

#print axioms lattice_columns
#print axioms local_basis

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
