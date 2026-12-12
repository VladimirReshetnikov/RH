import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStandardCutoff

/-! The standard basis now covers signed local gains as well as
integral actions. Inspect the two original polynomial blocks with
their selected-column shifts and the actual monic coefficient list.
The test has no powered matrices or replacement determinants. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedPair

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open Primes (prime)
open RationalMatrixProductDeterminant (product)
open RationalScalarPowerGaussianEmbedding (power)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalCrossScalar (shaped ready)
open TerminalEffectiveColumns (columns)
open TerminalIndexedCompanion (unit)
open TerminalLatticeNeutral (neutral)
open TerminalLatticeUntwisted (isOne)
open TerminalLocalProfile (operator)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  (s : SourceData) (P τ h r u : PTm 1) (G V : ZB)

def tested (p x : PTm n) (a : Data n) (δ : ZT n) :=
  TerminalWeightedPrice.pair p (multiplier s p x δ) (scalarAt r x) a.modulus a.degree
    a.left a.right a.rowCount a.columnCount a.entryDegree ⋏
  fees s P τ h r u G V p x a.degree δ

theorem standard (a : Data n) (p x : PTm n) (δ : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) a.columnCount)
    (g : Γ ⊢[PRAAx] isOne a.F a.G a.degree) (z : Γ ⊢[PRAAx] isOne a.F a.Z a.degree)
    (tests : Γ ⊢[PRAAx] tested s P τ h r u G V p x a δ) :
    let A := a.A (scalarAt r x)
    let B := unit a.degree
    Γ ⊢[PRAAx] columns s P τ h r u G V p x B (product (operator A a.degree (scalarAt P x)) B a.degree)
      a.degree := by
  intro A B
  have hd := (ready a.modulus a.degree a.pairing a.columnCount (a.entryDegree+a.entryDegree) hm).andE₂.andE₂
  have id := neutral a.F a.D a.G a.Z a.degree (a.auxiliary (scalarAt r x)) hm (sequence_length _ _ _)
    (shaped _ _) hd (shaped _ _) g z
  have map := action p A _ a.degree hp id
  have int := from_columns a p (multiplier s p x δ) (scalarAt r x) hp hm hr tests.andE₁
  have f := funded s P τ h r u G V p x a.degree δ hp tests.andE₂
  exact TerminalWeightedPaid.paid s P τ h r u G V p x _ A B _ a.degree hp
    (TerminalStandardPower.basis p a.degree hp).andE₁ f.andE₁ map int f.andE₂

def atInput (a : Data 1) (x : PTm n) : Data n :=
  ⟨scalarAt a.modulus x,scalarAt a.degree x,scalarAt a.left x,scalarAt a.right x,
   scalarAt a.rowCount x,scalarAt a.columnCount x,scalarAt a.entryDegree x,
   scalarAt a.gamma x,scalarAt a.volume x⟩

theorem read (a : Data 1) (x : PTm n) :
    scalarAt (a.A r) x = (atInput a x).A (scalarAt r x) := by
  change scalarAt (TerminalCorrectedElement.matrix a.F a.D a.G a.Z a.degree (a.auxiliary r)) x =
    TerminalCorrectedElement.matrix (atInput a x).F (atInput a x).D (atInput a x).G
      (atInput a x).Z (atInput a x).degree ((atInput a x).auxiliary (scalarAt r x))
  simp only [scalarAt,TerminalStandardCutoff.subst_matrix,atInput,Data.F,Data.D,Data.G,Data.Z,
    Data.pairing,Data.auxiliary,TerminalLocalPair.subst_scalar,TerminalCrossGram.subst_gram,
    TerminalCrossScalar.subst_rows,PTm.subst_add,PTm.subst_monus]

theorem at_prime (a : Data 1) (p x : PTm n) (δ : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columnCount x))
    (g : Γ ⊢[PRAAx] isOne (atInput a x).F (atInput a x).G (scalarAt a.degree x))
    (z : Γ ⊢[PRAAx] isOne (atInput a x).F (atInput a x).Z (scalarAt a.degree x))
    (tests : Γ ⊢[PRAAx] tested s P τ h r (a.auxiliary r) G V p x (atInput a x) δ) :
    Γ ⊢[PRAAx] localAt s P τ h r (a.auxiliary r) G V (a.A r) a.degree p x (unit (scalarAt a.degree x)) := by
  dsimp only [localAt]
  rw [read r a x]
  exact standard s P τ h r (a.auxiliary r) G V (atInput a x) p x δ hp hm hr g z tests

#print axioms standard
#print axioms at_prime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedPair
