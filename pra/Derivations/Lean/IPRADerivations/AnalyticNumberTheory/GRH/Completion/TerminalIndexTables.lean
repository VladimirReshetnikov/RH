import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexRemainder

/-! Test two new column blocks against the original corrected Gram
determinant. The only index data are the two inverse determinant
polynomials in the common power basis and their signed costs. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open Primes (prime)
open RationalMatrixProductDeterminant (product)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalMonicSplitProduct (productRemainder product_remainder_shape)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalCrossScalar (rows shaped ready)
open TerminalEffectiveColumns (columns)
open TerminalIndexedCompanion (unit)
open TerminalLocalProfile (operator)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  (s : SourceData) (P τ h r u : PTm 1) (G V : ZB)

def changed (a : Data n) (L R : PTm n) := {a with left := L, right := R}

def tests (a : Data n) (p x L R U W : PTm n) (l b : ZT n) :=
  let m := a.degree
  let k := scalarAt r x
  let Y := (changed a L R).D
  let Z := productRemainder a.F (rows W m) Y m
  TerminalWeightedPrice.pair p (scalar p (-s.rounded.val p x)) k a.modulus m
    L R a.rowCount a.columnCount a.entryDegree ⋏
  restore p a.F (a.H k) (rows U m) Z m (scalarAt P x) l ⋏
  restore p a.F Z (rows W m) Y m (scalarAt P x) b ⋏
  fees s P τ h u G V p x m l b

theorem from_tables (a : Data n) (p x L R U W : PTm n) (l b : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) a.columnCount)
    (src : Γ ⊢[PRAAx] tests s P τ h r u G V a p x L R U W l b) :
    Γ ⊢[PRAAx] columns s P τ h r u G V p x (unit a.degree)
      (product (operator (a.A (scalarAt r x)) a.degree (scalarAt P x)) (unit a.degree) a.degree)
      a.degree := by
  let m := a.degree
  let k := scalarAt r x
  let Y := (changed a L R).D
  let Z := productRemainder a.F (rows W m) Y m
  dsimp only [tests] at src
  ipra_rcases src as ⟨cols,restoreL,restoreR,budget⟩
  have f := TerminalLocalBasis.field _ _ _ cols.andE₁
  have y := (ready a.modulus m (changed a L R).pairing a.columnCount
    (a.entryDegree+a.entryDegree) hm).andE₂.andE₂
  have z := product_remainder_shape (Γ := Γ) a.F (rows W m) Y m
  have left := of_restore p a.F (a.H k) (rows U m) Z m (scalarAt P x) l hp hm
    (sequence_length _ _ _) (shaped _ _) (a.input_at k hm).andE₂.andE₂ (shaped _ _) z f restoreL
  have right := of_restore p a.F Z (rows W m) Y m (scalarAt P x) b hp hm
    (sequence_length _ _ _) (shaped _ _) z (shaped _ _) y f restoreR
  have w := TerminalWeightedPair.from_columns (changed a L R) p (scalar p (-s.rounded.val p x)) k hp hm hr cols
  exact bilateral s P τ h r u G V p x (a.A k) (multiplicationMatrix a.F (rows U m) m)
    (multiplicationMatrix a.F Z m) (multiplicationMatrix a.F (rows W m) m)
    (multiplicationMatrix a.F Y m) m l b hp left right w budget

theorem at_prime (a : Data 1) (p x L R U W : PTm n) (l b : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columnCount x))
    (src : Γ ⊢[PRAAx] tests s P τ h r (a.auxiliary r) G V (atInput a x) p x L R U W l b) :
    Γ ⊢[PRAAx] localAt s P τ h r (a.auxiliary r) G V (a.A r) a.degree p x (unit (scalarAt a.degree x)) := by
  dsimp only [localAt]
  rw [TerminalWeightedPair.read r a x]
  exact from_tables s P τ h r (a.auxiliary r) G V (atInput a x) p x L R U W l b hp hm hr src

#print axioms from_tables
#print axioms at_prime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
