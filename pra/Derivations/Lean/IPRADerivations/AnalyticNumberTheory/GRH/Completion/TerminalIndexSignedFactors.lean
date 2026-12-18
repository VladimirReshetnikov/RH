import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexUniform
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexDeterminants

/-! # Signed inverse charges from the two change determinants

The same change identity and the same two unpowered coefficient lists
serve for every power. The allowance is a single inequality at the
prime. The signed correction values may depend on the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 8600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open LeanProofs.IPRA.Foundations.SignedUniformColumns (uniform)
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalCrossScalar (rows shaped ready)
open TerminalIndexedCompanion (unit)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Two column blocks and their changes of coordinates at a prime. -/
structure Factors (n : ℕ) where
  L : PTm n
  R : PTm n
  A : PTm n
  d : PTm n
  B : PTm n
  e : PTm n
  left : ZT n
  right : ZT n

def coefficientTest (a : Data n) (k p A d : PTm n) (l : ZT n) :=
  RationalWeightedCompanion.rows p (scalar p l) (rows (solve a k A d) a.degree) a.degree

variable (s : SourceData) (P τ h r : PTm 1) (g v : ZB) (a : Data 1)

def Factors.checks (c : Factors n) (p x : PTm n) :=
  let z := atInput a x
  let k := scalarAt r x
  TerminalWeightedPrice.pair p (scalar p (-s.rounded.val p x))
    k z.modulus z.degree c.L c.R z.rowCount z.columnCount z.entryDegree ⋏
  identity z k c.L c.R c.A c.d c.B c.e ⋏ nonsingular z c.L c.R ⋏
  coefficientTest z k p c.A c.d c.left ⋏ coefficientTest z k p c.B c.e c.right ⋏
  zle (c.left+c.right) (allowance s τ h (a.auxiliary r) g v p x)

theorem Factors.local_at (c : Factors n) (p x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columnCount x))
    (test : Γ ⊢[PRAAx] c.checks s τ h r g v a p x) :
    Γ ⊢[PRAAx] localAt s P τ h r (a.auxiliary r) (uniform g P) (uniform v P)
      (a.A r) a.degree p x (unit (scalarAt a.degree x)) := by
  let z := atInput a x
  let k := scalarAt r x
  let u := a.auxiliary r
  dsimp only [checks] at test
  ipra_rcases test as ⟨cols,f,hy,l,b,price⟩
  have rk := ranks z k c.L c.R c.A c.d c.B c.e hm f hy
  have hd := (ready z.modulus z.degree c.A k c.d hm).andE₂.andE₂
  have he := (ready z.modulus z.degree c.B k c.e hm).andE₂.andE₂
  unfold identity Data.H TerminalCorrectedElement.element at f
  have eqs := reverse_pair z.F (det z k c.A c.d) (det z k c.B c.e) _ z.Z (changed z c.L c.R).D
    z.degree hm (sequence_length _ _ _) (shaped _ _) hd he rk.andE₁ rk.andE₂.andE₁ f
  have fee := uniform_fees s P τ h u g v p x z.degree c.left c.right price
  have src := matched_signed s P τ h r u (uniform g P) (uniform v P) z p x c.L c.R
    (solve z k c.A c.d) (solve z k c.B c.e) c.left c.right hp hm cols l b fee eqs
  exact at_prime s P τ h r (uniform g P) (uniform v P) a p x c.L c.R
    (solve z k c.A c.d) (solve z k c.B c.e) _ _ hp hm hr src

#print axioms Factors.local_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
