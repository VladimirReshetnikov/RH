import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexFactorRank

/-! Compute the two local factors from polynomial matrices of the
selected rank. Each is reduced by the same monic modulus as the
global corrected action. The inverse lists are the literal outputs
of the rational multiplication solver. -/

set_option autoImplicit false
set_option maxHeartbeats 125000
set_option maxRecDepth 8200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open Primes (prime)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalPrimeValuation (ratio)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalCrossScalar (rows shaped ready)
open TerminalIndexEffective (request)
open TerminalInverseColumn (regular inverse)
open TerminalOriginalPrimeExponent (SourceData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def det (a : Data n) (k A d : PTm n) :=
  TerminalCrossScalar.scalar a.modulus a.degree A k d

def solve (a : Data n) (k A d : PTm n) :=
  inverse (multiplicationMatrix a.F (det a k A d) a.degree) a.degree

def identity (a : Data n) (k L R A d B e : PTm n) :=
  forward a.F (det a k A d) (det a k B e) (a.H k) (changed a L R).D a.degree

def nonsingular (a : Data n) (L R : PTm n) :=
  regular (multiplicationMatrix a.F (changed a L R).D a.degree) a.degree

theorem ranks (a : Data n) (k L R A d B e : PTm n)
    (hm : Γ ⊢[PRAAx] le one a.degree)
    (f : Γ ⊢[PRAAx] identity a k L R A d B e) (hy : Γ ⊢[PRAAx] nonsingular a L R) :
    Γ ⊢[PRAAx] regular (multiplicationMatrix a.F (det a k A d) a.degree) a.degree ⋏
      regular (multiplicationMatrix a.F (det a k B e) a.degree) a.degree ⋏ regular (a.A k) a.degree := by
  have y := (ready a.modulus a.degree (changed a L R).pairing a.columnCount
    (a.entryDegree+a.entryDegree) hm).andE₂.andE₂
  exact all_regular a.F (det a k A d) (det a k B e) (a.H k) (changed a L R).D a.degree hm
    (shaped _ _) (ready _ _ A k d hm).andE₂.andE₂ (ready _ _ B k e hm).andE₂.andE₂
    (a.input_at k hm).andE₂.andE₂ y f hy

variable (s : SourceData) (P τ h r u : PTm 1)

def paid (a : Data n) (k p x A d : PTm n) :=
  TerminalWeightedCompanion.rows p (ratio p (request s one τ h p x) zero)
    (rows (solve a k A d) a.degree) a.degree

theorem of_determinants (G V : PTm 2) (a : Data n) (p x L R A d B e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one a.degree)
    (cols : Γ ⊢[PRAAx] TerminalWeightedPrice.pair p (scalar p (-s.rounded.val p x))
      (scalarAt r x) a.modulus a.degree L R a.rowCount a.columnCount a.entryDegree)
    (f : Γ ⊢[PRAAx] identity a (scalarAt r x) L R A d B e)
    (hy : Γ ⊢[PRAAx] nonsingular a L R)
    (l : Γ ⊢[PRAAx] paid s τ h a (scalarAt r x) p x A d)
    (b : Γ ⊢[PRAAx] paid s τ h a (scalarAt r x) p x B e) :
    let i := ZT.ofNat (request s P τ h p x)
    let k := scalarAt r x
    Γ ⊢[PRAAx] regular (a.A k) a.degree ⋏ tests s P τ h r u (ZB.ofNat G) (ZB.ofNat V)
      a p x L R (solve a k A d) (solve a k B e) i i := by
  intro i k
  have rk := ranks a k L R A d B e hm f hy
  have hd := (ready a.modulus a.degree A k d hm).andE₂.andE₂
  have he := (ready a.modulus a.degree B k e hm).andE₂.andE₂
  unfold identity Data.H TerminalCorrectedElement.element at f
  have eqs := reverse_pair a.F (det a k A d) (det a k B e) _ a.Z (changed a L R).D a.degree
    hm (sequence_length _ _ _) (shaped _ _) hd he rk.andE₁ rk.andE₂.andE₁ f
  exact .andI rk.andE₂.andE₂ (matched s P τ h r u G V a p x L R (solve a k A d)
    (solve a k B e) hp hm cols l b eqs)

#print axioms ranks
#print axioms of_determinants

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
