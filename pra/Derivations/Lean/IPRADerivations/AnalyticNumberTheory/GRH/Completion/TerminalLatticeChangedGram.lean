import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeAllowance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalInverseRank

/-! Nonvanishing of the changed Gram norm propagates backwards
through the forward identity to both selected determinant actions.
Their inverses are computed before applying the prescribed index
bounds. The two containment proofs use the same joint lattice. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open Primes (prime)
open RationalMonicScalarNorm (norm multiplicationMatrix)
open RationalPrimeValuation (ratio nonzero)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalCrossScalar (ready shaped)
open TerminalIndexEffective (request)
open TerminalInverseCheck (witness)
open TerminalLatticeSpan (firstMap secondMap thirdMap localBasis allowance from_allowance
  inside_of_inverse digitsAt gainPos gainNeg gain_at)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  (s : SourceData) (P τ h r : PTm 1)

def basisFor (a : Data n) (p x L R C G d : PTm n) :=
  let k := scalarAt r x
  localBasis p a.F (changed a L R).D (det a k C d) (det a k G d) (gainFactor s r p x)
    a.degree (request s one τ h p x)

def allowed (a : Data n) (p x L R C G d : PTm n) :=
  let k := scalarAt r x
  nonzero (norm a.F (changed a L R).D a.degree) ⋏
    allowance p a.F (changed a L R).D (det a k C d) (det a k G d)
      a.degree (gainPos s r p x) (gainNeg s r p x) (request s one τ h p x)

theorem local_from_allowance (g v : PTm 2) (a : Data 1) (p x L R C G d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (id : Γ ⊢[PRAAx] identity (atInput a x) (scalarAt r x) L R C d G d)
    (hsrc : Γ ⊢[PRAAx] allowed s τ h r (atInput a x) p x L R C G d) :
    Γ ⊢[PRAAx] localAt s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat v) (a.A r)
      a.degree p x (basisFor s τ h r (atInput a x) p x L R C G d) := by
  let b := atInput a x
  let m := b.degree
  let k := scalarAt r x
  let t := request s one τ h p x
  let A := (changed b L R).D
  let D := det b k C d
  let E := det b k G d
  let B := basisFor s τ h r b p x L R C G d
  let c := gainFactor s r p x
  let e := ratio p t zero
  let X := TerminalLatticeSpan.scaled b.F A c m
  let Y := TerminalLatticeSpan.scaled b.F (witness b.F D m) e m
  let Z := TerminalLatticeSpan.scaled b.F (witness b.F E m) e m
  let T := firstMap p X Y Z m (digitsAt p b.F A m (gainPos s r p x) (gainNeg s r p x))
  let U := secondMap p X Y Z m (digitsAt p b.F (witness b.F D m) m t zero)
  let W := thirdMap p X Y Z m (digitsAt p b.F (witness b.F E m) m t zero)
  have hy := TerminalInverseRank.regular_of_nonzero (multiplicationMatrix b.F A m) m hsrc.andE₁
  have reg := ranks b k L R C d G d hm id hy
  have ha := (ready b.modulus m (changed b L R).pairing b.columnCount (b.entryDegree+b.entryDegree) hm).andE₂.andE₂
  have q := from_allowance p b.F A D E c m (gainPos s r p x) (gainNeg s r p x) t hp hm
    (sequence_length _ _ _) (shaped _ _) ha (gain_at s r p x hp) hsrc.andE₂
  have l := inside_of_inverse p b.F D e m B U hp hm (sequence_length _ _ _) (shaped _ _)
    (ready b.modulus m C k d hm).andE₂.andE₂ reg.andE₁ q.andE₂.andE₂.andE₁
  have z := inside_of_inverse p b.F E e m B W hp hm (sequence_length _ _ _) (shaped _ _)
    (ready b.modulus m G k d hm).andE₂.andE₂ reg.andE₂.andE₁ q.andE₂.andE₂.andE₂
  exact local_images s P τ h r g v a p x L R C d G d B T U W hp hm
    (.andI q.andE₁ (.andI id (.andI q.andE₂.andE₁ (.andI l z))))

#print axioms local_from_allowance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
