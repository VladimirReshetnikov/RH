import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeRegular

/-! Compare the actual determinants before inversion. Both index
allowances refer to constant-normalized relations for the original
determinants. The Gram multiplier still pays the signed gain.
No local rank assumption enters this branch. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open Primes (prime)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalPrimeValuation (ratio)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalCrossScalar (ready shaped)
open TerminalIndexEffective (request)
open TerminalInverseCheck (witness)
open TerminalLatticeSpan (firstMap secondMap thirdMap charged_maps original_paid
  originalPrice recurrence
  inside_of_inverse digitsAt gainPos gainNeg gain_at)
open TerminalIndexedHomogeneous (adjusted)
open TerminalLatticeSlope (test)
open private from_slope_test from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeAllowance
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  (s : SourceData) (P τ h r : PTm 1)

def originalPrices (a : Data n) (p x L R C G d J K : PTm n) :=
  let k := scalarAt r x
  let t := request s one τ h p x
  test p (gainPos s r p x) (gainNeg s r p x) (recurrence a.F (changed a L R).D a.degree) a.degree ⋏
    originalPrice p a.F (det a k C d) a.degree J t ⋏
    originalPrice p a.F (det a k G d) a.degree K t

theorem local_from_original (g v : PTm 2) (a : Data 1) (p x L R C G d J K : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (id : Γ ⊢[PRAAx] identity (atInput a x) (scalarAt r x) L R C d G d)
    (hsrc : Γ ⊢[PRAAx] originalPrices s τ h r (atInput a x) p x L R C G d J K) :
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
  let U := secondMap p X Y Z m (adjusted p t zero J m)
  let W := thirdMap p X Y Z m (adjusted p t zero K m)
  have ha := (ready b.modulus m (changed b L R).pairing b.columnCount (b.entryDegree+b.entryDegree) hm).andE₂.andE₂
  have hd := (ready b.modulus m C k d hm).andE₂.andE₂
  have he := (ready b.modulus m G k d hm).andE₂.andE₂
  have u := original_paid p b.F D m J t hp hm (sequence_length _ _ _) (shaped _ _) hd hsrc.andE₂.andE₁
  have w := original_paid p b.F E m K t hp hm (sequence_length _ _ _) (shaped _ _) he hsrc.andE₂.andE₂
  have a' := from_slope_test p b.F A c m (gainPos s r p x) (gainNeg s r p x)
    hp hm (sequence_length _ _ _) (shaped _ _) ha (gain_at s r p x hp) hsrc.andE₁
  have q := charged_maps p b.F A (witness b.F D m) (witness b.F E m) c e m
    (digitsAt p b.F A m (gainPos s r p x) (gainNeg s r p x)) (adjusted p t zero J m) (adjusted p t zero K m)
    hp hm (shaped _ _) ha (shaped _ _) (shaped _ _) (.andI a' (.andI u.andE₂ w.andE₂))
  have l := inside_of_inverse p b.F D e m B U hp hm (sequence_length _ _ _) (shaped _ _)
    hd u.andE₁ q.andE₂.andE₂.andE₁
  have z := inside_of_inverse p b.F E e m B W hp hm (sequence_length _ _ _) (shaped _ _)
    he w.andE₁ q.andE₂.andE₂.andE₂
  exact local_images s P τ h r g v a p x L R C d G d B T U W hp hm
    (.andI q.andE₁ (.andI id (.andI q.andE₂.andE₁ (.andI l z))))

#print axioms local_from_original

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
