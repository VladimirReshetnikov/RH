import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexOrbitCofactor

/-! At one prime use one local basis and its common companion relation
for the scaled Gram determinant and both indexed cofactors. The volume
test still compares the two actual Gram polynomials. -/

set_option autoImplicit false
set_option maxHeartbeats 395000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open Primes (prime)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCrossScalar (ready shaped)
open TerminalIndexEffective (request)
open TerminalIndexOrbit (coordinatesAt shifts minors image cofactorImage cofactor scaled stable_of_cofactor)
open TerminalIndexSplit (changed gainFactor dilate)
open TerminalIndexedAction (action)
open TerminalLocalCoefficient (coefficients)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalTraceGram (Data)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)} (f : Frames) (a : Data 1)
  (s : SourceData) (P τ h r : PTm 1)

def gainImage (p x B : PTm n) :=
  let c := f.changes a
  let F := atInput (a.field r) x
  let L := inst2 (c.leftTable a r) p x
  let R := inst2 (c.rightTable a r) p x
  dilate (gainFactor s r p x) (image F.F (changed F L R).D B F.degree) F.degree

def orbitTests (p x H u B C E W Z e b w z i j : PTm n) :=
  let c := f.changes a
  let m := scalarAt a.degree x
  let F := atInput (a.field r) x
  let k := scalarAt r x
  let d := inst2 (Changes.degree a) p x
  let t := request s one τ h p x
  length H ≐ succ u ⋏ gammaModulo F (inst2 c.scalarLeft p x) (inst2 c.scalarRight p x) d H ⋏
  minors p B (f.gainImage a s r p x B) m ⋏
  cofactor p F.modulus m (inst2 c.selectedLeft p x) k d C e W w i t B ⋏
  cofactor p F.modulus m (inst2 c.selectedRight p x) k d E b Z z j t B

theorem local_of_orbit (g v : PTm 2) (p x H u B C E W Z e b w z i j K A Y y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (hc : Γ ⊢[PRAAx] f.original a r x)
    (hy : Γ ⊢[PRAAx] length Y ≐ succ y) (hv : Γ ⊢[PRAAx] f.equation a r p x Y)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B (scalarAt a.degree x)))
    (ha : Γ ⊢[PRAAx] coefficients p A (scalarAt a.degree x))
    (hs : Γ ⊢[PRAAx] shifts (action (atInput (a.field r) x).F K (scalarAt a.degree x)) A B (scalarAt a.degree x))
    (ht : Γ ⊢[PRAAx] f.orbitTests a s τ h r p x H u B C E W Z e b w z i j) :
    Γ ⊢[PRAAx] localAt s P τ h r ((a.field r).auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      ((a.field r).A r) a.degree p x B := by
  let F := atInput (a.field r) x
  let m := scalarAt a.degree x
  let c := f.changes a
  let L := inst2 (c.leftTable a r) p x
  let R := inst2 (c.rightTable a r) p x
  let D := changed F L R
  unfold orbitTests at ht
  ipra_rcases ht as ⟨len,eq,test,left,right⟩
  have d := ready F.modulus m D.pairing D.columnCount (D.entryDegree+D.entryDegree) hm
  have t := scaled p F.F K D.D A B m (gainFactor s r p x) hp hm (shaped _ _) d.andE₂.andE₂ hn ha hs test
  have l := stable_of_cofactor p F.modulus m _ _ _ C e W w i _ B K A hp hm hn ha hs left
  have b' := stable_of_cofactor p F.modulus m _ _ _ E b Z z j _ B K A hp hm hn ha hs right
  exact f.local_from_frame a s P τ h r g v p x H u B
    (coordinatesAt A B (f.gainImage a s r p x B) m)
    (coordinatesAt A B (cofactorImage F.modulus m B C e) m)
    (coordinatesAt A B (cofactorImage F.modulus m B E b) m)
    C E W Z e b w z i j hp hm hr hc (f.ratio_of_equation a r p x Y y hm hy hv)
    (.andI len (.andI eq (.andI hn (.andI t (.andI l b')))))

#print axioms local_of_orbit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames
