import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePriced

/-! Exceptional local comparison using only the two cofactor
identities and the coefficient valuations of the actual multipliers.
The three monic recurrences are computed, including when all three
power tables are singular. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCrossScalar (ready shaped)
open TerminalIndexEffective (request)
open TerminalIndexOrbit (residue_shape)
open TerminalIndexSplit (changed gainFactor)
open TerminalLatticeSpan (valuations gainPos gainNeg digitsAt field_relations gain_at)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalTraceGram (Data)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)} (f : Frames) (a : Data 1)
  (s : SourceData) (P τ h r : PTm 1)

def valueTests (p x H u C E W Z e b w z i j : PTm n) :=
  let c := f.changes a
  let m := scalarAt a.degree x
  let F := atInput (a.field r) x
  let k := scalarAt r x
  let d := inst2 (Changes.degree a) p x
  let t := request s one τ h p x
  length H ≐ succ u ⋏ gammaModulo F (inst2 c.scalarLeft p x) (inst2 c.scalarRight p x) d H ⋏
  cofactorIdentity p F.modulus m (inst2 c.selectedLeft p x) k d C e W w i t ⋏
  cofactorIdentity p F.modulus m (inst2 c.selectedRight p x) k d E b Z z j t ⋏
  valuations p F.F (f.reducedGram a r p x) (residue F.modulus m C e) (residue F.modulus m E b)
    m (gainPos s r p x) (gainNeg s r p x)

theorem local_of_values (g v : PTm 2) (p x H u C E W Z e b w z i j Y y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hr : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columns x))
    (hc : Γ ⊢[PRAAx] f.original a r x)
    (hy : Γ ⊢[PRAAx] length Y ≐ succ y) (hv : Γ ⊢[PRAAx] f.equation a r p x Y)
    (ht : Γ ⊢[PRAAx] f.valueTests a s τ h r p x H u C E W Z e b w z i j) :
    Γ ⊢[PRAAx] localAt s P τ h r ((a.field r).auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      ((a.field r).A r) a.degree p x (f.spanBasis a s r p x C E e b) := by
  let F := atInput (a.field r) x
  let m := scalarAt a.degree x
  let c := f.changes a
  let D := changed F (inst2 (c.leftTable a r) p x) (inst2 (c.rightTable a r) p x)
  let U := residue F.modulus m C e
  let V := residue F.modulus m E b
  unfold valueTests at ht
  ipra_rcases ht as ⟨len,eq,l,r',test⟩
  have d := ready F.modulus m D.pairing D.columnCount (D.entryDegree+D.entryDegree) hm
  have rel := field_relations p F.F (f.reducedGram a r p x) U V (gainFactor s r p x) m
    (gainPos s r p x) (gainNeg s r p x) hp hm (sequence_length _ _ _) (shaped _ _) d.andE₂.andE₂
    (residue_shape _ _ _ _ hm) (residue_shape _ _ _ _ hm) (gain_at s r p x hp) test
  exact f.local_of_span a s P τ h r g v p x H u C E W Z e b w z i j
    (digitsAt p F.F (f.reducedGram a r p x) m (gainPos s r p x) (gainNeg s r p x))
    (digitsAt p F.F U m zero zero) (digitsAt p F.F V m zero zero)
    Y y hp hm hr hc hy hv (.andI len (.andI eq (.andI l (.andI r' rel))))

#print axioms local_of_values

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.Frames
