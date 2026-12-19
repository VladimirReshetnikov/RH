import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeDirect

/-! A single recurrence on the corrected element replaces the three
recurrences for the changed Gram and the two inverses. The coefficients
may be any relation of the specified degree. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (scalarOne)
open RationalPrimeValuation (ratio)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalIndexEffective (request)
open TerminalIndexedCompanion (unit)
open TerminalIndexedMatrix (lift)
open TerminalLatticeSpan (single representation monic gainPos gainNeg gain_at)
open TerminalLatticeSlope (test)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalWeightedPair (atInput)
open TerminalIndexedRelation (relation)
open TerminalIndexedHomogeneous (adjusted)
open TerminalLatticeSpan (of_scalar charged)
open TerminalLatticeSlope (criterion)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData) (P τ h r : PTm 1)

def directTest (b : Data n) (p x C : PTm n) :=
  relation two b.F (b.H (scalarAt r x)) b.degree one zero zero zero C ⋏
    test p (directPos s τ h r p x) (directNeg s r p x) C b.degree

theorem direct_local (g v : PTm 2) (a : Data 1) (p x C : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (ht : Γ ⊢[PRAAx] directTest s τ h r (atInput a x) p x C) :
    Γ ⊢[PRAAx] localAt s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat v) (a.A r) a.degree p x
      (directBasis s τ h r p x (scalarAt (a.A r) x) (scalarAt a.degree x)) := by
  dsimp only [localAt]
  rw [TerminalWeightedPair.read r a x]
  let b := atInput a x
  let k := scalarAt r x
  let i := directPos s τ h r p x
  let j := directNeg s r p x
  let m := b.degree
  let D := b.H k
  let c := directCost s τ h r p x
  let J := adjusted p i j C m
  have len : Γ ⊢[PRAAx] LeanProofs.IPRA.Foundations.SequenceComposition.length b.F ≐ m :=
    LeanProofs.IPRA.Foundations.MasterCertificate.sequence_length _ _ _
  have hf := (b.input_at k hm).andE₂.andE₁
  have hd := (b.input_at k hm).andE₂.andE₂
  have gen := charged p b.F D c m i j hm len hf hd (direct_ratio s τ h r p x hp)
  have rel := TerminalIndexedUniform.transport p b.F D m one i j C hp len hf ht.andE₁
  have law := of_scalar p b.F D (TerminalLatticeSpan.scaled b.F D c m) m i j J hp hm len hf gen rel
  have coeff := TerminalIndexedHomogeneous.integral p i j C m hp ((criterion _ _ _ _ _).iffMpr ht.andE₂)
  exact direct_columns s P τ h r (a.auxiliary r) g v p x (b.A k) m J hp (.andI coeff law)

#print axioms direct_local

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
