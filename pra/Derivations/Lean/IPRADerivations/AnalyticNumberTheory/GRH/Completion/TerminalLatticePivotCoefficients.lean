import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotDigits

/-! Apply the scalar remainder test directly to the corrected element
at exceptional primes. The loss v can be any prime-dependent term. -/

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
open TerminalLatticeSpan (scaled single representation extend nonsingular monic gainPos gainNeg gain_at)
open TerminalLatticeSlope (test)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (localAt)
open TerminalWeightedPair (atInput)
open TerminalLatticeDescent (clearing by_digits subst_clearing)
open TerminalStandardBasis (simple)
variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData) (P τ h r : PTm 1)

variable (a : Data 1) (g w V : PTm 2)

def digitTest (p x v : PTm n) :=
  let b := atInput a x
  TerminalLatticeDescent.digits p b.F (b.H (scalarAt r x)) b.degree (directPos s τ h r p x) (directNeg s r p x) v

theorem digit_moments (p x v : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (h₀ : Γ ⊢[PRAAx] digitTest s τ h r a p x v) :
    Γ ⊢[PRAAx] moments p (clearing p v (scalarAt a.degree x)) (chargedAction s τ h r a p x)
      (scalarAt a.degree x) := by
  unfold chargedAction
  rw [TerminalWeightedPair.read r a x]
  let b := atInput a x
  let k := scalarAt r x
  have len : Γ ⊢[PRAAx] LeanProofs.IPRA.Foundations.SequenceComposition.length b.F ≐ b.degree :=
    LeanProofs.IPRA.Foundations.MasterCertificate.sequence_length _ _ _
  have f := (b.input_at k hm).andE₂
  have hx := TerminalLatticeSpan.charged p b.F (b.H k) (directCost s τ h r p x) b.degree _ _
    hm len f.andE₁ f.andE₂ (direct_ratio s τ h r p x hp)
  exact by_digits _ _ _ _ _ _ _ _ hp hm len f.andE₁ hx h₀

def digitNeeded (N x : PTm n) :=
  let z := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w)
      (var 0) z (scalarAt (a.A r) z) (scalarAt a.degree z)) ⟶
    digitTest s τ h r a (var 0) z (inst2 V (var 0) z))

def clearingProgram : PTm 2 := clearing (var 0) V (scalarAt a.degree (var 1))

theorem clearing_at (p x : PTm n) :
    inst2 (clearingProgram a V) p x = clearing p (inst2 V p x) (scalarAt a.degree x) := by
  simp only [inst2,clearingProgram,subst_clearing,subst_scalarAt,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem all_digits (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (ht : Γ ⊢[PRAAx] digitNeeded s P τ h r a g w V N x) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (clearingProgram a V))) N x := by
  refine all_moments _ _ _ _ _ _ _ _ _ _ _ hm ?_
  unfold momentsNeeded
  ipra_enter [hi,hp,bad] with [hm] using [subst_scalarAt]
  rw [clearing_at]
  exact digit_moments s τ h r a _ _ _ hp hm (((ht.allOpen.wk.wk.wk.impE hi).impE hp).impE bad)

#print axioms digit_moments
#print axioms clearing_at
#print axioms all_digits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
