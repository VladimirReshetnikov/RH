import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePivotProgram

/-! It suffices to observe a bounded number of powers at the primes
where the standard basis fails. Only G goes into the clock. -/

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
open TerminalLatticeDescent (run subst_run settled limit subst_limit bounded horizon floorTest finish)
open TerminalStandardBasis (simple exceptions chosen)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalPrimeValuation (nonzero)
variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData) (P τ h r : PTm 1)

variable (a : Data 1) (g v G : PTm 2)

def clock : PTm 2 := limit (var 0) G (scalarAt a.degree (var 1))

theorem clock_at (p x : PTm n) :
    inst2 (clock a G) p x = limit p (inst2 G p x) (scalarAt a.degree x) := by
  simp only [inst2,clock,subst_limit,subst_scalarAt,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

def moments (p Y X m : PTm n) :=
  nonzero (determinant Y m) ⋏ horizon p Y X m (limit p Y m) zero

def momentsNeeded (N x : PTm n) :=
  let z := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      (var 0) z (scalarAt (a.A r) z) (scalarAt a.degree z)) ⟶
    moments (var 0) (inst2 G (var 0) z) (chargedAction s τ h r a (var 0) z) (scalarAt a.degree z))

theorem all_moments (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (ht : Γ ⊢[PRAAx] momentsNeeded s P τ h r a g v G N x) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat v) (a.A r) a.degree
      (pivotChoice s P τ h r a g v (clock a G)) N x := by
  refine all_pivot _ _ _ _ _ _ _ _ _ _ _ ?_
  unfold pivotNeeded
  ipra_enter [hi,hp,bad] with [hm] using [subst_scalarAt]
  rw [clock_at]
  have b := ((ht.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  exact bounded _ _ _ _ hp hm b.andE₁ b.andE₂

#print axioms clock_at
#print axioms all_moments

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
