import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeDirectPrice

/-! At each exceptional prime compute the new basis from the
corrected operator alone. Neither a factorization nor a relation
is part of the program. -/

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
open TerminalLatticeSpan (subst_single)
open TerminalStandardBasis (simple exceptions chosen)
open TerminalEffectivePrice (subst_request)
open RationalArithmetic (subst_multiply)
open RationalPrimeValuation (subst_ratio)
open private subst_gain from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePrograms

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData) (P τ h r : PTm 1)

variable (a : Data 1)

private theorem expand_cost (p x : PTm n) :
    directCost s τ h r p x =
      let t := ratio p (request s one τ h p x) zero
      multiply (multiply (gainFactor s r p x) t) t := rfl

private theorem subst_cost {k : ℕ} (σ : Fin n → PTm k) (p x : PTm n) :
    Syn.subst σ (directCost s τ h r p x) =
      directCost s τ h r (Syn.subst σ p) (Syn.subst σ x) := by
  simp only [expand_cost,subst_multiply,subst_ratio,subst_request,subst_gain,PTm.subst_zero]

ipra_subst directBasis [subst_single,subst_dilate,subst_cost]

def directProgram : PTm 2 :=
  directBasis s τ h r (var 0) (var 1) (scalarAt (a.A r) (var 1)) (scalarAt a.degree (var 1))

theorem directProgram_at (p x : PTm n) :
    inst2 (directProgram s τ h r a) p x =
      directBasis s τ h r p x (scalarAt (a.A r) x) (scalarAt a.degree x) := by
  simp only [inst2,directProgram,subst_directBasis,subst_scalarAt,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

variable (g v C : PTm 2)

def directNeeded (N x : PTm n) :=
  let z := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
      (var 0) z (scalarAt (a.A r) z) (scalarAt a.degree z)) ⟶
    directTest s τ h r (atInput a z) (var 0) z (inst2 C (var 0) z))

def directChoice :=
  chosen s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat v)
    (a.A r) a.degree (directProgram s τ h r a)

theorem all_direct (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (ht : Γ ⊢[PRAAx] directNeeded s P τ h r a g v C N x) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat v) (a.A r) a.degree
      (directChoice s P τ h r a g v) N x := by
  refine TerminalStandardBasis.reduce _ _ _ _ _ _ _ _ _ _ _ _ _ ?_
  dsimp only [exceptions]
  ipra_enter [hi,hp,bad] with [hm] using [subst_scalarAt]
  rw [directProgram_at]
  exact direct_local s P τ h r g v a _ _ _ hp hm (((ht.allOpen.wk.wk.wk.impE hi).impE hp).impE bad)

#print axioms directProgram_at
#print axioms all_direct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
