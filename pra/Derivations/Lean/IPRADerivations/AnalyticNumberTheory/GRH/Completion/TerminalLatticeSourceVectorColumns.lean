import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceVectorAction

/-! Supply the effective column tests without sampling any local
trace. On the nonsimple primes below the cutoff, one relation on
the first orbit of the charged action suffices. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalLatticeSource (integers)
open TerminalStandardBasis (simple)
open TerminalCorrectedGram (Data)
open TerminalOriginalPrimeExponent (SourceData)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (s : SourceData) (P τ h r : PTm 1) (a : Data 1) (g w : PTm 2)

def vectorNeeded (N x : PTm n) :=
  let z := Syn.shift x
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w)
      (var 0) z (scalarAt (a.A r) z) (scalarAt a.degree z)) ⟶
    vectorWitness (var 0) (chargedAction s τ h r a (var 0) z) (scalarAt a.degree z))

theorem vector_columns (N x : PTm n)
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (int : Γ ⊢[PRAAx] integers (scalarAt a.modulus x) (scalarAt a.degree x))
    (rank : Γ ⊢[PRAAx] TerminalEulerRank.test (scalarAt a.modulus x) (scalarAt a.degree x))
    (b : Γ ⊢[PRAAx] vectorNeeded s P τ h r a g w N x) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat g) (ZB.ofNat w) (a.A r) a.degree
      (pivotChoice s P τ h r a g w (clock a (observationProgram a (arithmeticTable a)))) N x := by
  refine charged_columns _ _ _ _ _ _ _ _ _ _ hm int rank ?_
  unfold productMonicNeeded
  ipra_enter [hi,hp,bad] with [hm] using [subst_scalarAt]
  ipra_scope p sh Δ shifting [x]
  have e := ((b.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  exact charged_vector s τ h r a p x' hp hm e

#print axioms vector_columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
