import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexExceptions
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexReservedGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexSignedFactors

/-! # A signed local test only at exceptional primes

Use the power basis everywhere. The direct action test is bounded
and decidable. Its failure is the only case that needs a change
of columns and two signed inverse determinant bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (bounded_decidable)
open LeanProofs.IPRA.Foundations.SignedUniformColumns (uniform)
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainPrice (at_variable)
open TerminalIndexSplit (Factors)
open TerminalIndexStack (powerBasis powerBasis_at)
open TerminalLatticeSample (charges fixed)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (simple condition test standard)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData) (P τ h r : PTm 1)
  (g v : ZB) (a : TerminalCorrectedGram.Data 1)

def exceptional (N x : PTm n) (c : Factors (n+1)) :=
  let p := var 0
  let z := Syn.shift x
  Fm.all (lt p (Syn.shift N) ⟶ prime p ⟶
    neg (simple s P τ h r (a.auxiliary r) (uniform g P) (uniform v P) p z
      (scalarAt (a.A r) z) (scalarAt a.degree z)) ⟶
    c.checks s τ h r g v a p z)

theorem signed_columns (N x : PTm n) (c : Factors (n+1))
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hk : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columnCount x))
    (src : Γ ⊢[PRAAx] exceptional s P τ h r g v a N x c) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (uniform g P) (uniform v P)
      (a.A r) a.degree (powerBasis a.degree) N x := by
  dsimp only [TerminalEffectiveColumns.tests]
  rw [powerBasis_at]
  ipra_enter [hi,hp] with [hm,hk] using [subst_scalarAt]
  ipra_scope p sh Δ shifting [x]
  have ex := (src.allOpen.wk.wk.impE hi).impE hp
  have dec := bounded_decidable (Γ := Δ)
    (condition s P τ h r (a.auxiliary r) (uniform g P) (uniform v P) (a.A r) a.degree) ![p,x']
  rw [test] at dec
  ipra_cases dec as [ok,bad] with [hp,hm,hk,ex]
  · exact standard _ _ _ _ _ _ _ _ _ _ _ _ _ hp ok
  · exact c.local_at s P τ h r g v a p x' hp hm hk (ex.impE bad)

def factorRows (m : PTm 1) :=
  signedRows s P τ h (powerBasis m) (uniform g P) (uniform v P)

variable {Δ : List (Fm PTm 1)}

theorem factor_places (f : TerminalTraceGram.Data 1) (L : PTm 1) (c : Factors 2)
    (hm : Δ ⊢[PRAAx] le one f.degree) (hr : Δ ⊢[PRAAx] le r f.columns)
    (hc : Δ ⊢[PRAAx] charges s h h) :
    let b := (factorRows s P τ h g v f.degree).input f L r
    (Δ ⊢[PRAAx] exceptional s P τ h r g v (fixed f L r) ((b.chart r).extent s) (var 0) c) →
    (Δ ⊢[PRAAx] b.localTests r s) := by
  intro b src
  unfold charges at hc
  ipra_rcases hc as ⟨digits,width,high,lifts,pos⟩
  have cap := TerminalIndexEffective.bound s P τ h h digits width high lifts pos
  have localData := signed_columns s P τ h r g v (fixed f L r) ((b.chart r).extent s) (var 0) c
    (by rw [at_variable]; exact hm) (by rw [at_variable,at_variable]; exact hr) src
  exact TerminalEffectiveColumns.checked s P τ h h r _ _ _ _ _ _ _ cap localData

#print axioms signed_columns
#print axioms factor_places

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
