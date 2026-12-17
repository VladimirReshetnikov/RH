import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMixedLocal

/-! # A common power basis with tests only at exceptional primes

The ordinary bounded test and the mixed graph proof both return the
unit basis. Only primes that fail the bounded test require bounds on
changed columns and scalar factorizations. -/

set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (bounded_decidable)
open Primes (prime)
open RationalGraphColumns (divisor subst_divisor)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalCorrectedGram (Data)
open TerminalIndexedCompanion (unit subst_unit)
open TerminalIndexSplit (scalar graphPrice subst_graphPrice)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (simple condition test standard)
open TerminalWeightedPair (atInput)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure MixedData (n : ℕ) where
  d : PTm n
  left : PTm n
  right : PTm n
  gammaLeft : PTm n
  gammaRight : PTm n
  mapLeft : PTm n
  mapRight : PTm n

def MixedData.checks (c : MixedData n) (a : Data n) (p q W L k : PTm n) :=
  a.entryDegree ≐ c.d+c.d ⋏
    comparisons a c.d c.left c.right c.gammaLeft c.gammaRight ⋏
    columnTests a p q W L k c.d c.left c.right c.gammaLeft c.gammaRight c.mapLeft c.mapRight

def MixedData.clears (c : MixedData n) (a : Data n) (p q W L k : PTm n) :=
  a.entryDegree ≐ c.d+c.d ⋏
    comparisons a c.d c.left c.right c.gammaLeft c.gammaRight ⋏
    graphTests a p q W L k c.d c.left c.right c.gammaLeft c.gammaRight

theorem MixedData.clears_of_checks {c : MixedData n} {a : Data n} {p q W L k : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (t : Γ ⊢[PRAAx] c.checks a p q W L k) :
    Γ ⊢[PRAAx] c.clears a p q W L k :=
  .andI t.andE₁ (.andI t.andE₂.andE₁ (graph_of_columns hp t.andE₂.andE₂))

def powerBasis (m : PTm 1) := unit (scalarAt m (var 1 : PTm 2))

theorem powerBasis_at (m : PTm 1) (p x : PTm n) :
    inst2 (powerBasis m) p x = unit (scalarAt m x) := by
  simp only [inst2,powerBasis,subst_unit,subst_scalarAt,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

variable (s : SourceData) (P τ h r : PTm 1) (G V : PTm 2) (a : Data 1)

def needed (W L N x : PTm n) (c : MixedData (n+1)) :=
  let p := var 0
  let z := Syn.shift x
  Fm.all (lt p (Syn.shift N) ⟶ prime p ⟶
    neg (simple s P τ h r (a.auxiliary r) (ZB.ofNat G) (ZB.ofNat V) p z
      (scalarAt (a.A r) z) (scalarAt a.degree z)) ⟶
    c.clears (atInput a z) p (scalar p (-s.rounded.val p z)) (Syn.shift W) (Syn.shift L) (scalarAt r z))

theorem all_mixed (W L N x : PTm n) (c : MixedData (n+1))
    (hm : Γ ⊢[PRAAx] le one (scalarAt a.degree x))
    (hk : Γ ⊢[PRAAx] le (scalarAt r x) (scalarAt a.columnCount x))
    (price : Γ ⊢[PRAAx] graphPrice s τ h (divisor W L (scalarAt r x)) x)
    (src : Γ ⊢[PRAAx] needed s P τ h r G V a W L N x c) :
    Γ ⊢[PRAAx] TerminalEffectiveColumns.tests s P τ h r (a.auxiliary r) (ZB.ofNat G) (ZB.ofNat V)
      (a.A r) a.degree (powerBasis a.degree) N x := by
  dsimp only [TerminalEffectiveColumns.tests]
  rw [powerBasis_at]
  ipra_enter [hi,hp] with [hm,hk,price] using [subst_scalarAt,subst_divisor,subst_graphPrice]
  ipra_scope p sh Δ shifting [x,W,L]
  have ex := (src.allOpen.wk.wk.impE hi).impE hp
  have dec := bounded_decidable (Γ := Δ)
    (condition s P τ h r (a.auxiliary r) (ZB.ofNat G) (ZB.ofNat V) (a.A r) a.degree) ![p,x']
  rw [test] at dec
  ipra_cases dec as [ok,bad] with [hp,hm,hk,price,ex]
  · exact standard _ _ _ _ _ _ _ _ _ _ _ _ _ hp ok
  · have t := ex.impE bad
    exact mixed_at_prime s P τ h r G V a p x' W' L' c.d c.left c.right c.gammaLeft
      c.gammaRight hp hm hk t.andE₁ price t.andE₂.andE₁ t.andE₂.andE₂

#print axioms MixedData.clears_of_checks
#print axioms all_mixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
