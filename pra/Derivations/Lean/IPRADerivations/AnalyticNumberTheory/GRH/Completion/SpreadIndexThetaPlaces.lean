import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexModulus
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexThetaCosts

/-! # Direct theta estimates at the exceptional primes

For each prime use either direct coefficient estimates or measured
estimates with a separate bound on the first column. The fixed field and dimension checks supply the
modulus and the shape of both tables. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.ThetaCosts

open_ipra
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt)
open SpreadRamifiedIndex (readings fixed_modulus)
open TerminalGramProducer (Rates)
open TerminalIndexSplit (scalar)
open TerminalLatticeSample (fixed fieldInput dimensions cutoff)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardBasis (simple)

variable (u : ThetaCosts 2) (a : TerminalTraceGram.Data 1) (cut r : PTm 1)
variable (s : SourceData) (P τ h k : PTm 1) (G V : PTm 2)

def change :=
  fixedCanonical a cut r (var 0) (var 1) u.left.extra zero zero

def atExceptions (f : Fm PTm 2) :=
  let p := var 0
  let x := (var 1 : PTm 2)
  let b := fixed a cut r
  let N := cutoff s P τ h k r b G V
  Fm.all (lt p (Syn.shift N) ⟶ prime p ⟶
    neg (simple s P τ h r (b.auxiliary r) (ZB.ofNat G) (ZB.ofNat V) p x
      (scalarAt (b.A r) x) (scalarAt b.degree x)) ⟶ f)

def exceptional :=
  atExceptions a cut r s P τ h k G V
    (u.tests a cut r (var 0) (scalar (var 0) (-s.rounded.val (var 0) (var 1))) (var 1))

def alternatives (W L : PTm 1) :=
  let p := (var 0 : PTm 2)
  let x := (var 1 : PTm 2)
  let q := scalar p (-s.rounded.val p x)
  atExceptions a cut r s P τ h k G V
    (u.common a cut r p x ⋏
      (u.direct a cut r p q x ⋎ u.measured a cut r p q (Syn.shift W) (Syn.shift L) x))

private theorem shifted (F : PTm 1) : scalarAt F (var 1 : PTm 2) = Syn.shift F :=
  TerminalWeightedWitness.read F

theorem readings_of_alternatives {Γ : List (Fm PTm 1)} {z : Rates} (W L : PTm 1)
    (field : Γ ⊢[PRAAx] fieldInput a cut r)
    (shape : Γ ⊢[PRAAx] dimensions a r z) (rank : Γ ⊢[PRAAx] le one r)
    (src : Γ ⊢[PRAAx] u.alternatives a cut r s P τ h k G V W L) :
    Γ ⊢[PRAAx] readings s P τ h k G V (fixed a cut r) W L r (u.change a cut r) := by
  have hm : Γ ⊢[PRAAx] le one a.degree := field.andE₁
  have hh := shape.andE₁
  have hr := shape.andE₂.andE₂.andE₂.andE₁
  have modp := fixed_modulus a cut r field
  unfold readings needed
  ipra_enter [hi,hp,bad] with [hm,hh,rank,hr]
  have t := ((src.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  refine u.clears_either a cut r (var 0) _ _ _ (var 1) hp ?_ (modp.allOpen.wk.wk.wk.impE hp) ?_ ?_ ?_ t.andE₁ t.andE₂
  · rw [shifted a.degree]
    exact hm
  · rw [shifted a.rows]
    exact hh
  · rw [shifted r]
    exact rank
  · rw [shifted r,shifted a.columns]
    exact hr

theorem readings_of_coefficients {Γ : List (Fm PTm 1)} {z : Rates} (W L : PTm 1)
    (field : Γ ⊢[PRAAx] fieldInput a cut r)
    (shape : Γ ⊢[PRAAx] dimensions a r z) (rank : Γ ⊢[PRAAx] le one r)
    (src : Γ ⊢[PRAAx] u.exceptional a cut r s P τ h k G V) :
    Γ ⊢[PRAAx] readings s P τ h k G V (fixed a cut r) W L r (u.change a cut r) := by
  refine u.readings_of_alternatives a cut r s P τ h k G V W L field shape rank ?_
  unfold alternatives atExceptions
  ipra_enter [hi,hp,bad]
  have t := ((src.allOpen.wk.wk.wk.impE hi).impE hp).impE bad
  exact .andI t.andE₁ (.orI₁ t.andE₂)

#print axioms readings_of_alternatives
#print axioms readings_of_coefficients

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack.ThetaCosts
