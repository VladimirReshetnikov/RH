import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSourceTarget

/-! Keep the original signed exponent table while allowing a later
harmonic observation for the short and long gain comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceMeshPrice

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalGainTranspose (classOne allUnits supported_transpose)
open TerminalGainPrice (at_variable target)
open TerminalGainWeight (column column_reads)
open TerminalSourceBudget (weights rounding support rounded)
open TerminalSourceCredit (comparison count factor lossBound)
open TerminalSourceGain (copiesAt scale mesh norm)
open TerminalSourceTarget (charge)
open private settle from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSourceTarget

variable {Γ : List (Fm PTm 1)}

def value (s : SourceData) (M L : PTm 1) :=
  classOne s (column M L) s.far (var 0)+s.rank*allUnits s (column M L) s.far (var 0)

def check (s : SourceData) (r D S J M L : PTm 1) (v b g : ZT 1) :=
  let ask := target S L one v b
  let net := ZT.ofNat (charge s)*g-ZT.ofNat (J*rounding s M L)
  zle (ZT.ofNat J*(ZT.ofNat (factor s)*(ZT.ofNat (scale s)*ask)))
    (ZT.ofNat (D*(two*r))*(ZT.ofNat (factor s)*net-ZT.ofNat (J*lossBound s (fact L))))

theorem at_gain (s : SourceData) (r D S J M L : PTm 1) (v b g : ZT 1)
    (hQ : Γ ⊢[PRAAx] le one s.conductor)
    (hx : Γ ⊢[PRAAx] le one s.near) (hN : Γ ⊢[PRAAx] le s.near s.far)
    (hb : Γ ⊢[PRAAx] le one s.base) (div : Γ ⊢[PRAAx] dvd (s.conductor*s.far) s.base)
    (hp : Γ ⊢[PRAAx] le s.far s.exceptionPrime) (hJ : Γ ⊢[PRAAx] le one J)
    (gain : Γ ⊢[PRAAx] zle g (ZT.ofNat J*ZT.ofNat (value s M L)))
    (pay : Γ ⊢[PRAAx] check s r D S J M L v b g) :
    Γ ⊢[PRAAx] comparison s (weights s M L) r D (fact L) (rounding s M L) (target S L one v b) := by
  have exactSum := supported_transpose (Γ := Γ) s (column M L) (count s) (var 0)
  simp only [at_variable] at exactSum
  refine settle J (charge s) (factor s) _ _ _ _ (value s M L) g _ hJ ?_ gain pay
  exact exactSum hQ hx hN hb div (le_trans hp (le_succ_self _))

/-- The same place table can be priced with any later mesh and
 factorial horizon satisfying the ordinary gain guards. -/
theorem price (z : TerminalOrbitCeiling.Data) (s : SourceData) (r M L : PTm 1) (b : ZT 1)
    (guards : Γ ⊢[PRAAx] z.guards) (h : Γ ⊢[PRAAx] le (count s) z.cutoff)
    (hM : Γ ⊢[PRAAx] le one M) (hL : Γ ⊢[PRAAx] le (M*count s) L)
    (paid : Γ ⊢[PRAAx] le (mesh s r (count s) z.denominator) M)
    (hF : Γ ⊢[PRAAx] le one s.baseLogDen)
    (hQ : Γ ⊢[PRAAx] le one s.conductor)
    (hx : Γ ⊢[PRAAx] le one s.near) (hN : Γ ⊢[PRAAx] le s.near s.far)
    (hb : Γ ⊢[PRAAx] le one s.base) (div : Γ ⊢[PRAAx] dvd (s.conductor*s.far) s.base)
    (hp : Γ ⊢[PRAAx] le s.far s.exceptionPrime)
    (cost : Γ ⊢[PRAAx] le (factor s*ap2 (sumF (s.lossCost M (fact L))) (count s) (var 0))
      (lossBound s (fact L)))
    (gain : Γ ⊢[PRAAx] comparison s (weights s M L) r z.denominator (fact L) (rounding s M L)
      (target z.power L one z.exponent b)) :
    Γ ⊢[PRAAx] (norm z s r (count s)).price b := by
  let a := copiesAt s r
  have roundedGain := TerminalSourceGain.copied s (weights s M L) r (count s) M L z.denominator
    _ (rounding s M L) _ hF (support s M L hQ hx hN hb div) (le_refl _) (rounded s M L hp)
    (TerminalSourceCredit.cleared s (weights s M L) r z.denominator (fact L) _ (rounding s M L) _ hF cost gain)
  have logs := column_reads (Γ := Γ) M L (count s) (var 0)
  simp only [at_variable] at logs
  exact TerminalGainPrice.price a (column M L) (count s) z.cutoff (var 0) z.denominator z.power z.degree
    M L one z.exponent b guards.andE₂.andE₂ guards.andE₁ h hM hL
    (le_congr (.eqRefl _) (one_mul M).eqSymm paid) logs roundedGain

#print axioms at_gain
#print axioms price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceMeshPrice
