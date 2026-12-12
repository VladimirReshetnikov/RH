import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSourceBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalOriginalGainTranspose

/-! Pay the archimedean exponent with a lower bound on the two
place sums. A common positive denominator is allowed for the
comparison with smoothed sums. The exceptional prime contributes
to the loss and rounding terms only. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceTarget

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open PolynomialBisection (zle_scale_cancel)
open TerminalGainPrice (at_variable target)
open TerminalGainWeight (column)
open TerminalOriginalGainTranspose (supported_transpose classOne allUnits)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceBudget (rounding gainCheck)
open TerminalSourceCredit (count factor lossBound)
open TerminalSourceGain (mesh length scale)

variable {Γ : List (Fm PTm 1)}

def charge (s : SourceData) := s.baseLogDen*s.baseLogDen*s.lifts

def value (s : SourceData) (r D : PTm 1) :=
  let w := column (mesh s r (count s) D) (length s r (count s) D)
  classOne s w s.far (var 0)+s.rank*allUnits s w s.far (var 0)

def check (s : SourceData) (r D S J : PTm 1) (v b g : ZT 1) :=
  let M := mesh s r (count s) D
  let L := length s r (count s) D
  let ask := target S L one v b
  let net := ZT.ofNat (charge s)*g-ZT.ofNat (J*rounding s M L)
  zle (ZT.ofNat J*(ZT.ofNat (factor s)*(ZT.ofNat (scale s)*ask)))
    (ZT.ofNat (D*(two*r))*(ZT.ofNat (factor s)*net-ZT.ofNat (J*lossBound s (fact L))))

private theorem settle {n : ℕ} {Δ : List (Fm PTm n)} (J K F A V B x y : PTm n) (g b : ZT n)
    (hJ : Δ ⊢[PRAAx] le one J) (eq : Δ ⊢[PRAAx] x ≐ K*y)
    (gain : Δ ⊢[PRAAx] zle g (ZT.ofNat J*ZT.ofNat y))
    (pay : Δ ⊢[PRAAx] zle (ZT.ofNat J*b)
      (ZT.ofNat A*(ZT.ofNat F*(ZT.ofNat K*g-ZT.ofNat (J*V))-ZT.ofNat (J*B)))) :
    Δ ⊢[PRAAx] zle b (ZT.ofNat A*(ZT.ofNat F*(ZT.ofNat x-ZT.ofNat V)-ZT.ofNat B)) := by
  have lower : Δ ⊢[PRAAx] le (K*y) x := le_congr (.eqRefl _) eq.eqSymm (le_refl _)
  apply zle_scale_cancel hJ
  ipra_zle zsl pay + 𝔞 (A*F*K)*zsl gain + 𝔞 (A*F*J)*sl lower

theorem at_gain (s : SourceData) (r D S J : PTm 1) (v b g : ZT 1)
    (hQ : Γ ⊢[PRAAx] le one s.conductor)
    (hx : Γ ⊢[PRAAx] le one s.near) (hN : Γ ⊢[PRAAx] le s.near s.far)
    (hb : Γ ⊢[PRAAx] le one s.base) (div : Γ ⊢[PRAAx] dvd (s.conductor*s.far) s.base)
    (hp : Γ ⊢[PRAAx] le s.far s.exceptionPrime) (hJ : Γ ⊢[PRAAx] le one J)
    (gain : Γ ⊢[PRAAx] zle g (ZT.ofNat J*ZT.ofNat (value s r D)))
    (pay : Γ ⊢[PRAAx] check s r D S J v b g) :
    Γ ⊢[PRAAx] gainCheck s r D S v b := by
  let w := column (mesh s r (count s) D) (length s r (count s) D)
  have exactSum := supported_transpose (Γ := Γ) s w (count s) (var 0)
  simp only [at_variable] at exactSum
  refine settle J (charge s) (factor s) _ _ _ _ (value s r D) g _ hJ ?_ gain pay
  exact exactSum hQ hx hN hb div (le_trans hp (le_succ_self _))

#print axioms at_gain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceTarget
