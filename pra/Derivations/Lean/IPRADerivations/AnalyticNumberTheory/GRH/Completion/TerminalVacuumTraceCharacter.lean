import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTraceAddresses
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceBoxCharacter

/-! # The trace exponent at the ordinary sign-table addresses

Use the same conductor, truncation, scale and shell addresses as
the reciprocal theorem. The right hand side reads the integral
coordinates directly, without using a word or shell rank. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.QuadraticRootLift (root)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.TraceBox
  (layout witnesses character admissible_of_witnesses pairing_on_arrays)
open LeanProofs.IPRA.Combinatorics.SignedBoxShell (shell position)
open TerminalVacuumUnmovedSeries (params limit)
open SpreadNeighborOrdinaryConductor (conductor)
open TerminalVacuumOrdinary (conductor_positive conductor_dvd)
open GaussianSignedBoxPairing (table pairing_at)
open GaussianSignedBoxSeries (base)
open GaussianNamedPiScale (data bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem supported_of_integral (F f g U V : ZB) (L P k x : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hn : Γ ⊢[PRAAx] le one (shell F (L*phi P) x))
    (e : Γ ⊢[PRAAx] layout F f g L (phi P) x)
    (h : Γ ⊢[PRAAx] witnesses f g U V L (phi P) P (root (num 2310) k) x) :
    Γ ⊢[PRAAx] supportedArray F L P k x :=
  .andI hn (admissible_of_witnesses F f g U V _ _ _ _ _ hp e h)

def tableBit (L P y k B s i t j : PTm n) :=
  let H := L*phi P
  let q := base H H (params L P (num 9239) y k) B
  inst3 (table support exponent) (GaussianSignedBoxPoints.position support s i q)
    (GaussianSignedBoxPoints.position support t j q) q

theorem table_on_arrays (F f g : ZB) (L P y k B s i t j x z : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hd : Γ ⊢[PRAAx] dvd P (pw (num 2310) k))
    (hx : Γ ⊢[PRAAx] occurs F L P y k x s i) (hz : Γ ⊢[PRAAx] occurs F L P y k z t j)
    (ex : Γ ⊢[PRAAx] layout F f g L (phi P) x) (ez : Γ ⊢[PRAAx] layout F f g L (phi P) z) :
    Γ ⊢[PRAAx] tableBit L P y k B s i t j ≐ character f g L (phi P) P (num 2310) x z := by
  have even : Γ ⊢[PRAAx] dvd two (num 2310 : PTm n) :=
    dvd_of_multiple (k := num 1155) (by ipra_ring)
  have pair := pairing_at support exponent (L*phi P) (L*phi P) (params L P (num 9239) y k)
    B s t i j hx.andE₁ hz.andE₁
  refine pair.eqTrans ((exponent_at L P y k s _ t _).eqTrans ?_)
  exact pairing_on_arrays F f g L _ P _ k s _ t _ x z hp hd even
    (selected L P y k s i hx.andE₁) (selected L P y k t j hz.andE₁)
    hx.andE₂ hz.andE₂ ex ez

def entry (F : ZB) (L P k x z : PTm n) :=
  let y := data two (two*P) (num 9239)
  let h := bound two (two*P) (num 9239)
  let H := L*phi P
  let p := params L P (num 9239) y k
  tableBit L P y k (limit L P (num 9239) h y) (shell F H x) (position support F H p x)
    (shell F H z) (position support F H p z)

def inputPair (F f g : ZB) (L P k x z : PTm n) :=
  (supportedArray F L P k x ⋏ supportedArray F L P k z) ⋏
  (layout F f g L (phi P) x ⋏ layout F f g L (phi P) z)

theorem character_at (F f g : ZB) (L a b x z : PTm n)
    (h : Γ ⊢[PRAAx] inputPair F f g L (conductor a b) (a+b+num 3) x z) :
    let P := conductor a b
    Γ ⊢[PRAAx] entry F L P (a+b+num 3) x z ≐ character f g L (phi P) P (num 2310) x z := by
  have hp := conductor_positive (Γ := Γ) a b
  exact table_on_arrays F f g L _ _ _ _ _ _ _ _ x z hp (conductor_dvd a b)
    (enumerate F L _ _ _ x hp h.andE₁.andE₁) (enumerate F L _ _ _ z hp h.andE₁.andE₂)
    h.andE₂.andE₁ h.andE₂.andE₂

theorem character_closed (F f g : ZB) :
    let P : PTm 5 := conductor (var 1) (var 2)
    let k : PTm 5 := var 1 + var 2 + num 3
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5
      (inputPair F f g (var 0) P k (var 3) (var 4) ⟶
        (entry F (var 0) P k (var 3) (var 4) ≐
          character f g (var 0) (phi P) P (num 2310) (var 3) (var 4))) :=
  closeUniv 5 (.impI (character_at F f g _ _ _ _ _ Prf.hyp0))

#print axioms supported_of_integral
#print axioms table_on_arrays
#print axioms character_at
#print axioms character_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTracePrograms
