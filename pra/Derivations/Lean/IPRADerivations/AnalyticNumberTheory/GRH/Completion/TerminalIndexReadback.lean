import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexSupport

/-! Every prime has the required index allowance for all translates.
The power of the action is applied after forming the effective
integer exponent, as in the local matrix tests. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexEffective

open_ipra
open Primes (prime)
open QuarticTaylorBudgets (strictBinaryLength subst_strictBinaryLength)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainPrice (at_variable)
open TerminalIndexTable (row)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceGain (scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} (s : SourceData) (P τ h k : PTm 1)

def request (p x : PTm n) :=
  let get (v : PTm 1) := scalarAt v x
  get P*get τ*exponentAt (get s.twist) p (get s.far) (get s.exceptionPrime) (get s.modulus)
    (get s.lifts) (get s.placeCount) (get s.near*get s.base) (get s.base) (get h)

def ready (x : PTm n) :=
  let get (v : PTm 1) := scalarAt v x
  le (strictBinaryLength (get s.base)*get s.baseLogDen) (num 3*get s.baseLogNum) ⋏
    le (get h) (two*get k) ⋏ le (get s.far) (get s.exceptionPrime) ⋏
    le one (get s.lifts) ⋏ le one (get (scale s))

ipra_subst ready [subst_scalarAt,subst_strictBinaryLength]

theorem funded (p x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (r : Γ ⊢[PRAAx] ready s h k x) :
    Γ ⊢[PRAAx] le (request s P τ h p x) (row s P (τ*k) p x) := by
  dsimp only [ready] at r
  ipra_rcases r as ⟨digits,width,high,hm,hd⟩
  have paid := covered (scalarAt s.twist x) p _ _ (scalarAt s.modulus x) _
    (scalarAt s.placeCount x) (scalarAt s.near x*scalarAt s.base x) _ _ _ _ _
    digits width hp high hm
  apply Division.le_quo_of_mul_le (Common.pos_of_one_le hd)
  rw [s.loss_at]
  have prod : scalarAt (τ*k) x = scalarAt τ x*scalarAt k x := by simp only [scalarAt,PTm.subst_mul]
  have den : scalarAt (scale s) x =
      TerminalOriginalPrimeLoss.denominator (scalarAt s.far x) (scalarAt s.baseLogDen x) := by
    simp only [scalarAt,scale,SourceData.subst_denominator]
  rw [prod,den]
  dsimp only [request]
  ipra_le 𝔞 (scalarAt P x*scalarAt τ x)*sl paid

def allPrimes :=
  let y := Syn.shift (var 0 : PTm 1)
  Fm.all (prime (var 0) ⟶ le (request s P τ h (var 0) y) (row s P (τ*k) (var 0) y))

theorem bound {Δ : List (Fm PTm 1)}
    (digits : Δ ⊢[PRAAx] le (strictBinaryLength s.base*s.baseLogDen) (num 3*s.baseLogNum))
    (width : Δ ⊢[PRAAx] le h (two*k)) (high : Δ ⊢[PRAAx] le s.far s.exceptionPrime)
    (hm : Δ ⊢[PRAAx] le one s.lifts) (hd : Δ ⊢[PRAAx] le one (scale s)) :
    Δ ⊢[PRAAx] allPrimes s P τ h k := by
  have r : Δ ⊢[PRAAx] ready s h k (var 0) := by
    simp only [ready,at_variable]
    exact .andI digits (.andI width (.andI high (.andI hm hd)))
  dsimp only [allPrimes]
  ipra_enter [hp] with [r] using [subst_ready]
  exact funded s P τ h k _ _ hp r

#print axioms funded
#print axioms bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexEffective
