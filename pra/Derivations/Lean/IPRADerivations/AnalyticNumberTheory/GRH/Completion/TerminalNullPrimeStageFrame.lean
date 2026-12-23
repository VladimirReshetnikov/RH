import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageAtTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageShortHit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTowerFrameJet
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.Mobius
import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # Fourier comparison on the network of a filling

At the last digit of the trace degree the prime stage already carries
the cyclotomic routes and the curve gaps. The same identification
applies after marking the short orbit. -/

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open LiftSubst.Theta (comparison frameCurve frameTop comparison_of_fourier_frame)
open MinorSubst (degreeWord volume)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem short_at_trace (a : PrimeStage n) (r V G Z L i W : PTm n) :
    (a.atTrace r V G Z).shortStage L i W = (a.shortStage L i W).atTrace r V G Z := rfl

theorem curve_guard (a : PrimeStage n) (ok : Γ ⊢[PRAAx] a.valid)
    (odd : Γ ⊢[PRAAx] par a.d ≐ one) :
    Γ ⊢[PRAAx] a.branch.guard a.p := by
  obtain ⟨s,d,p,q,D,places,x,N,b,m,h,j,g,M,t⟩ := a
  unfold valid at ok
  ipra_rcases ok as ⟨hp,_,_,_,_,_,_,_,_,_,_,side⟩
  cases s with
  | inert => exact hp.andE₁
  | ramified => exact (Mobius.rem_par p).eqTrans ((congrAp1 parF side.andE₁).eqTrans odd)

variable {M : PRAModel} {x : M.V}

/-- The comparison in the reading of either a plain or a marked row.
The curve, the denominator clearing and the top coefficient are tested
at the same network and lift. -/
theorem comparison_at_trace (a : PrimeStage 1) (gen : Generated M x)
    (f Gt : PTm 2) (S r V G Z c u k Cc Xc Cr y h w : PTm 1)
    (ok : (a.atTrace r V G Z).valid ∈ theory M x) (odd : (par a.d ≐ one) ∈ theory M x)
    (hc : le two c ∈ theory M x) (hu : neg (dvd a.p u) ∈ theory M x)
    (hdiv : dvd a.D (WordField.size a.p c) ∈ theory M x) (hk : neg (dvd a.p k) ∈ theory M x) :
    let v := (a.atTrace r V G Z).network S r V a.rank
    let d := a.traceDegree r V a.rank G Z
    let D := a.branch.denominator a.p
    let I := a.branch.rate a.p
    let L := volume v.Q a.rank r
    (le one d ∈ theory M x → frameCurve a.branch v (theory M x) f d D I c u Cc Xc y h w) →
    (∀ j : PTm 1, degreeWord d L j d ∈ theory M x →
      integral a.p (multiply (natCode (pw a.p (d+quo d D))) (inst2 Gt j (var 0))) ∈ theory M x) →
    (le one d ∈ theory M x → ∀ j : PTm 1, degreeWord d L j d ∈ theory M x →
      frameTop v a.rank d D c u a.D k Cr y h j (inst2 Gt j (var 0)) ∈ theory M x) →
    comparison v (theory M x) a.rank D d Gt := by
  intro v d D I L curve ints top
  have hp : Primes.prime a.p ∈ theory M x := ok.1
  have away : neg (dvd a.p a.D) ∈ theory M x := ok.2.1
  have side := ipra_fact [ok,odd] => (a.atTrace r V G Z).curve_guard ok odd
  obtain ⟨cut,hs⟩ := mem_and_iff.mp (ipra_fact [hp] => a.branch.scale_laws a.p hp)
  exact comparison_of_fourier_frame a.branch v v gen f Gt a.rank d D I (a.branch.scale a.p)
    c u a.D k Cc Xc Cr y h w rfl hp side hs cut hc hu hdiv away hk curve ints top

#print axioms short_at_trace
#print axioms curve_guard
#print axioms comparison_at_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage
