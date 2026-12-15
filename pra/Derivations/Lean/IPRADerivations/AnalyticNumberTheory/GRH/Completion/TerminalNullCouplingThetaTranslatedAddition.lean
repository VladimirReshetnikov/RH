import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaKernelScalar
import IPRADerivations.Algebra.DividedPowers.WeightedAddition

/-! # Euler addition after substitution of pz

Both coordinates are the ordinary coefficients of the computed
history after factorial clearing. The parameter can have nonunit
tangent and the input arguments may coincide. -/

set_option autoImplicit false
set_option maxHeartbeats 1490000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Algebra.DividedPowers
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open DividedPowers.OrdinaryRing DividedPowers.Euler

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem translated_addition (p k D R S d a r s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D)) :
    let q := pw p k
    let c : TableContext Γ := ⟨q, D, R, S, succ d, hq, hD, hR⟩
    let X := translatedX p k D R S d a
    let Y := translatedCoordinate p k D R S d a
    let Z := jetRescale q D R S (succ d)
    let A := jetConst q D (succ d) a
    let t := coeffAdd q D r s
    let j := ofJet c
    let x z := j (Z z X)
    let y z := j (Z z Y)
    den (x r) (x s) ^ 2 * x t = numX (j A) (x r) (y r) (x s) (y s) ∧
    den (x r) (x s) ^ 3 * y t = numY (j A) (x r) (y r) (x s) (y s) := by
  intro q c X Y Z A t j x y
  let b := coeffZero q D
  let H := curveHistory q D R S a b d
  let X₀ := derivativeMap p k D (succ d) (sequence readX (succ d) H)
  let Y₀ := derivativeMap p k D (succ d) (sequence readY (succ d) H)
  have hx (z : PTm n) : j (Z z X) = j (Z z X₀) :=
    of_jet_congr c (jet_rescale_congr q D R S (succ d) (.eqRefl z) (derivative_map_X p k D d H).eqSymm)
  have hy (z : PTm n) : j (Z z Y) = j (Z z Y₀) :=
    of_jet_congr c (jet_rescale_congr q D R S (succ d) (.eqRefl z) (derivative_map_Y p k D d H).eqSymm)
  unfold x y
  rw [hx r, hx s, hx t, hy r, hy s, hy t]
  exact weighted_addition ⟨q, D, R, S, d, hq, hD, hR⟩ derivativeFactor (pairT p k) a b r s
    (derivative_factor_initial _ _ hp hq) (fun U V => derivative_map_mul p k D R S (succ d) U V hp hD)

#print axioms translated_addition

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
