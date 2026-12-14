import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertSeptic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSeriesTest

/-! # One inert certificate for all matrix programs

Close the packet, the parameter equation and the twist in the same
generated theory. The extension, map and speed are chosen before the
matrix length, form family and program. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {w : M.V} {Δ : List (Fm PTm 1)}

theorem inert_matrix_tests (φ ψ : PTm 2) (p d D I R S U V a h J r s x y Z c W : PTm 1)
    (ctx : Uses (theory M w) Δ)
    (hp : Δ ⊢[PRAAx] prime p) (hd : Δ ⊢[PRAAx] le one d)
    (hc : Δ ⊢[PRAAx] neg (dvd p c))
    (split : Δ ⊢[PRAAx] splitCoeffMap φ ψ (pw p (d+d)) D R S J r s x y)
    (res : Δ ⊢[PRAAx] inverseNormResidue p (d+d) J r s Z c W)
    (tests :
      let q := pw p (d+d)
      let X := MonicBasis.basis q D one
      let Y := curveSeries p (d+d) D R S X d a h
      Δ ⊢[PRAAx] parameterPacket q p D I R S U V ⋏ curveDilation p d D I R S V a ⋏
        integralTwist p (d+d) J r s d two (coeffLift p (d+d) J r s Z) c (jetMap φ (succ d) x Y)) :
    let Ω := theory M w
    let q := pw p (d+d)
    let X := MonicBasis.basis q D one
    parameterPacket q p D I R S U V ∈ Ω ∧ curveDilation p d D I R S V a ∈ Ω ∧
      seriesTest .inert Ω p (d+d) D R S d (curveSeries p (d+d) D R S X d a h) ∧
      ∀ L T P : PTm 1, matrixTwists .inert Ω p (d+d) D R S X d L T a h P := by
  have packet := close (maximal M w) ctx tests.andE₁
  have test : seriesTest .inert (theory M w) p (d+d) D R S d
      (curveSeries p (d+d) D R S (MonicBasis.basis (pw p (d+d)) D one) d a h) :=
    ⟨φ,ψ,J,r,s,x,y,Z,c,W,close (maximal M w) ctx split,close (maximal M w) ctx hc,
      close (maximal M w) ctx res,close (maximal M w) ctx tests.andE₂.andE₂⟩
  exact ⟨packet,close (maximal M w) ctx tests.andE₂.andE₁,test,fun L T P =>
    matrix_twists_of_series .inert p D I R S _ d L T a h P U V
      (close (maximal M w) ctx hp) (close (maximal M w) ctx hd) packet test⟩

#print axioms inert_matrix_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
