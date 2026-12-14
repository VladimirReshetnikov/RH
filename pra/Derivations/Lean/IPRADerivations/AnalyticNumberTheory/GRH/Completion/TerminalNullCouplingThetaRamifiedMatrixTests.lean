import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedScalarTwist
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSeriesTest

/-! # Matrix twists from the ramified dilation and a scalar seed

The seed and the curve data are chosen before the matrix length,
family and program. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Primes (prime)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)

variable {M : PRAModel} {x : M.V} {Δ : List (Fm PTm 1)}

theorem ramified_matrix_tests (p d D R S U V a h w : PTm 1)
    (ctx : Uses (theory M x) Δ)
    (hp : Δ ⊢[PRAAx] prime p) (hd : Δ ⊢[PRAAx] le one d)
    (width : Δ ⊢[PRAAx] le two (monus p one))
    (hw : Δ ⊢[PRAAx] neg (dvd p w))
    (gen : Δ ⊢[PRAAx] primitiveResidue p (d+d) D R S (primeLift p (d+d) D R S w) (pred (pw p one)))
    (packet : Δ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D (monus p one) R S U V)
    (dil : Δ ⊢[PRAAx] curveDilation p d D (monus p one) R S V a) :
    let Ω := theory M x
    let q := pw p (d+d)
    let I := monus p one
    let X := MonicBasis.basis q D one
    parameterPacket q p D I R S U V ∈ Ω ∧ curveDilation p d D I R S V a ∈ Ω ∧
      seriesTest .ramified Ω p (d+d) D R S d (curveSeries p (d+d) D R S X d a h) ∧
      ∀ L T P : PTm 1, matrixTwists .ramified Ω p (d+d) D R S X d L T a h P := by
  intro Ω q I X
  have dim := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  have twist := ramified_dilation_twist p d D R S V a h w hp hd (le_trans Common.one_le_two dim.andE₁)
    dim.andE₂.andE₁ width hw gen dil
  have pk := close (maximal M x) ctx packet
  have test : seriesTest .ramified Ω p (d+d) D R S d (curveSeries p (d+d) D R S X d a h) :=
    ⟨w,close (maximal M x) ctx hw,close (maximal M x) ctx twist⟩
  exact ⟨pk,close (maximal M x) ctx dil,test,fun L T P =>
    matrix_twists_of_series .ramified p D I R S X d L T a h P U V
      (close (maximal M x) ctx hp) (close (maximal M x) ctx hd) pk test⟩

#print axioms ramified_matrix_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
