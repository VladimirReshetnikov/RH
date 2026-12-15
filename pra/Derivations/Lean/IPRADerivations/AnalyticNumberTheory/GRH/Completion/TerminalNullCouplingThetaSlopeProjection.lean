import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSlopeQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaClearedCurve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFactorInputs
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPairResolution

/-! # The slopes determine the projected coefficients

The two prescribed initial zeros handle the small degrees. Starting
in degree two, change packet width for the division and retain the
original width for the conclusion. -/

set_option autoImplicit false
set_option maxHeartbeats 2050000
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
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem slope_projection (f g : PTm 2) (p d D I R S U V a h m x y j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (wide : Γ ⊢[PRAAx] le (p+one) D)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D I R S U V)
    (low : Γ ⊢[PRAAx] correctionOrder f (pw p (d+d)) D x)
    (low' : Γ ⊢[PRAAx] correctionOrder g (pw p (d+d)) D y)
    (rows : Γ ⊢[PRAAx] slopeRows f p (d+d) D R S (MonicBasis.basis (pw p (d+d)) D one) d a h m x)
    (rows' : Γ ⊢[PRAAx] slopeRows g p (d+d) D R S (MonicBasis.basis (pw p (d+d)) D one) d a h m y)
    (hj : Γ ⊢[PRAAx] lt j (succ d)) :
    Γ ⊢[PRAAx] scalarVector p I one (inst2 f j x) ≐ scalarVector p I one (inst2 g j y) := by
  ipra_cases (lt_or_le j two) as [early,late] with [hp,wide,packet,low,low',rows,rows',hj]
  · ipra_specialize low at j as z with [early] using [correctionOrder,subst_inst2,subst_coeffZero]
    ipra_specialize low' at j as z' with [early] using [correctionOrder,subst_inst2,subst_coeffZero]
    exact scalar_right_congr _ _ _ (z.eqTrans z'.eqSymm)
  · have dim := packet.andE₂.andE₂.andE₂.andE₂.andE₁
    have pkt := packet_width _ _ _ _ _ _ _ _ _ packet (le_add_left _ _) wide
    refine slope_unique _ _ _ _ _ _ _ _ _ _ _ _ hp late (Common.le_of_lt_succ hj) dim pkt ?_
    unfold slopeRows slopeRowTest at rows rows'
    ipra_specialize rows at j as e with [hj] using [subst_coeffScale,subst_coeffMul,subst_coeffPower,subst_inst2]
    ipra_specialize rows' at j as e' with [hj] using [subst_coeffScale,subst_coeffMul,subst_coeffPower,subst_inst2]
    exact e.eqTrans e'.eqSymm

#print axioms slope_projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
