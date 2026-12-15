import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMonicExtensions
import IPRADerivations.Algebra.FiniteSeries.MonicMatrixProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLinearProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPairResolution
import IPRADerivations.Algebra.FiniteSeries.FourierSpecialize
import IPRADerivations.Algebra.FiniteSeries.DilationDescent

/-! # A common polynomial for the powers of all rows of a Fourier copy

Compute the form once at row one over the cyclic packet.
Evaluation at Z^h gives the matching row h in the target packet.
This holds for every power and every word address. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries.MonicCoefficients (map_network_rows)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold)
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def copyPower (q F R S Z d L t m K a w h c j : PTm n) :=
  let P := copyMatrix q F t m w (fourierTable q F R S t m Z K a)
  jetPower q F R S (wordLength d L) (networkForm q F R S d L P (w*h+c)) j
ipra_subst copyPower [subst_copyMatrix,subst_fourierTable,subst_jetPower,subst_wordLength,subst_networkForm]

def cyclicPower (q d L t m K a w c j : PTm n) :=
  copyPower q m (weightedRoot q one one) zero (MonicBasis.basis q m one) d L t m K a w one c j
ipra_subst cyclicPower [subst_copyPower,subst_weightedRoot,MonicBasis.subst_basis]

theorem cyclic_fourier (q F R S Z d L t m K a w h c j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m) (hL : Γ ⊢[PRAAx] le L (t*w))
    (hh : Γ ⊢[PRAAx] lt h m) (hc : Γ ⊢[PRAAx] lt c w)
    (root : Γ ⊢[PRAAx] monicPower q F R S Z m ≐ unit (monicPacket q F R S)) :
    Γ ⊢[PRAAx] jetMap monicEvalBody (wordLength d L) (cyclicPoint q F R S Z m h)
      (cyclicPower q d L t m K a w c j) ≐ copyPower q F R S Z d L t m K a w h c j := by
  have pos := le_trans Common.one_le_two hq
  have base := le_trans Common.one_le_two hm
  have bound := weighted_root_lt q one m one pos base
  have hom := cyclic_hom q F R S Z m h hq hF hR hm root
  have img := cyclic_generator q F R S Z m h hq hF hR hm
  have scal := hom_nat_scale_at monicEvalBody q m q F (cyclicPoint q F R S Z m h) a
    (monic_eval_scales _ _ _ _ _ _ pos)
  refine (jet_map_power monicEvalBody _ _ _ _ _ _ _ _ _ _ _ _ hom).eqTrans ?_
  refine jet_power_congr _ _ _ _ _ ?_ (.eqRefl _)
  refine map_network_rows monicEvalBody _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hq base bound hF hR hom ?_
  ipra_enter [hu] with [hq,hF,hR,hom,scal,img,hm,hh,hc,hL] using
    [subst_entry,subst_copyMatrix,subst_fourierTable,subst_cyclicPoint,subst_coeffHom,subst_homScale,
     subst_inst2,subst_monicPower,subst_weightedRoot,MonicBasis.subst_basis,pw]
  exact specialize_fourier_copy monicEvalBody _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hq hF hR hom scal img hm hh hc (le_trans hu hL)

#print axioms cyclic_fourier

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
