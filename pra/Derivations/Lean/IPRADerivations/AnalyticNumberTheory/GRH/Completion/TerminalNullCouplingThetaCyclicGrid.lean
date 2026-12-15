import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaMonicExtensions
import IPRADerivations.Algebra.FiniteSeries.MonicMatrixProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaLinearProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPairResolution
import IPRADerivations.Algebra.FiniteSeries.FourierGrid

/-! # Recover the full Fourier matrix product from a single cyclic table

The trace applies to the product after combining every copy, including
an empty family. It only requires the inverse of m−1 once. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold)
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cyclicGrid (f : PTm 2) (q d L t m K a w y : PTm n) :=
  fourierGrid f q m (weightedRoot q one one) zero (MonicBasis.basis q m one) d L t m K a w y
ipra_subst cyclicGrid [subst_fourierGrid,subst_weightedRoot,MonicBasis.subst_basis]

theorem cyclic_grid_image (f : PTm 2) (q F R S Z d L t m K a w y h : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] prime m) (hh : Γ ⊢[PRAAx] le one h) (ltm : Γ ⊢[PRAAx] lt h m)
    (root : Γ ⊢[PRAAx] monicPower q F R S Z m ≐ unit (monicPacket q F R S))
    (hL : Γ ⊢[PRAAx] le L (t*w)) :
    Γ ⊢[PRAAx] jetMap monicEvalBody (wordLength d L) (cyclicPoint q F R S Z m h)
      (cyclicGrid f q d L t m K a w y) ≐ fourierGrid f q F R S Z d L t m K a w y := by
  have pos := le_trans Common.one_le_two hq
  have base := le_trans Common.one_le_two hm.andE₁
  have bound := weighted_root_lt q one m one pos base
  exact map_fourier_grid monicEvalBody f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hq base bound hq hF hR (monic_same_unit _ _ _ _ hq base bound) (monic_same_unit _ _ _ _ hq hF hR)
    (cyclic_hom q F R S Z m h hq hF hR hm.andE₁ root) (monic_eval_scales _ _ _ _ _ _ pos)
    (cyclic_generator q F R S Z m h hq hF hR hm.andE₁) hm hh ltm root hL

theorem cyclic_grid_scalar (f : PTm 2) (q F R S Z d L t b K a w y u i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] prime (succ b)) (hL : Γ ⊢[PRAAx] le L (t*w))
    (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z (succ b))
    (inv : Γ ⊢[PRAAx] rem (b*u) q ≐ one) (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    Γ ⊢[PRAAx] entry (fourierGrid f q F R S Z d L t (succ b) K a w y) i ≐
      scalarVector q F (traceScalar q b u (entry (cyclicGrid f q d L t (succ b) K a w y) i))
        (unit (monicPacket q F R S)) := by
  refine jet_product_trace _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR hz inv hi ?_
  have root := hz.andE₁
  ipra_enter [hh] with [hq,hF,hR,hm,hL,root] using
    [subst_wordLength,subst_cyclicGrid,subst_tripleData,subst_formData,subst_fourierTable,
     subst_copyMatrix,subst_scalarPowerSeries,subst_coeffPower,subst_coeffUnit,subst_prime,pw]
  exact cyclic_grid_image _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR hm (Common.one_le_succ _)
    (Common.succ_le_succ hh) root hL

#print axioms cyclic_grid_image
#print axioms cyclic_grid_scalar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
