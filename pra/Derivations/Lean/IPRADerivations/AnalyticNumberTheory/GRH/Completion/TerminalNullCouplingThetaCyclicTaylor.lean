import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCyclicPrograms
import IPRADerivations.Algebra.FiniteSeries.TaylorTrace
import IPRADerivations.Algebra.FiniteSeries.SumStrides

/-! # Descend all Taylor evaluations in a single Fourier copy

At each Taylor index the base program uses the initial coordinates
of the cyclic power. Its coefficient program is the original u. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold)
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tracedTaylor (u : PTm 2) (q D B T d L t m K a w c U : PTm n) :=
  momentSum u tracePowerBody q D B T (wordLength d L) (succ d) (traceData q D B T d L t m K a w c) U
ipra_subst tracedTaylor [subst_momentSum,subst_wordLength,subst_traceData]

theorem cyclic_taylor (g u : PTm 2) (q D B T F R S Z d L t m K a w c y U : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m) (hL : Γ ⊢[PRAAx] le L (t*w))
    (hc : Γ ⊢[PRAAx] lt c w) (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m)
    (hom : Γ ⊢[PRAAx] coeffHom g q D B T q F R S y)
    (sca : Γ ⊢[PRAAx] homNatScale g q D q F y) :
    let P := copyMatrix q F t m w (fourierTable q F R S t m Z K a)
    let v := matrixTaylorBody (coeffChain u g)
    let b := tripleData q F R S d L P (pairT U y)
    Γ ⊢[PRAAx] jetMap g (wordLength d L) y (tracedTaylor u q D B T d L t m K a w c U) ≐
      jetSum (strideCell v) q F (wordLength d L) m (pairT c (pairT w b)) := by
  dsimp only
  refine taylor_trace g u (coeffChain u g) tracePowerBody copyFormBody
    (strideCell (matrixTaylorBody (coeffChain u g))) q D B T q F R S y (wordLength d L) m (succ d) U
    (pairT U y) (traceData q D B T d L t m K a w c)
    (tripleData q F R S d L (copyMatrix q F t m w (fourierTable q F R S t m Z K a)) (pairT w c))
    _ (le_trans Common.one_le_two hq) hom ?_ ?_ ?_
  · ipra_enter [_hj]
    exact (coeff_chain_at _ _ _ _ _).eqSymm
  · ipra_enter [hj] with [hq,hF,hR,hm,hL,hc,hz,hom,sca] using
      [subst_wordLength,subst_traceData,subst_tripleData,subst_copyMatrix,subst_fourierTable,
       subst_coeffHom,subst_homNatScale,subst_separatedPowers,pw]
    ipra_scope j sh Δ shifting [q,D,B,T,F,R,S,Z,d,L,t,m,K,a,w,c,y,U]
    refine (jet_map_congr g _ _ (trace_power_at _ _ _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
    exact cyclic_descent g (powerCell copyFormBody) q' D' B' T' F' R' S' Z' d' L' t' m' K' a' w' c'
      j y' _ hq hF hR hm hL hc hz hom sca (copied_power_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ (pairT U' y'))
  · ipra_enter [_hh] using [subst_wordLength,subst_tripleData,subst_copyMatrix,subst_fourierTable]
    refine (stride_cell_at _ _ _ _ _).eqTrans ((matrix_taylor_body_at _ _ _ _ _ _ _ _ _ _).eqTrans ?_)
    ipra_rw [copy_form_at] using [subst_taylorAt]

#print axioms cyclic_taylor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
