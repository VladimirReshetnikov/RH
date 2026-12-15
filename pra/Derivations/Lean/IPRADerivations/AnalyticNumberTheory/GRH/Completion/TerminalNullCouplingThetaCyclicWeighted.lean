import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCyclicTaylor
import IPRADerivations.Algebra.FiniteSeries.MapStrides

/-! # Descend the full constant-weight Fourier sum

Compute one Taylor sum per copy in the base algebra. The lift
equals the original weighted sum before reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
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

def traceTaylorBody (u : PTm 2) : PTm 2 :=
  let f := fstT (fstT (var 1))
  let v := sndT (fstT (var 1))
  let e := fstT (sndT (var 1))
  let z := sndT (sndT (var 1))
  let b := fstT z
  let k := fstT (sndT z)
  let y := sndT (sndT z)
  tracedTaylor u (fstT f) (sndT f) (fstT v) (sndT v) (fstT e) (sndT e)
    (fstT b) (sndT b) (fstT k) (sndT k) (fstT y) (var 0) (sndT y)

theorem trace_taylor_at (u : PTm 2) (q D B T d L t m K a w c U : PTm n) :
    Γ ⊢[PRAAx] inst2 (traceTaylorBody u) c (traceData q D B T d L t m K a w U) ≐
      tracedTaylor u q D B T d L t m K a w c U := by
  ipra_eval [traceTaylorBody,traceData,tripleData,subst_tracedTaylor]

def tracedSum (u : PTm 2) (q D B T d L t m K a w l U : PTm n) :=
  let N := wordLength d L
  jetScale q D N l (jetSum (traceTaylorBody u) q D N w (traceData q D B T d L t m K a w U))
ipra_subst tracedSum [subst_jetScale,subst_jetSum,subst_wordLength,subst_traceData]

theorem cyclic_weighted (g u : PTm 2) (q D B T F R S Z d L t m K a w l y U : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m) (hL : Γ ⊢[PRAAx] le L (t*w))
    (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m)
    (hom : Γ ⊢[PRAAx] coeffHom g q D B T q F R S y)
    (sca : Γ ⊢[PRAAx] homNatScale g q D q F y) :
    let N := wordLength d L
    let P := copyMatrix q F t m w (fourierTable q F R S t m Z K a)
    let W := copyWeights m w (constantWeights m l)
    Γ ⊢[PRAAx] jetMap g N y (tracedSum u q D B T d L t m K a w l U) ≐
      weightedSum (matrixTaylorBody (coeffChain u g)) q F N (w*m) W (tripleData q F R S d L P (pairT U y)) := by
  dsimp only
  refine map_strided_sum g (traceTaylorBody u) (matrixTaylorBody (coeffChain u g)) q D B T q F R S y
    (wordLength d L) w m l (traceData q D B T d L t m K a w U) _ (le_trans Common.one_le_two hq)
    hom (hom_nat_scale_at _ _ _ _ _ _ _ sca) ?_
  ipra_enter [hc] with [hq,hF,hR,hm,hL,hz,hom,sca] using
    [subst_wordLength,subst_traceData,subst_tripleData,subst_copyMatrix,subst_fourierTable,
     subst_coeffHom,subst_homNatScale,subst_separatedPowers,pw]
  ipra_scope c sh Δ shifting [q,D,B,T,F,R,S,Z,d,L,t,m,K,a,w,y,U]
  refine (jet_map_congr g _ _ (trace_taylor_at u _ _ _ _ _ _ _ _ _ _ _ _ _)).eqTrans ?_
  exact cyclic_taylor g u q' D' B' T' F' R' S' Z' d' L' t' m' K' a' w' c y' U'
    hq hF hR hm hL hc hz hom sca

#print axioms trace_taylor_at
#print axioms cyclic_weighted

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
