import IPRADerivations.Algebra.FiniteSeries.PackedTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCyclicFourier

/-! # Trace one power of one copied form

The same symbolic row suffices for all Fourier points, in every
degree j. The trace takes its constant coordinate in the cyclic
packet after the power is computed. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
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

theorem cyclic_trace (f : PTm 2) (q F R S Z d L t m K a w c j i x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m) (hL : Γ ⊢[PRAAx] le L (t*w))
    (hc : Γ ⊢[PRAAx] lt c w) (hi : Γ ⊢[PRAAx] lt i (wordLength d L))
    (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (var 0) (Syn.shift x) ≐
        entry (copyPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift Z)
          (Syn.shift d) (Syn.shift L) (Syn.shift t) (Syn.shift m) (Syn.shift K) (Syn.shift a)
          (Syn.shift w) (var 0) (Syn.shift c) (Syn.shift j)) (Syn.shift i))) :
    let A := entry (cyclicPower q d L t m K a w c j) i
    Γ ⊢[PRAAx] residueVectorSumFold f q F m x ≐
      scalarVector q F (entry A zero * m) (unit (monicPacket q F R S)) := by
  intro A
  refine monic_trace f _ _ _ _ _ _ A _ hq hF hR (le_trans Common.one_le_two hm) hz ?_
  unfold A
  ipra_enter [hh] with [hq,hF,hR,hm,hL,hc,hi,hz] using
    [subst_cyclicPower,subst_entry,subst_wordLength,subst_separatedPowers,pw]
  ipra_scope h sh Δ shifting [q,F,R,S,Z,d,L,t,m,K,a,w,c,j]
  have eq := cyclic_fourier q' F' R' S' Z' d' L' t' m' K' a' w' h c' j'
    hq hF hR hm hL hh hc hz.andE₁
  refine (rows.allOpen.wk.impE hh).eqTrans ?_
  exact (entry_congr eq.eqSymm (.eqRefl _)).eqTrans (jet_map_at _ _ _ _ _ hi)

#print axioms cyclic_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
