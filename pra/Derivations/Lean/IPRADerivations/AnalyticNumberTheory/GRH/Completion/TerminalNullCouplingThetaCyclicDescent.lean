import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCyclicTrace
import IPRADerivations.Algebra.FiniteSeries.ScalarCoordinates

/-! # Descend a whole power sum to the base packet

The preimage uses the cyclic generator in place of the auxiliary
root. It is independent of the target packet and of the map. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold)
open Coefficients
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def copiedPowers (f : PTm 2) (q F R S Z d L t m K a w c j x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    inst2 f (var 0) (Syn.shift x) ≐
      copyPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift Z)
        (Syn.shift d) (Syn.shift L) (Syn.shift t) (Syn.shift m) (Syn.shift K) (Syn.shift a)
        (Syn.shift w) (var 0) (Syn.shift c) (Syn.shift j))
ipra_subst copiedPowers [Syn.subst_shift,Syn.shift_subst,subst_copyPower,subst_inst2]

def tracedPower (q D B T d L t m K a w c j : PTm n) :=
  initialCoordinates q D B T (wordLength d L) m (cyclicPower q d L t m K a w c j)
ipra_subst tracedPower [subst_initialCoordinates,subst_wordLength,subst_cyclicPower]

private theorem copied_slice (f : PTm 2) (q F R S Z d L t m K a w c j x i : PTm n)
    (rows : Γ ⊢[PRAAx] copiedPowers f q F R S Z d L t m K a w c j x) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 (jetSlice f) (var 0) (Syn.shift (pairT i x)) ≐
        entry (copyPower (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift Z)
          (Syn.shift d) (Syn.shift L) (Syn.shift t) (Syn.shift m) (Syn.shift K) (Syn.shift a)
          (Syn.shift w) (var 0) (Syn.shift c) (Syn.shift j)) (Syn.shift i)) := by
  ipra_enter [hh] using [subst_pairT]
  exact (jet_slice_at _ _ _ _).eqTrans (entry_congr (rows.allOpen.wk.impE hh) (.eqRefl _))

theorem cyclic_sum (f : PTm 2) (q F R S Z d L t m K a w c j x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m) (hL : Γ ⊢[PRAAx] le L (t*w))
    (hc : Γ ⊢[PRAAx] lt c w) (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m)
    (rows : Γ ⊢[PRAAx] copiedPowers f q F R S Z d L t m K a w c j x) :
    Γ ⊢[PRAAx] jetSum f q F (wordLength d L) m x ≐ tracedPower q F R S d L t m K a w c j := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR,hm,hL,hc,hz,rows] using
    [subst_copiedPowers,subst_tracedPower,subst_jetSum,subst_wordLength,subst_separatedPowers,pw]
  ipra_scope i sh Δ shifting [q,F,R,S,Z,d,L,t,m,K,a,w,c,j,x]
  refine (jet_sum_at f _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (initial_coordinate _ _ _ _ _ _ _ _ hi).eqSymm)
  refine cyclic_trace (jetSlice f) q' F' R' S' Z' d' L' t' m' K' a' w' c' j' i (pairT i x')
    hq hF hR hm hL hc hi hz ?_
  exact copied_slice f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rows

theorem cyclic_descent (g f : PTm 2) (q D B T F R S Z d L t m K a w c j y x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m) (hL : Γ ⊢[PRAAx] le L (t*w))
    (hc : Γ ⊢[PRAAx] lt c w) (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m)
    (hom : Γ ⊢[PRAAx] coeffHom g q D B T q F R S y)
    (sca : Γ ⊢[PRAAx] homNatScale g q D q F y)
    (rows : Γ ⊢[PRAAx] copiedPowers f q F R S Z d L t m K a w c j x) :
    Γ ⊢[PRAAx] jetMap g (wordLength d L) y (tracedPower q D B T d L t m K a w c j) ≐
      jetSum f q F (wordLength d L) m x :=
  (map_initial_coordinates g _ _ _ _ _ _ _ _ _ _ _ _ hom sca).eqTrans
    (cyclic_sum f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR hm hL hc hz rows).eqSymm

#print axioms cyclic_sum
#print axioms cyclic_descent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
