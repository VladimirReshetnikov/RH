import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetMul
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetLinear

/-! Sum a bounded family of series by accumulating the coefficients in each fixed degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_congr)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold
  residue_vector_sum_fold_zero residue_vector_sum_fold_succ)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def jetSlice (f : PTm 2) : PTm 2 :=
  entry (inst2 f (var 0) (sndT (var 1))) (fstT (var 1))

theorem jet_slice_at (f : PTm 2) (i x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (jetSlice f) j (pairT i x) ≐ entry (inst2 f j x) i := by
  ipra_eval [jetSlice,subst_entry,subst_inst2]
  exact entry_congr (congrInst2 f (.eqRefl j) (snd_pair i x)) (.eqRefl i)

def jetSumData (q F m x : PTm n) := pairT (pairT q F) (pairT m x)
ipra_subst jetSumData

def jetSumBody (f : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  residueVectorSumFold (jetSlice f) (fstT a) (sndT a) (fstT b) (pairT (var 0) (sndT b))

theorem jet_sum_body (f : PTm 2) (q F m x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (jetSumBody f) i (jetSumData q F m x) ≐
      residueVectorSumFold (jetSlice f) q F m (pairT i x) := by
  ipra_eval [jetSumBody,jetSumData,subst_residueVectorSumFold]

/-- Retain N degrees of the sum of m series. -/
def jetSum (f : PTm 2) (q F N m x : PTm n) :=
  sequence (jetSumBody f) N (jetSumData q F m x)
ipra_subst jetSum [subst_sequence,subst_jetSumData]

theorem jet_sum_at (f : PTm 2) (q F N m x i : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry (jetSum f q F N m x) i ≐ residueVectorSumFold (jetSlice f) q F m (pairT i x) :=
  (sequence_decode _ hi).eqTrans (jet_sum_body f q F m x i)

theorem jet_sum_succ (f : PTm 2) (q F N m x : PTm n) :
    Γ ⊢[PRAAx] jetSum f q F N (succ m) x ≐
      jetAdd q F N (jetSum f q F N m x) (inst2 f m x) := by
  refine sequence_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_jetSumData,subst_jetAddData,subst_jetSum,subst_inst2]
  refine (jet_sum_body _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (jet_add_body _ _ _ _ _).eqSymm)
  exact (residue_vector_sum_fold_succ _ _ _ _ _).eqTrans
    (sum_congr _ _ (jet_sum_at _ _ _ _ _ _ _ hi).eqSymm (jet_slice_at _ _ _ _))

#print axioms subst_jetSum
#print axioms subst_jetSumData
#print axioms jet_slice_at
#print axioms jet_sum_body
#print axioms jet_sum_at
#print axioms jet_sum_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
