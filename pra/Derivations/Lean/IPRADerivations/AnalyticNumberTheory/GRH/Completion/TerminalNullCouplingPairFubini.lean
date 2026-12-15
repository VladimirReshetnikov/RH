import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDualIntegralPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetChainCovariance

/-! Pair a finite sum of source functionals by interchanging the source
index and the summand index. The degree projection stays on the source. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalFiniteFubini (columnFirst row_sum_at)
open GaussianRationalFubini (row_entry)
open RationalSumLinearity (scaled_term sum_homogeneous)
open TerminalJetChain (sum_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sumSource (M : PTm 3) (T : PTm 1) : PTm 2 :=
  RationalFiniteFubini.row M (var 0) (inst1 T (var 1)) (var 1)

theorem sum_source_at (M : PTm 3) (T : PTm 1) (j x : PTm n) :
    inst2 (sumSource M T) j x = RationalFiniteFubini.row M j (inst1 T x) x := by
  ipra_eval [sumSource,RationalFiniteFubini.subst_row,subst_inst1]

def pairedMatrix (d U i : PTm 1) (M B : PTm 3) : PTm 3 :=
  let x := fstT (var 2)
  let l := sndT (var 2)
  let z := entry (inst3 B (var 0) (inst1 i x) x) l
  multiply (inst3 M (var 0) (var 1) x)
    (natCode (projected (inst1 d x) (inst1 U x) (var 0) z))

theorem paired_matrix_at (d U i : PTm 1) (M B : PTm 3) (j t x l : PTm n) :
    Γ ⊢[PRAAx] inst3 (pairedMatrix d U i M B) j t (pairT x l) ≐
      multiply (inst3 M j t x) (natCode (projected (inst1 d x) (inst1 U x) j
        (entry (inst3 B j (inst1 i x) x) l))) := by
  ipra_eval [pairedMatrix,subst_inst1,subst_inst3,subst_entry,subst_projected,subst_natCode,
    subst_multiply]
  have ex := fst_pair (Γ := Γ) x l
  refine multiply_congr (congrInst3 M (.eqRefl _) (.eqRefl _) ex) (natCode_congr ?_)
  refine congrMul (.eqRefl _) (entry_congr ?_ (.eqRefl _))
  refine congrInst3 B (.eqRefl j) ?_ ex
  ipra_congr (inst1 i (var 0) : PTm 1) with [ex] using [subst_inst1]

private theorem paired_row (d U i : PTm 1) (M B : PTm 3) (T : PTm 1) (j x l : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteFubini.row (pairedMatrix d U i M B) j (inst1 T x) (pairT x l) ≐
      inst2 (pairingBody d U i (sumSource M T) B) j (pairT x l) := by
  refine Prf.eqTrans ?_ (pairing_body_at _ _ _ _ _ _ _ _).eqSymm
  rw [sum_source_at]
  refine Prf.eqTrans ?_ ((sum_homogeneous _ _ _ _).eqTrans (multiply_commutative _ _))
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_ht] using [subst_pairT,subst_inst1,subst_inst3,subst_entry,subst_projected,subst_natCode]
  rw [← GaussianRationalFubini.row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((paired_matrix_at _ _ _ _ _ _ _ _ _).eqTrans ?_)
  refine (multiply_commutative _ _).eqTrans ?_
  exact (multiply_congr (.eqRefl _) (row_entry _ _ _ _).eqSymm).eqTrans (scaled_term _ _ _ _).eqSymm

theorem pairing_fubini (d U i : PTm 1) (M B : PTm 3) (T : PTm 1) (J x l : PTm n) :
    Γ ⊢[PRAAx] pairing d U i (sumSource M T) B J x l ≐
      columnFirst (pairedMatrix d U i M B) J (inst1 T x) (pairT x l) := by
  refine Prf.eqTrans ?_ (RationalFiniteFubini.fubini _ _ _ _)
  refine sum_eq _ _ _ _ _ ?_
  ipra_enter [_hj] using [subst_pairT,subst_inst1]
  exact ((row_sum_at _ _ _ _).eqTrans (paired_row d U i M B T _ _ _)).eqSymm

#print axioms sum_source_at
#print axioms paired_matrix_at
#print axioms pairing_fubini

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftDual
