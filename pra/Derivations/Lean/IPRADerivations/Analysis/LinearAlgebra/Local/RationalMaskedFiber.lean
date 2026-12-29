import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalFiberSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.ZeroTerms
import IPRADerivations.Core.SumLemmas
import IPRADerivations.Foundations.BooleanBits

/-! # Moving a Boolean test across a finite grouping

A test on the label is constant on each fiber. It can therefore be
applied before or after summing the weights in that fiber. The two
lists of masked weights and the test can use separate parameters. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20600

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open LeanProofs.IPRA.Foundations.BooleanBits (Bit)
open GaussianRationalFubini (rowBody row_entry)
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (subst_select)
open RationalDivision (rationalEq_of_eq)
open RationalFiberSum (sendTo send_at grouped grouped_at total)
open RationalFiniteSum (sum sum_ext termwiseEq term)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalSumZero (sum_of_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {tag W test H Y : PTm 2} {N M z t h y i j : PTm n}

def maskedFiberInputs (tag W test H : PTm 2) (N z t h : PTm n) :=
  let a := inst2 tag (var 0) (Syn.shift z)
  Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 H (var 0) (Syn.shift h) ≐
    condVal (inst2 test a (Syn.shift t)) (inst2 W (var 0) (Syn.shift z)) scalarZero)

def maskedFiberBits (test : PTm 2) (M t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ Bit (inst2 test (var 0) (Syn.shift t)))

def maskedFiberRows (tag W test Y : PTm 2) (N M z t y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ inst2 Y (var 0) (Syn.shift y) ≐
    condVal (inst2 test (var 0) (Syn.shift t))
      (inst2 (grouped tag W) (var 0) (pairT (Syn.shift N) (Syn.shift z))) scalarZero)

ipra_subst maskedFiberInputs [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_condVal,subst_scalarZero]
ipra_subst maskedFiberBits [Syn.subst_shift,Syn.shift_subst,Bit,subst_inst2]
ipra_subst maskedFiberRows [Syn.subst_shift,Syn.shift_subst,subst_inst2,subst_condVal,
  subst_pairT,subst_scalarZero]

private theorem masked_send
    (input : Γ ⊢[PRAAx] inst2 H i h ≐ condVal (inst2 test (inst2 tag i z) t) (inst2 W i z) scalarZero)
    (b : Γ ⊢[PRAAx] Bit (inst2 test j t)) :
    Γ ⊢[PRAAx] inst2 (rowBody (sendTo (PairedSum.fstB tag) (PairedSum.sndB H))) i (pairT j (pairT z h)) ≐
      condVal (inst2 test j t) (inst2 (rowBody (sendTo tag W)) i (pairT j z)) scalarZero := by
  refine (row_entry _ _ _ _).eqTrans (Prf.eqTrans ?_ (condVal_congr (.eqRefl _)
    (row_entry (sendTo tag W) j i z).eqSymm (.eqRefl _)))
  rw [send_at,send_at,PairedSum.inst2_fstB,PairedSum.inst2_sndB]
  ipra_rw [fst_pair,snd_pair] using [subst_select,subst_condVal,subst_eqb,subst_inst2]
  ipra_cases (eq_or_ne (inst2 tag i z) j) as [hit,miss] with [input,b]
  · have yes := eqb_of_eq hit
    exact ipra_chain [condVal_one yes,input,
      condVal_congr (congrInst2 test hit (.eqRefl t)) (condVal_one yes).eqSymm (.eqRefl _)]
  have no := eqb_of_ne miss
  ipra_cases b as [off,on] with [no]
  · exact ipra_chain [condVal_zero no,← condVal_zero off]
  exact ipra_chain [condVal_zero no,← condVal_zero no,← condVal_one on]

theorem maskedFiberInputs.atIndex (inputs : Γ ⊢[PRAAx] maskedFiberInputs tag W test H N z t h)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 H i h ≐ condVal (inst2 test (inst2 tag i z) t) (inst2 W i z) scalarZero := by
  ipra_elim inputs at i with [hi] using [maskedFiberInputs,subst_inst2,subst_condVal,subst_scalarZero]

theorem maskedFiber_group (inputs : Γ ⊢[PRAAx] maskedFiberInputs tag W test H N z t h)
    (b : Γ ⊢[PRAAx] Bit (inst2 test j t)) :
    Γ ⊢[PRAAx] inst2 (grouped (PairedSum.fstB tag) (PairedSum.sndB H)) j (pairT N (pairT z h)) ≐
      condVal (inst2 test j t) (inst2 (grouped tag W) j (pairT N z)) scalarZero := by
  refine (grouped_at _ _ _ _ _).eqTrans ?_
  unfold RationalFiniteFubini.row
  ipra_cases b as [off,on] with [inputs]
  · refine Prf.eqTrans (sum_of_zero _ _ _ ?_) (condVal_zero off).eqSymm
    ipra_enter [hi] with [inputs,off] using [subst_maskedFiberInputs,subst_inst2,subst_pairT,subst_scalarZero]
    rw [← GaussianRationalFubini.row_body_at]
    exact (masked_send (maskedFiberInputs.atIndex inputs hi) (.orI₁ off)).eqTrans (condVal_zero off)
  refine Prf.eqTrans ?_ (((condVal_one on).eqTrans (grouped_at tag W j N z)).eqSymm)
  unfold RationalFiniteFubini.row
  apply sum_ext
  unfold termwiseEq term
  ipra_enter [hi] with [inputs,on] using [subst_maskedFiberInputs,subst_rationalEq,subst_inst2,subst_pairT]
  rw [← GaussianRationalFubini.row_body_at,← GaussianRationalFubini.row_body_at]
  exact rationalEq_of_eq ((masked_send (maskedFiberInputs.atIndex inputs hi) (.orI₂ on)).eqTrans (condVal_one on))

theorem maskedFiber_sum (bound : Γ ⊢[PRAAx] covers tag N M z)
    (inputs : Γ ⊢[PRAAx] maskedFiberInputs tag W test H N z t h)
    (bits : Γ ⊢[PRAAx] maskedFiberBits test M t)
    (rows : Γ ⊢[PRAAx] maskedFiberRows tag W test Y N M z t y) :
    Γ ⊢[PRAAx] sum H N h ≐ sum Y M y := by
  have lifted : Γ ⊢[PRAAx] covers (PairedSum.fstB tag) N M (pairT z h) := by
    unfold covers
    ipra_enter [hi] using [subst_inst2,subst_pairT]
    rw [PairedSum.inst2_fstB]
    exact lt_congr (congrInst2 tag (.eqRefl _) (fst_pair _ _)).eqSymm (.eqRefl _) (bound.allOpen.wk.impE hi)
  have same : Γ ⊢[PRAAx] sum (PairedSum.sndB H) N (pairT z h) ≐ sum H N h := by
    apply sum_ext
    unfold termwiseEq term
    ipra_enter [_hi] using [subst_rationalEq,subst_inst2,subst_pairT]
    rw [PairedSum.inst2_sndB]
    exact rationalEq_of_eq (congrInst2 H (.eqRefl _) (snd_pair _ _))
  refine ((total (PairedSum.sndB H) lifted).eqTrans same).eqSymm.eqTrans ?_
  apply sum_ext
  unfold termwiseEq term
  ipra_enter [hj] with [inputs] using [subst_maskedFiberInputs,subst_rationalEq,subst_inst2,subst_pairT]
  exact rationalEq_of_eq ((maskedFiber_group inputs (bits.allOpen.wk.impE hj)).eqTrans
    (rows.allOpen.wk.impE hj).eqSymm)

#print axioms maskedFiberInputs.atIndex
#print axioms maskedFiber_group
#print axioms maskedFiber_sum

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
