import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.SingleTerm
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Core.IntegerEquality

/-! # Selecting a rational summand with an integer equality test -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Analysis.RationalIndicatorWeight

open_ipra
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (multiply_zero_left multiply_one_left)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero)
open RationalIntegerNormalization (integerCode integerCode_congr subst_integerCode)
open RationalNormalForm (wellFormed normalize_fixed_point)
open RationalSignedInteger (normalize_one natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i v : PTm n}

theorem indicator_zero (hne : Γ ⊢[PRAAx] neg (i ≐ v)) :
    Γ ⊢[PRAAx] integerCode (ZT.ofNat (eqb i v)) ≐ scalarZero :=
  (normalize_one _).eqSymm.eqTrans (natCode_congr (eqb_of_ne hne))

theorem indicator_one (he : Γ ⊢[PRAAx] i ≐ v) :
    Γ ⊢[PRAAx] integerCode (ZT.ofNat (eqb i v)) ≐ scalarOne :=
  (normalize_one _).eqSymm.eqTrans (natCode_congr (eqb_of_eq he))

def body (f : PTm 2) : PTm 2 :=
  multiply (integerCode (ZT.ofNat (eqb (var 0) (fstT (var 1)))))
    (inst2 f (var 0) (sndT (var 1)))

theorem body_at (f : PTm 2) (i v x : PTm n) :
    Γ ⊢[PRAAx] inst2 (body f) i (pairT v x) ≐
      multiply (integerCode (ZT.ofNat (eqb i v))) (inst2 f i x) := by
  change Γ ⊢[PRAAx] Syn.subst ![i,pairT v x] (body f) ≐ _
  simp only [body,subst_multiply,subst_integerCode,ZT.subst_ofNat,subst_eqb,
    subst_fstT,subst_sndT,subst_inst2,Syn.subst_var,Matrix.cons_val]
  exact multiply_congr (integerCode_congr (ZT.ofNat_congr (Common.congrEqb (.eqRefl i) (fst_pair v x))))
    (congrInst2 f (.eqRefl i) (snd_pair v x))

theorem sum_indicator (f : PTm 2) (N v x : PTm n) (hv : Γ ⊢[PRAAx] lt v N)
    (wf : Γ ⊢[PRAAx] wellFormed (inst2 f v x)) :
    Γ ⊢[PRAAx] sum (body f) N (pairT v x) ≐ inst2 f v x := by
  refine RationalSumSingle.sum_value (body f) N v (pairT v x) _ hv ?_ ?_ wf
  · unfold RationalSumSingle.supportedAt
    ipra_enter [_hi,hne] using [subst_inst2,subst_pairT,subst_scalarZero]
    exact ipra_chain [body_at f _ _ _, multiply_congr (indicator_zero hne) (.eqRefl _),
      multiply_zero_left _]
  · exact ipra_chain [body_at f v v x, multiply_congr (indicator_one (.eqRefl v)) (.eqRefl _),
      multiply_one_left _, normalize_fixed_point _ wf]

#print axioms indicator_zero
#print axioms indicator_one
#print axioms body_at
#print axioms sum_indicator

end LeanProofs.IPRA.Analysis.RationalIndicatorWeight
