import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFoldProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaFoldScalar
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSeparate

/-! Apply both the parameter multiplier and the scalar weight to every term of a finite sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open TerminalJetExponential (divisor subst_divisor factorialCost subst_factorialCost
  scales rootExponent subst_rootExponent)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthResidueAlgebra (product_congr)
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Analysis.Products (fact)
open HeckeColengthResidueAdd (sumVector subst_sumVector sum_congr)
open HeckeColengthResidueVectorSumFold (residueVectorSumFold subst_residueVectorSumFold
  residue_vector_sum_fold_zero residue_vector_sum_fold_succ)
open TerminalRowMultiplicity (digitRows subst_digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def args (q F R S A x : PTm n) :=
  pairT (pairT q F) (pairT (pairT R S) (pairT A x))
ipra_subst args

private def act (f : PTm 2) : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  monicMul (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (inst2 f (var 0) (sndT c))

private theorem act_at (f : PTm 2) (q F R S A x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (act f) i (args q F R S A x) ≐ monicMul q F R S A (inst2 f i x) := by
  ipra_eval [act,args,subst_monicMul,subst_inst2]
  exact mul_pair_congr _ _ _ _ (.eqRefl _) (congrInst2 f (.eqRefl i)
    (snd_pair (pairT q F) (pairT (pairT R S) (pairT A x))).sndE.sndE)

theorem fold_action (f g : PTm 2) (q F R S a A N x y : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      scalarVector (Syn.shift q) (Syn.shift F) (Syn.shift a)
        (monicMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift A)
          (inst2 f (var 0) (Syn.shift x))) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] scalarVector q F a (monicMul q F R S A (residueVectorSumFold f q F N x)) ≐
      residueVectorSumFold g q F N y := by
  have prod : Γ ⊢[PRAAx] monicMul q F R S A (residueVectorSumFold f q F N x) ≐
      residueVectorSumFold (act f) q F N (args q F R S A x) := by
    apply fold_product _ _ _ _ _ _ _ _ _ _ hq
    ipra_enter [_hi] using [subst_args]
    exact (act_at _ _ _ _ _ _ _ _).eqSymm
  refine (scalar_right_congr _ _ _ prod).eqTrans (fold_scale _ _ _ _ _ _ _ _ hq ?_)
  ipra_enter [hi] using [subst_args]
  exact (scalar_right_congr _ _ _ (act_at _ _ _ _ _ _ _ _)).eqTrans (h.allOpen.wk.impE hi)

#print axioms fold_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
