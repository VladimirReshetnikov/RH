import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicRemainderUniqueness
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicReduction
import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticCoefficientValues
import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Core.LogicTactics

/-! If C is monic and S has the same coefficient count, the monic
remainder program returns the tail of S − S₀ C coefficient by
coefficient. No nonzero leading coefficient is required for S. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.Analysis.GaussianRationalMonicSameDegree

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr subst_length)
open GaussianCoefficientL1 (subCoefficients sub_lookup)
open GaussianRationalCoefficientScaling (scaled scaled_length scaled_lookup evaluation_linearity)
open GaussianRationalHorner (qzero qmul qadd evaluate canonical_congr horner_canonical)
open GaussianRationalLinearProduct (add_sub_right)
open GaussianRationalMetric (qsub qsub_canonical)
open GaussianRationalMonicCompanion (difference_evaluation zero_head_evaluation sub_length raw_unit_difference)
open GaussianRationalMonicReduction (singleton singleton_length singleton_evaluation reducedRemainder
  reducedQuotient quotient_length remainder_length remainder_canonical reduction_evaluation)
open GaussianRationalMonicRemainderUniqueness (sameDecomposition remainder_coefficients_unique_lengths)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSumSegments (segment segment_length segment_lookup)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalSyntheticDivision (qone qmul_congr qsub_congr qadd_congr canonicalCoefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def difference (C S m : PTm n) := subCoefficients S (scaled C (entry S zero)) (succ m)
def tail (C S m : PTm n) := segment (difference C S m) one m

ipra_subst difference
ipra_subst tail

theorem difference_at (C S m i : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ m)
    (hi : Γ ⊢[PRAAx] lt i (succ m)) :
    Γ ⊢[PRAAx] entry (difference C S m) i ≐
      qsub (entry S i) (qmul (entry S zero) (entry C i)) :=
  (sub_lookup _ _ _ _ hi).eqTrans
    (qsub_congr (.eqRefl _) (scaled_lookup _ _ _ (lt_congr (.eqRefl _) hC.eqSymm hi)))

theorem tail_at (C S m i : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ m)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (tail C S m) i ≐
      qsub (entry S (succ i)) (qmul (entry S zero) (entry C (succ i))) :=
  (segment_lookup _ _ _ _ hi).eqTrans
    ((entry_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] one+i ≐ succ i)).eqTrans
      (difference_at C S m _ hC (Order.succ_le_succ hi)))

theorem canonical (C S m : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ m) :
    Γ ⊢[PRAAx] canonicalCoefficients (tail C S m) := by
  unfold canonicalCoefficients
  ipra_enter [hi] with [hC] using [subst_length]
  ipra_scope i sh Δ shifting [C,S,m]
  have range := lt_congr (.eqRefl i) (segment_length (difference C' S' m') one m') hi
  exact canonical_congr (tail_at C' S' m' i hC range) (qsub_canonical _ _)

theorem reconstructed (C S m z : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ m) (head : Γ ⊢[PRAAx] entry C zero ≐ qone)
    (hS : Γ ⊢[PRAAx] length S ≐ succ m) :
    Γ ⊢[PRAAx] qadd (qmul (evaluate C z) (evaluate (singleton (entry S zero)) z))
      (evaluate (tail C S m) z) ≐ evaluate S z := by
  let a := entry S zero
  have hit := (difference_at C S m zero hC (Common.one_le_succ m)).eqTrans
    ((qsub_congr (.eqRefl _) (qmul_congr (.eqRefl a) head)).eqTrans (raw_unit_difference a))
  have back := zero_head_evaluation (difference C S m) m z (sub_length _ _ _) hit
  have minus := difference_evaluation S (scaled C a) (succ m) z hS ((scaled_length C a).eqTrans hC)
  have right := back.eqSymm.eqTrans (minus.eqTrans (qsub_congr (.eqRefl _) (evaluation_linearity C a z)))
  have left := (qmul_congr (.eqRefl (evaluate C z)) (singleton_evaluation a z (Γ := Γ))).eqTrans
    ((qmul_recode_right _ _).eqTrans (qmul_commutative _ _))
  exact (qadd_congr left right).eqTrans (add_sub_right _ _ (horner_canonical _ _ _))

theorem coefficient (C S m i : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hC : Γ ⊢[PRAAx] length C ≐ succ m) (head : Γ ⊢[PRAAx] entry C zero ≐ qone)
    (hS : Γ ⊢[PRAAx] length S ≐ succ m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (reducedRemainder C S m m) i ≐
      qsub (entry S (succ i)) (qmul (entry S zero) (entry C (succ i))) := by
  have h : Γ ⊢[PRAAx] sameDecomposition C (reducedQuotient C S m m) (singleton (entry S zero))
      (reducedRemainder C S m m) (tail C S m) := by
    unfold sameDecomposition
    ipra_enter with [hm,hC,head,hS] using [subst_length,subst_entry]
    exact (reduction_evaluation _ _ _ _ _ hm hC head hS).eqSymm.eqTrans
      (reconstructed _ _ _ _ hC head hS).eqSymm
  have eq := remainder_coefficients_unique_lengths C _ _ _ _ m (succ m) zero hC head
    (quotient_length _ _ _ _) (singleton_length _) (remainder_length _ _ _ _)
    (segment_length _ _ _) (remainder_canonical _ _ _ _) (canonical C S m hC) h
  ipra_specialize eq at i as e with [hi] using [subst_entry]
  exact e.eqTrans (tail_at C S m i hC hi)

#print axioms coefficient

end LeanProofs.IPRA.Analysis.GaussianRationalMonicSameDegree
