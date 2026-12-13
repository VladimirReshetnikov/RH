import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearPaddingTrim

/-! Pull a factor common to the retained prefix outside the sum, and
drop an arbitrary suffix of zeros. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_fst pair_snd)
open GaussianRationalHorner (qmul qzero subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul_canonical canonical canonical_congr subst_qzero)
open GaussianRationalFiberVandermonde (delta subst_delta)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot sum_delta_canonical delta_body_at)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianReciprocalHorner (qmul_associative)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalFiniteSum (sum sum_canonical sum_index_congr)
open GaussianRationalBlockSums (blockBody block_body_at sum_blocks)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalMatrixFiniteSums (sum_zero_of_terms sum_split)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianReciprocalHorner (qadd_zero_right)
local notation "chunk" => GaussianRationalBlockSums.blockBody
open GaussianRationalBlockSums (blockTotal)
open GaussianRationalHorner (subst_qadd)
open GaussianRationalFiniteSum (sum_multiply multiply_body_at subst_sum)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_prefix (f g : PTm 2) (N i x h v y : PTm n)
    (hh : Γ ⊢[PRAAx] le h N)
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift h) ⟶
      inst2 f (Syn.shift i * Syn.shift N + var 0) (Syn.shift x) ≐
        qmul (Syn.shift v) (inst2 g (var 0) (Syn.shift y))))
    (tail : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ le (Syn.shift h) (var 0) ⟶
      inst2 f (Syn.shift i * Syn.shift N + var 0) (Syn.shift x) ≐ qzero)) :
    Γ ⊢[PRAAx] inst2 (chunk f) i (pairT N x) ≐ qmul v (sum g h y) := by
  refine (GaussianRationalBlockSums.block_body_at f N i x).eqTrans ?_
  refine (zero_suffix _ _ _ h hh ?_).eqTrans ?_
  · unfold zeroAfter
    ipra_enter [hj,late] using [subst_pairT]
    exact (flat_block_at _ _ _ _ _).eqTrans ((tail.allOpen.wk.wk.impE hj).impE late)
  · refine Prf.eqTrans ?_ (sum_multiply _ _ _ _)
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
    ipra_enter [hj] using [subst_pairT]
    exact (flat_block_at _ _ _ _ _).eqTrans
      ((terms.allOpen.wk.impE hj).eqTrans (multiply_body_at _ _ _ _).eqSymm)

#print axioms scaled_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
