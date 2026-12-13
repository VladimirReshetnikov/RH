import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeKrylovCertificate

/-! Quantify the auxiliary operators and both test vectors locally.
They do not have to be values of a common program. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qadd_congr)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalMetric (qsub subst_qsub)
open SpreadCodedMatrixAlgebra (matSub matSub_at subst_matSub)
open SpreadCodedMatrixAlgebra (matSub_congr same_refl rightMap_sub_left rightMap_sub_right)
open SpreadCodedPAdicIntegrality (matDivisible_of_same matDivisible_congr_exp matDivisible_rightMap)
open TerminalLatticeApprox (via_table)
open SpreadCodedPAdicIntegrality (subst_qDivisible)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement stage)
open GaussianMonicCompanionAction (scalarCompanion column column_lookup
  multiplication_stage_succ multiplication_matrix_cell)
open GaussianPolynomialMonicCompanion (values monicValues)
open RationalBivariateGaussianEmbedding (embedded_row_shape)
open RationalGaussianEmbedding (embed scalarZero)
open RationalRowSpanGaussianEmbedding (matrix)
open TerminalIndexedAction (action subst_action)
open SpreadCodedMatrixAlgebra (matScale matScale_at subst_matScale matScale_congr
  matScale_mul rightMap_scale_right rightMap_scale_left)
open RationalGaussianEmbedding (embed_congr embed_multiply subst_embed)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalIndexSplit (dilate dilate_entry subst_dilate)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalLatticeApprox (factor weighed subst_factor subst_weighed)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open RationalMonicScalarNorm (multiplicationMatrix)
open TerminalLatticeApprox (cancel_scaled factor_divisible witness supply initial)
open SpreadCodedMatrixAlgebra (matScale_sub matSub_canonical)
open SpreadCodedPAdicIntegrality (matDivisible_matScale)
open TerminalTraceRecovery (hankel)
open TerminalIndexedDenominator (digits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def existsLocal (p v T c F H m : PTm n) :=
  let t : PTm (n+1) := var 0
  Fm.ex (certificate (Syn.shift p) (Syn.shift v) (Syn.shift T) (Syn.shift c) (Syn.shift F)
    (Syn.shift H) (Syn.shift m) (fstT (fstT t)) (sndT (fstT t))
    (fstT (fstT (sndT t))) (sndT (fstT (sndT t))) (sndT (sndT t)))

ipra_subst existsLocal [Syn.subst_shift,Syn.shift_subst]

theorem provide (p v T c F H m U Z a b r : PTm n)
    (h : Γ ⊢[PRAAx] certificate p v T c F H m U Z a b r) :
    Γ ⊢[PRAAx] existsLocal p v T c F H m := by
  refine .exI (pairT (pairT U Z) (pairT (pairT a b) r)) ?_
  simp only [subst_certificate,Syn.subst_inst_shift,subst_fstT,subst_sndT,Syn.subst_var,Syn.inst_zero]
  ipra_transport h using [subst_certificate] <;> ipra_pair_simp

abbrev sufficient (p v G X m : PTm n) := witness p v G X m
ipra_subst sufficient [witness,TerminalLatticeApprox.subst_congruences,Syn.subst_shift,Syn.shift_subst]

theorem local_residues (p v T c F H m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hh : Γ ⊢[PRAAx] rowShape H m zero)
    (h : Γ ⊢[PRAAx] existsLocal p v T c F H m) :
    Γ ⊢[PRAAx] witness p v (hankel T m) (charge c F H m) m := by
  change Γ ⊢[PRAAx] sufficient p v (hankel T m) (charge c F H m) m
  ipra_obtain hw := h with [hp,hm,hf,hh] using [Fermat.subst_prime,subst_rowShape,subst_sufficient,
    TerminalTraceRecovery.subst_hankel,subst_charge]
  exact realize _ _ _ _ _ _ _ _ _ _ _ _ hp hm hf hh hw

#print axioms provide
#print axioms local_residues

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov
