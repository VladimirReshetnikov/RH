import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicComputedProduct
import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticCoefficientValues
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Compute rational affine combinations on the stored scalar rows
used by the native cyclotomic chart. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicAffineRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open GaussianPolynomialMonicCompanion (values values_lookup subst_values rowShape)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open RationalArithmetic (add multiply)
open RationalGaussianEmbedding (embed embed_add embed_multiply subst_embed scalarZero subst_scalarZero)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open TerminalVacuumCyclotomicEvaluation (term body data observed body_at)
open TerminalVacuumCyclotomicMultiplication (coefficients observation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scalar (G H A i : PTm n) :=
  add (entry (entry G i) zero) (multiply A (entry (entry H i) zero))

def scalarRow (u : PTm n) := sequence (var 1) one u
def scalarBody : PTm 2 :=
  scalarRow (scalar (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0))

def affineRows (G H A m : PTm n) := sequence scalarBody m (pairT G (pairT H A))

ipra_subst scalar
ipra_subst scalarRow
ipra_subst affineRows

private theorem entry_row (G H A m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (affineRows G H A m) i ≐ scalarRow (scalar G H A i) := by
  refine (sequence_decode scalarBody hi).eqTrans ?_
  ipra_eval [scalarBody,subst_scalarRow,subst_scalar]

theorem affine_entry (G H A m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (entry (affineRows G H A m) i) zero ≐ scalar G H A i := by
  refine (entry_congr (entry_row G H A m i hi) (.eqRefl zero)).eqTrans ?_
  simpa only [scalarRow,inst2,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,one] using
    (sequence_decode (Γ := Γ) (var 1) (x := scalar G H A i) (Common.one_le_succ zero))

theorem affine_shape (G H A m : PTm n) : Γ ⊢[PRAAx] rowShape (affineRows G H A m) m zero := by
  unfold rowShape
  ipra_enter [hi] using [subst_affineRows,subst_length,subst_entry]
  ipra_scope i sh Δ
  exact (congrFst (entry_row (sh G) (sh H) (sh A) (sh m) i hi)).eqTrans (sequence_length _ _ _)

private theorem subst_coefficients {m : ℕ} (σ : Fin n → PTm m) (G N : PTm n) :
    Syn.subst σ (coefficients G N) = coefficients (Syn.subst σ G) (Syn.subst σ N) := by
  simp only [coefficients,subst_values,subst_matrix,subst_embed,subst_scalarZero,one,
    PTm.subst_succ,PTm.subst_zero]

theorem embedded_entry (G m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (coefficients G m) i ≐ embed (entry (entry G i) zero) := by
  let R := entry (matrix G m one) i
  let a : PTm n := embed scalarZero
  have len : Γ ⊢[PRAAx] length R ≐ one :=
    GaussianRationalFiberVandermonde.table_row_length RationalRowSpanGaussianEmbedding.matrixBody m one G i hi
  have read := matrix_lookup G m one i zero hi (zero_lt_succ zero)
  exact (values_lookup (matrix G m one) m a i hi).eqTrans
    ((GaussianRationalSyntheticCoefficientValues.singleton_evaluation R a len).eqSymm.eqTrans
      ((GaussianTranslatedNonconstant.recode_congr read).eqTrans
        (GaussianTranslatedNonconstant.recode_eq _ (RationalGaussianEmbedding.embed_canonical _))))

private theorem coefficient_affine (G H A m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (coefficients (affineRows G H A m) m) i ≐
      qadd (entry (coefficients G m) i) (qmul (embed A) (entry (coefficients H m) i)) := by
  let g := entry (entry G i) zero
  let h := entry (entry H i) zero
  exact (embedded_entry _ m i hi).eqTrans
    ((RationalGaussianEmbedding.embed_congr (affine_entry G H A m i hi)).eqTrans
      ((embed_add g (multiply A h)).eqTrans
        (qadd_congr (embedded_entry G m i hi).eqSymm
          ((embed_multiply A h).eqTrans (qmul_congr (.eqRefl _) (embedded_entry H m i hi).eqSymm)))))

/-- Evaluating the actual returned affine coefficient rows is linear
in the original finite phase sums, with no additional phase error. -/
theorem observation_affine (G H A m P p a : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] observation (affineRows G H A m) m p P a ≐
      qadd (observation G m p P a) (qmul (embed A) (observation H m p P a)) := by
  unfold observation observed
  ipra_qsum_congr [hi] with [hm]
    using [subst_affineRows,subst_coefficients,TerminalVacuumCyclotomicEvaluation.subst_data,
      subst_embed,PTm.subst_pred]
  ipra_scope i sh Δ
  let G' := sh G
  let H' := sh H
  let A' := sh A
  let m' := sh m
  let j := pred m'
  let k := monus j i
  let p' := sh p
  let P' := sh P
  let a' := sh a
  let w := TerminalVacuumCyclotomicPowers.observed p' P' a' i
  have hk : Δ ⊢[PRAAx] lt k m' :=
    lt_congr (.eqRefl _) (Common.pos_of_one_le hm).eqSymm
      (Order.lt_succ_of_le (Common.monus_le_self j i))
  have left := body_at (Γ := Δ) (coefficients (affineRows G' H' A' m') m') j p' P' a' i
  have right₀ := body_at (Γ := Δ) (coefficients G' m') j p' P' a' i
  have right₁ := body_at (Γ := Δ) (coefficients H' m') j p' P' a' i
  have e := coefficient_affine G' H' A' m' k hk
  have distributive : Δ ⊢[PRAAx]
      qmul (qadd (entry (coefficients G' m') k) (qmul (embed A') (entry (coefficients H' m') k))) w ≐
      qadd (qmul (entry (coefficients G' m') k) w) (qmul (embed A') (qmul (entry (coefficients H' m') k) w)) := by
    ipra_gauss_eq
  exact left.eqTrans ((qmul_congr e (.eqRefl _)).eqTrans
    (distributive.eqTrans (qadd_congr right₀.eqSymm (qmul_congr (.eqRefl _) right₁.eqSymm))))

#print axioms affine_entry
#print axioms affine_shape
#print axioms observation_affine

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicAffineRows
