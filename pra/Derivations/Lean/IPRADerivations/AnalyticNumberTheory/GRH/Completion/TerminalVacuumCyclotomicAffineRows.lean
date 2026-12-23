import IPRADerivations.Analysis.Polynomials.Representation.RationalAffineRows
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalScalarCompression
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicComputedProduct
import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticCoefficientValues
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! Compute rational affine combinations on the stored scalar rows
used by the native cyclotomic chart. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicAffineRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialMonicCompanion (subst_values)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open RationalGaussianEmbedding (embed subst_embed subst_scalarZero)
open RationalRowSpanGaussianEmbedding (subst_matrix)
open TerminalVacuumCyclotomicEvaluation (observed body_at)
open TerminalVacuumCyclotomicMultiplication (coefficients observation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_coefficients {m : ℕ} (σ : Fin n → PTm m) (G N : PTm n) :
    Syn.subst σ (coefficients G N) = coefficients (Syn.subst σ G) (Syn.subst σ N) := by
  simp only [coefficients,subst_values,subst_matrix,subst_embed,subst_scalarZero,one,
    PTm.subst_succ,PTm.subst_zero]

theorem embedded_entry (G m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (coefficients G m) i ≐ embed (entry (entry G i) zero) :=
  RationalScalarRows.row_value G m i hi

private theorem coefficient_affine (G H A m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] entry (coefficients (affineRows G H A m) m) i ≐
      qadd (entry (coefficients G m) i) (qmul (embed A) (entry (coefficients H m) i)) :=
  (embedded_entry _ m i hi).eqTrans ((affine_embed G H A m i hi).eqTrans
    (qadd_congr (embedded_entry G m i hi).eqSymm
      (qmul_congr (.eqRefl _) (embedded_entry H m i hi).eqSymm)))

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

#print axioms observation_affine

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicAffineRows
