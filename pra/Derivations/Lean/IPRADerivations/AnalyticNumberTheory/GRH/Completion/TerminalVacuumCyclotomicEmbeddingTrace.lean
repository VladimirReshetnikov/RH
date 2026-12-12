import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicHornerTrace
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicEmbeddingDiagonal

/-! The actual diagonal in the sampled cyclotomic embedding has the
cofinal trace given by the exact rational Ramanujan coefficient fold. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicEmbeddingTrace

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicCompanion (values values_length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (evaluate)
open GaussianFieldTactics (evaluate_canonical)
open GaussianRationalMetric (distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianTranslatedNonconstant (recode_eq recode_congr)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicEmbeddingDiagonal (embeddingDiagonal subst_embeddingDiagonal sampledValues sampled_value_at)
open RationalMonicVandermondeResidual (coefficientRows)
open TerminalVacuumCyclotomicCofactorCap (coefficientCap)
open TerminalVacuumCyclotomicHornerTrace (exactTrace sampled hornerTerm hornerBody)
open TerminalVacuumCyclotomicPrimitiveNodes (nodes subst_nodes)
open TerminalVacuumRamanujanSchedule (phase)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Sum the actual diagonal entries of the stored square matrix. -/
def diagonalBody : PTm 2 := cell (var 1) (var 0) (var 0)
def diagonalSum (M d : PTm n) := sum diagonalBody d M
def coefficients (G P : PTm n) := values (coefficientRows G (phi P)) (phi P) (embed scalarZero)
ipra_subst coefficients [phi,subst_ap2,RationalMonicVandermondeResidual.coefficientRows,
  GaussianPolynomialMonicCompanion.subst_values,RationalRowSpanGaussianEmbedding.subst_matrix,
  RationalGaussianEmbedding.subst_embed,RationalGaussianEmbedding.subst_scalarZero,one]

def degree (P : PTm n) := pred (phi P)
def charge (G P : PTm n) :=
  phi P*(succ (degree P)*coefficientCap (coefficients G P))+(succ (degree P)*coefficientCap (coefficients G P))
def reserve (G P t : PTm n) := t+binaryLength (charge G P)
def clock (G P t : PTm n) := TerminalVacuumCyclotomicPowers.clock (degree P) (reserve G P t)+phase P (reserve G P t)

@[simp] theorem diagonal_at (M i : PTm n) : inst2 diagonalBody i M = cell M i i := by
  simp only [diagonalBody,inst2,subst_cell,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

/-- Read the exact sampled Horner trace from the existing monic
embedding diagonal, using its original coefficient data. -/
theorem diagonal_read (G p P : PTm n) :
    Γ ⊢[PRAAx] diagonalSum (embeddingDiagonal G (phi P) (nodes p P)) (phi P) ≐ sampled (coefficients G P) p P := by
  ipra_qsum_congr [hi] using [diagonalSum,sampled,coefficients,subst_embeddingDiagonal,subst_nodes,
    phi,subst_ap2,subst_coefficients]
  ipra_scope i sh Δ
  let m := phi (sh P)
  let L := nodes (sh p) (sh P)
  let C := coefficients (sh G) (sh P)
  let u := hornerTerm C (sh p) (sh P) i
  have diag := GaussianScalarListedDiagonal.diagonal_at (sampledValues (sh G) m L) m i hi
  have read := sampled_value_at (sh G) m L i hi
  have canon : Δ ⊢[PRAAx] GaussianRationalHorner.canonical u := evaluate_canonical _ _
  exact diag.eqTrans ((recode_congr read).eqTrans ((recode_eq u canon).eqTrans
    (TerminalVacuumCyclotomicHornerTrace.horner_at C (sh p) (sh P) i).eqSymm))

/-- Both phase budgets and the coefficient cap are computed. At any
later phase clock the actual sampled diagonal trace has error 2^-t. -/
theorem observed_trace (G p P t : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (late : Γ ⊢[PRAAx] le (clock G P t) p) :
    Γ ⊢[PRAAx] distanceBounded (diagonalSum (embeddingDiagonal G (phi P) (nodes p P)) (phi P))
      (exactTrace (coefficients G P) (degree P) P) one (unit t) := by
  let C := coefficients G P
  let N := degree P
  let e := binaryLength (charge G P)
  let s := reserve G P t
  have mPositive := AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hP)
  have degreeEq := AnalyticNumberTheory.Primes.eq_succ_pred
    (GaussianCompactRiemannName.positive_as_successor (phi P) (Common.one_le_of_pos mPositive))
  have len := (values_length (Γ := Γ) (coefficientRows G (phi P)) (phi P) (embed scalarZero)).eqTrans degreeEq
  have caps := TerminalVacuumCyclotomicComputedProduct.coefficient_rows C N (coefficientCap C) len (le_refl _)
  have near := TerminalVacuumCyclotomicHornerTrace.sampled_trace C N p P (coefficientCap C) s len hP
    (le_trans (le_add_right _ _) late) (le_trans (le_add_left _ _) late) caps
  have pow : Γ ⊢[PRAAx] unit e*unit t ≐ unit s := (mul_comm _ _).eqTrans (pw_add two t e).eqSymm
  have pay : Γ ⊢[PRAAx] le (charge G P*unit t) (one*unit s) :=
    le_congr (.eqRefl _) (pow.eqTrans (one_mul _).eqSymm)
      (mul_le_mul_right (unit t) (binary_length_correct (charge G P)).andE₁)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive s) (unit_positive t) pay
    (distance_congr (diagonal_read G p P).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) near)

#print axioms observed_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicEmbeddingTrace
