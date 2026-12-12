import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicPrimitiveInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicExactness
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicEmbeddingDiagonal

/-! The closed cyclotomic residual gives a uniform cofinal matrix
error for the actual monic multiplication and sampled diagonal. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicMatrixResidual

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CyclotomicProgramTable (cyclotomicRow cyclotomicDegree cyclotomic_row_shape)
open CyclotomicExactDegree (cyclotomic_degree_phi)
open GaussianCharacteristicFactorBounds (entryDistances rowDistances)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianPolynomialMonicNorm (input)
open GaussianPolynomialMultiplicationResidualBound (leadingRows subst_leadingRows)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (evaluate subst_evaluate)
open GaussianRationalMatrixFiniteSums (matrixProduct subst_matrixProduct)
open GaussianRationalMetric (bounded)
open GaussianRationalVariableHornerBudget (size subst_size size_succ denominator denominator_positive subst_denominator stateF data)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicEmbeddingDiagonal (embeddingDiagonal subst_embeddingDiagonal)
open RationalMonicScalarNorm (embeddedMatrix subst_embeddedMatrix)
open RationalMonicVandermondeResidual (coefficientRows subst_coefficientRows)
open TerminalVacuumCyclotomicPowers (cap)
open TerminalVacuumCyclotomicPrimitiveInverse (matrix)
open TerminalVacuumCyclotomicPrimitiveNodes (nodes subst_nodes nodes_length generator_at node_bound)
open TerminalVacuumCyclotomicPrimitiveLabels (label unit_label)
open TerminalVacuumCyclotomicResidualClock (clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def leading (F G m : PTm n) :=
  leadingRows (GaussianPolynomialMultiplicationMatrix.data (coefficientRows F m) (coefficientRows G m) m zero zero)
    (embed scalarZero) m

def residualCap (G P : PTm n) := size (leading (cyclotomicRow P) G (phi P)) cap (phi P)
def diagonal (G p P : PTm n) := embeddingDiagonal G (phi P) (nodes p P)
def multiplication (G P : PTm n) := embeddedMatrix (cyclotomicRow P) G (phi P)

ipra_subst leading [subst_leadingRows,GaussianPolynomialMultiplicationMatrix.subst_data,subst_coefficientRows,
  RationalGaussianEmbedding.subst_embed,RationalGaussianEmbedding.subst_scalarZero]
ipra_subst diagonal [subst_embeddingDiagonal,subst_nodes,phi,subst_ap2]
ipra_subst multiplication [subst_embeddedMatrix,CyclotomicProgramTable.subst_cyclotomicRow,phi,subst_ap2]

private theorem size_index (C U : PTm n) {i j : PTm n} (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] size C U i ≐ size C U j := congrFst (congrAp2 stateF h (.eqRefl (data C U)))

private def sizeOrder (C U i j : PTm n) : Fm PTm n :=
  le i j ⟶ le (size C U i) (size C U j)
ipra_subst sizeOrder [subst_size]

private theorem size_mono_step (C U i j : PTm n) (hU : Γ ⊢[PRAAx] le one U)
    (room : Γ ⊢[PRAAx] le i (succ j)) (prev : Γ ⊢[PRAAx] sizeOrder C U i j) :
    Γ ⊢[PRAAx] le (size C U i) (size C U (succ j)) := by
  refine .orE (lt_or_eq_of_le room) ?_ ?_
  · have old : (lt i (succ j) :: Γ) ⊢[PRAAx] le i j := Order.le_of_lt_succ Prf.hyp0
    have next := size_succ (Γ := lt i (succ j) :: Γ) C U j
    exact le_trans (prev.wk.impE old) (le_congr (one_mul _)
      next.eqSymm (le_trans (mul_le_mul_right _ hU.wk) (le_add_right _ _)))
  · exact le_congr (size_index C U Prf.hyp0).eqSymm (.eqRefl _) (le_refl _)

private theorem size_mono (C U i j : PTm n) (hU : Γ ⊢[PRAAx] le one U) (h : Γ ⊢[PRAAx] le i j) :
    Γ ⊢[PRAAx] le (size C U i) (size C U j) := by
  have all : Γ ⊢[PRAAx] .all (sizeOrder (Syn.shift C) (Syn.shift U) (Syn.shift i) (var 0)) := by
    ipra_qfind (⟨le_QF _ _,le_QF _ _⟩) [subst_sizeOrder]
    · refine .impI ?_
      exact le_congr (size_index C U (le_antisymm Prf.hyp0 (zero_le i))).eqSymm (.eqRefl _) (le_refl _)
    · exact .impI (size_mono_step _ _ _ _ (Order.shift_one_le hU).wk.wk Prf.hyp0 Prf.hyp1)
  have arity : Γ ⊢[PRAAx] sizeOrder C U i j := by
    simpa only [subst_sizeOrder,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE j
  exact arity.impE h

private theorem input_from_rows (G P : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (shapeG : Γ ⊢[PRAAx] rowShape G (phi P) zero) :
    Γ ⊢[PRAAx] input (cyclotomicRow P) G (phi P) zero zero := by
  have shapeF : Γ ⊢[PRAAx] rowShape (cyclotomicRow P) (phi P) zero := by
    have deg := cyclotomic_degree_phi P hP
    have old := cyclotomic_row_shape (Γ := Γ) P
    ipra_eqSubst (rowShape (Syn.shift (cyclotomicRow P)) (var 0) zero : Fm PTm (n+1)) using deg,old
  exact .andI (Common.one_le_of_pos (AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le hP)))
    (.andI shapeF shapeG)

private theorem actual_root (k p t i : PTm n) (hi : Γ ⊢[PRAAx] lt i (phi (succ k)))
    (late : Γ ⊢[PRAAx] le (clock (succ k) t) p) :
    Γ ⊢[PRAAx] bounded
      (evaluate (GaussianPolynomialMonicCompanion.monicValues (coefficientRows (cyclotomicRow (succ k)) (phi (succ k)))
        (phi (succ k)) (embed scalarZero)) (Foundations.MasterCertificate.entry (nodes p (succ k)) i))
      one (unit t) := by
  let P := succ k
  have hP := Common.one_le_succ (Γ := Γ) k
  have residual := TerminalVacuumCyclotomicNativeResidual.residual k p (label P i) t (unit_label P i hP hi) late
    (TerminalVacuumCyclotomicExactness.exact_through P)
  have degree := cyclotomic_degree_phi P hP
  have same : Γ ⊢[PRAAx] TerminalVacuumCyclotomicMultiplication.rootResidual (cyclotomicRow P) (cyclotomicDegree P) p P (label P i) ≐
      evaluate (GaussianPolynomialMonicCompanion.monicValues (coefficientRows (cyclotomicRow P) (phi P)) (phi P) (embed scalarZero))
        (Foundations.MasterCertificate.entry (nodes p P) i) := by
    unfold TerminalVacuumCyclotomicMultiplication.rootResidual coefficientRows
    ipra_congr (evaluate (GaussianPolynomialMonicCompanion.monicValues (RationalRowSpanGaussianEmbedding.matrix (var 0) (var 1) one)
      (var 1) (embed scalarZero)) (var 2) : PTm 3)
      with [.eqRefl _,degree,(generator_at p P i hP hi).eqSymm]
      using [subst_evaluate,GaussianPolynomialMonicCompanion.subst_monicValues,RationalRowSpanGaussianEmbedding.subst_matrix,one,
        RationalGaussianEmbedding.subst_embed,RationalGaussianEmbedding.subst_scalarZero]
  exact GaussianRationalReciprocal.bound_congr same (.eqRefl _) (.eqRefl _) residual

/-- The finite matrix residual has a single numerator determined by
the original leading-coefficient rows and no phase-dependent factors. -/
theorem entries (k G p t : PTm n) (shapeG : Γ ⊢[PRAAx] rowShape G (phi (succ k)) zero)
    (late : Γ ⊢[PRAAx] le (clock (succ k) t) p) :
    let P := succ k
    let m := phi P
    Γ ⊢[PRAAx] entryDistances (matrixProduct (diagonal G p P) (matrix p P) m)
      (matrixProduct (matrix p P) (multiplication G P) m) m (residualCap G P) (unit t) := by
  intro P m
  let F := cyclotomicRow P
  let C := leading F G m
  have h := input_from_rows G P (Common.one_le_succ k) shapeG
  unfold entryDistances rowDistances
  ipra_enter [hi,hj] with [h,late] using [P,m,F,C,diagonal,multiplication,matrix,residualCap,input,subst_rowShape,
    subst_embeddingDiagonal,subst_embeddedMatrix,TerminalVacuumCyclotomicNativeResidual.subst_clock,
    CyclotomicProgramTable.subst_cyclotomicRow,subst_nodes,GaussianRationalFiberVandermonde.subst_W,subst_matrixProduct,
    subst_leading,subst_size,cap,phi,pw,subst_ap2,subst_unit,one]
  ipra_scope [i,j] sh Δ shifting [k,G,p,t]
  let P' := succ k'
  let m' := phi P'
  let F' := cyclotomicRow P'
  let C' := leading F' G' m'
  have hD := denominator_positive (Γ := Δ) C'
  have hU := unit_positive (Γ := Δ) t'
  have raw := RationalMonicEmbeddingDiagonal.embedding_diagonal_residual F' G' m' (nodes p' P') i j
    cap one (unit t') h (nodes_length p' P') hi hj (node_bound p' P' i (Common.one_le_succ k') hi)
    hU (actual_root k' p' t' i hi late)
  have capOne : Δ ⊢[PRAAx] le one (cap : PTm (n+2)) := pw_one_le (Common.one_le_succ two) (num 8)
  have most := size_mono C' cap j m' capOne (le_of_lt hj)
  have denom := le_congr (Common.mul_one_right (unit t')) (.eqRefl _) (mul_le_mul_left (unit t') hD)
  have pay := Common.mul_le_mul (le_congr (one_mul _).eqSymm (.eqRefl _) most) denom
  exact distance_radius_mono _ _ _ _ _ _ (GaussianRationalHorner.positive_product _ _ hU hD) hU pay raw

#print axioms entries

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicMatrixResidual
