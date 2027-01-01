import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianMonicResidualRadius
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianGeneratedSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAuxiliaryRadius
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAuxiliaryTerms

/-! # A single integral column in a translated class

At each group index the entire column is present or the entire column
is zero. The set of active indices may vary between classes. At every
generator label the resulting column is a scalar multiple of the same
integral generator. The group order squared bounds the scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 75000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianMonicResidualRadius (zero_bounded)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qmul qzero subst_qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianScaledColumn (scaled)
open PrincipalSlots (first second width places groupSize markedWeight markedParameter)
open RationalArithmetic (select_zero)
open RationalConstantEvaluation (constantRow)
open RationalGaussianEmbedding (embed scalarZero embed_zero)
open RationalIntegerTable (integralCells lift embedded)
open RationalProjectedEnergy.Regular (scaledCoefficient kernel_coefficient_bound)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalGeneratorCoordinate (directTerm directBody data direct_term_at)
open TerminalGeneratorReference (referenceClasses at_reference)
open TerminalLatticeSample (samples)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V} {x τ : PTm 1}

def markedScalar (x τ : PTm 1) :=
  embed (scaledCoefficient markedWeight (groupSize x) τ (inst1 markedParameter x))

theorem marked_bound (hx : dominatesAt M z x) (ht : lt τ (groupSize x) ∈ theory M z) :
    bounded (markedScalar x τ) (groupSize x) one ∈ theory M z := by
  ipra_derive [bd := hx.principal_parameters.1,pr := hx.marked_kernel,sym := hx.marked_symmetric,ht]
  exact kernel_coefficient_bound (q := inst1 first x) (p := inst1 second x)
    (d := inst1 width x) (f := inst1 places x) bd.andE₁.andE₁ bd.andE₂.andE₁.andE₁ pr.andE₂ sym ht

variable (a : TranslatedTable) (d : TraceData 1) (F μ h j : PTm 1)

/-- The same choice of active indices works for every coordinate. -/
def constantChoice (M : PRAModel) (z : M.V) (x Y w p : PTm 1) (f : PTm 2) (u : PTm 1) :=
  let read := fun τ l v =>
    (cell (cell a.responses h j) τ l ≐ samples F (constantRow v d.degree) d.degree μ) ∈ theory M z
  ∀ τ, lt τ (groupSize x) ∈ theory M z →
    ((inst2 f τ u ≐ qzero) ∈ theory M z ∧ ∀ l, lt l d.coordinates ∈ theory M z → read τ l scalarZero) ∨
    ((inst2 f τ u ≐ markedScalar x τ) ∈ theory M z ∧ ∀ l, lt l d.coordinates ∈ theory M z →
      read τ l (cell (lift Y d.coordinates w) l p))

theorem auxiliary_class_factor {r i Y w p u : PTm 1} {f : PTm 2}
    (gen : Generated M z) (hx : dominatesAt M z x)
    (hh : lt h d.classes ∈ theory M z) (hj : lt j d.columns ∈ theory M z)
    (ha : le r j ∈ theory M z) (hi : lt i d.degree ∈ theory M z)
    (integral : integralCells Y d.coordinates w ∈ theory M z) (hp : lt p w ∈ theory M z)
    (choice : a.constantChoice d F μ h j M z x Y w p f u) :
    let G := groupSize x
    let P := a.packets x d r
    let X := referenceClasses P d.degree i d.classes d.coordinates d.columns G d.support r
    bounded (sum f G u) (G*G) one ∈ theory M z ∧
      scaled (entry X h) Y d.coordinates j p (sum f G u) ∈ theory M z := by
  intro G P X
  constructor
  · apply GaussianGeneratedSum.bound gen (of_derivation .nil (le_refl _))
    intro τ ht
    rcases choice τ ht with ⟨e,_⟩ | ⟨e,_⟩
    · ipra_derive [e]
      exact bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) (zero_bounded _ _ (le_refl _))
    · ipra_derive [e,b := marked_bound hx ht]
      exact bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) b
  unfold scaled
  ipra_model_enter gen [l,hl] using [Fm.subst_eq,subst_cell,subst_qmul]
  let z₀ := data (cell P h j) d.degree i l zero
  have factor : (sum directBody G z₀ ≐ qmul (cell Y l p) (sum f G u)) ∈ theory M z := by
    apply GaussianGeneratedSum.scale gen
    intro τ ht
    rcases choice τ ht with ⟨e,read⟩ | ⟨e,read⟩
    · ipra_derive [hh,hj,ha,hi,ht,e,a₀ := read l hl]
      refine (direct_term_at _ _ _ _ _).eqTrans
        ((a.auxiliary_constant x d r F μ h j τ l i hh hj ha ht hi _ a₀).eqTrans ?_)
      exact ((qmul_congr embed_zero (.eqRefl _)).eqTrans (qmul_zero_left _)).eqTrans
        ((qmul_congr (.eqRefl _) e).eqTrans (qmul_zero_right _)).eqSymm
    · ipra_derive [hh,hj,ha,hi,ht,integral,hl,hp,e,a₁ := read l hl]
      have eq := (matrix_lookup (lift Y d.coordinates w) _ _ _ _ hl hp).eqSymm.eqTrans (embedded integral hl hp)
      refine (direct_term_at _ _ _ _ _).eqTrans
        ((a.auxiliary_constant x d r F μ h j τ l i hh hj ha ht hi _ a₁).eqTrans ?_)
      exact (qmul_congr eq e.eqSymm).eqTrans (qmul_recode_left _ _)
  ipra_derive [hh,hl,hj,ha,factor]
  have read := (at_reference P d.degree i d.classes d.coordinates d.columns G d.support r h l j hh hl hj).eqTrans
    (select_zero _ _ _ ((Common.congrSg ha).eqTrans Signum.sg_zero))
  exact read.eqTrans (factor.eqTrans (qmul_commutative _ _))

#print axioms marked_bound
#print axioms auxiliary_class_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable
