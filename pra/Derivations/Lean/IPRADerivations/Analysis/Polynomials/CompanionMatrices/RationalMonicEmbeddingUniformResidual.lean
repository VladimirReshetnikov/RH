import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicEmbeddingDiagonal
import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianCharacteristicFactorBounds

/-! # A common comparison for the entire sampled embedding matrix

The finite correction grows with its Horner prefix. Its value at the
matrix size therefore pays the entry error at every original column.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMonicEmbeddingUniformResidual

open_ipra
open GaussianCharacteristicFactorBounds (entryDistances subst_rowDistances)
open GaussianPolynomialMonicCompanion (monicValues)
open GaussianPolynomialMonicNorm (input subst_input)
open GaussianPolynomialMultiplicationResidualBound (leadingRows subst_leadingRows)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric)
open GaussianRationalFiberVandermonde (W)
open GaussianRationalHorner (positive_product)
open GaussianRationalMatrixFiniteSums (matrixProduct)
open GaussianRationalMetric (bounded)
open GaussianRationalVariableHornerBudget (size denominator denominator_positive size_succ)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicEmbeddingDiagonal (embeddingDiagonal embedding_diagonal_residual)
open RationalMonicScalarNorm (embeddedMatrix)
open RationalMonicVandermondeResidual (coefficientRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry
local notation "length" => Foundations.SequenceComposition.length
local notation "stageData" => GaussianPolynomialMultiplicationMatrix.data

private def sizeOrder (C R j k : PTm n) : Fm PTm n := le j k ⟶ le (size C R j) (size C R k)
ipra_subst sizeOrder

private theorem size_step (C R j : PTm n) (hR : Γ ⊢[PRAAx] le one R) :
    Γ ⊢[PRAAx] le (size C R j) (size C R (succ j)) := by
  have grow : Γ ⊢[PRAAx] le (size C R j) (R*size C R j) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (size C R j) hR)
  exact le_congr (.eqRefl _) (size_succ C R j).eqSymm (le_trans grow (le_add_right _ _))

theorem size_monotone (C R j k : PTm n) (hR : Γ ⊢[PRAAx] le one R) (hjk : Γ ⊢[PRAAx] le j k) :
    Γ ⊢[PRAAx] le (size C R j) (size C R k) := by
  let C₁ := Syn.shift C
  let R₁ := Syn.shift R
  let j₁ := Syn.shift j
  have all : Γ ⊢[PRAAx] .all (sizeOrder C₁ R₁ j₁ (var 0)) := by
    ipra_qfind (⟨le_QF _ _, le_QF _ _⟩) [C₁, R₁, j₁, subst_sizeOrder]
    · refine .impI ?_
      have hj : (le j zero :: Γ) ⊢[PRAAx] j ≐ zero := le_antisymm Prf.hyp0 (zero_le j)
      have eq : (le j zero :: Γ) ⊢[PRAAx] size C R j ≐ size C R zero := by
        ipra_congr (size (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl C, .eqRefl R, hj]
      exact le_congr eq.eqSymm (.eqRefl _) (le_refl _)
    · refine .impI ?_
      let i : PTm (n+1) := var 0
      have hR₁ : Γ.map Fm.shift ⊢[PRAAx] le one R₁ := Order.shift_one_le hR
      refine .orE (lt_or_eq_of_le (Prf.hyp0 : (le j₁ (succ i) :: sizeOrder C₁ R₁ j₁ i :: Γ.map Fm.shift)
        ⊢[PRAAx] le j₁ (succ i))) ?_ ?_
      · exact le_trans (.impE Prf.hyp1.wk ((succ_monus_succ _ _).eqSymm.eqTrans Prf.hyp0))
          (size_step C₁ R₁ i hR₁.wk.wk.wk)
      · have eq : (j₁ ≐ succ i) :: le j₁ (succ i) :: sizeOrder C₁ R₁ j₁ i :: Γ.map Fm.shift
            ⊢[PRAAx] size C₁ R₁ j₁ ≐ size C₁ R₁ (succ i) := by
          ipra_congr (size (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl C₁, .eqRefl R₁, Prf.hyp0]
        exact le_congr eq.eqSymm (.eqRefl _) (le_refl _)
  have rule : Γ ⊢[PRAAx] sizeOrder C R j k := by
    ipra_simpa_inst [C₁, R₁, j₁, subst_sizeOrder] using all.allE k
  exact rule.impE hjk

def rootRows (F m L R A B : PTm n) : Fm PTm n := .all (lt (var 0) (Syn.shift m) ⟶
  (bounded (entry (Syn.shift L) (var 0)) (Syn.shift R) one ⋏
   bounded (GaussianRationalHorner.evaluate (monicValues (coefficientRows (Syn.shift F) (Syn.shift m))
     (Syn.shift m) (embed scalarZero)) (entry (Syn.shift L) (var 0))) (Syn.shift A) (Syn.shift B)))

ipra_subst rootRows [Syn.subst_shift, Syn.shift_subst]

theorem root_row_at (F m L R A B i : PTm n) (h : Γ ⊢[PRAAx] rootRows F m L R A B) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] bounded (entry L i) R one ⋏
      bounded (GaussianRationalHorner.evaluate (monicValues (coefficientRows F m) m (embed scalarZero)) (entry L i)) A B := by
  have row : Γ ⊢[PRAAx] lt i m ⟶ (bounded (entry L i) R one ⋏
      bounded (GaussianRationalHorner.evaluate (monicValues (coefficientRows F m) m (embed scalarZero)) (entry L i)) A B) := by
    simpa only [rootRows, Fm.subst_imp, Fm.subst_and, subst_lt, GaussianRationalMetric.subst_bounded,
      Foundations.MasterCertificate.subst_entry, GaussianRationalHorner.subst_evaluate,
      GaussianPolynomialMonicCompanion.subst_monicValues, RationalMonicVandermondeResidual.subst_coefficientRows,
      RationalGaussianEmbedding.subst_embed, RationalGaussianEmbedding.subst_scalarZero,
      PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using h.allE i
  exact row.impE hi

/-- Each selected root residual supplies the whole actual matrix
entry-distance row at one common numerator and denominator. -/
theorem actual_embedding_entry_distances (F G m L R A B : PTm n)
    (h : Γ ⊢[PRAAx] input F G m zero zero) (hs : Γ ⊢[PRAAx] length L ≐ m)
    (hR : Γ ⊢[PRAAx] le one R) (hB : Γ ⊢[PRAAx] le one B)
    (rows : Γ ⊢[PRAAx] rootRows F m L R A B) :
    let C := leadingRows (stageData (coefficientRows F m) (coefficientRows G m) m zero zero) (embed scalarZero) m
    Γ ⊢[PRAAx] entryDistances (matrixProduct (W L m) (embeddedMatrix F G m) m)
      (matrixProduct (embeddingDiagonal G m L) (W L m) m) m (A*size C R m) (B*denominator C) := by
  let C := leadingRows (stageData (coefficientRows F m) (coefficientRows G m) m zero zero) (embed scalarZero) m
  refine .allI (.impI (.allI (.impI ?_)))
  let sh (u : PTm n) := Syn.shift (Syn.shift u)
  let i : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  let Δ := lt j (sh m) :: lt i (sh m) :: (Γ.map Fm.shift).map Fm.shift
  let Cs := leadingRows (stageData (coefficientRows (sh F) (sh m)) (coefficientRows (sh G) (sh m))
    (sh m) zero zero) (embed scalarZero) (sh m)
  have hs' : Δ ⊢[PRAAx] length (sh L) ≐ sh m := by
    simpa only [Δ, sh, Fm.shift, Fm.subst_eq, Syn.shift, Foundations.SequenceComposition.subst_length] using hs.shift.shift.wk.wk
  have h' : Δ ⊢[PRAAx] input (sh F) (sh G) (sh m) zero zero := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_input, PTm.subst_zero] using h.shift.shift.wk.wk
  have rs : Δ ⊢[PRAAx] rootRows (sh F) (sh m) (sh L) (sh R) (sh A) (sh B) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_rootRows] using rows.shift.shift.wk.wk
  have allowance := root_row_at (sh F) (sh m) (sh L) (sh R) (sh A) (sh B) i rs Prf.hyp1
  have den := positive_product _ _ (Order.shift_one_le (Order.shift_one_le hB)).wk.wk (denominator_positive (Γ := Δ) Cs)
  have approximation := embedding_diagonal_residual (sh F) (sh G) (sh m) (sh L) i j (sh R) (sh A) (sh B)
    h' hs' Prf.hyp1 Prf.hyp0 allowance.andE₁ (Order.shift_one_le (Order.shift_one_le hB)).wk.wk allowance.andE₂
  have growth := size_monotone Cs (sh R) j (sh m) (Order.shift_one_le (Order.shift_one_le hR)).wk.wk
    (le_of_lt (Prf.hyp0 : Δ ⊢[PRAAx] lt j (sh m)))
  have fitted := distance_radius_mono _ _ _ _ _ _ den den
    (mul_le_mul_right _ (mul_le_mul_left (sh A) growth)) (distance_symmetric _ _ _ _ den approximation)
  simpa only [entryDistances, GaussianCharacteristicFactorBounds.rowDistances, C, Cs, Δ, sh, i, j, List.map_cons,
    Fm.shift, subst_lt, Syn.shift, Syn.subst_var, Fin.succ_zero_eq_one, GaussianRationalFiberVandermonde.subst_W,
    GaussianRationalMatrixFiniteSums.subst_matrixProduct, RationalMonicScalarNorm.subst_embeddedMatrix,
    RationalMonicEmbeddingDiagonal.subst_embeddingDiagonal, GaussianRationalVariableHornerBudget.subst_size,
    GaussianRationalVariableHornerBudget.subst_denominator, subst_leadingRows, GaussianPolynomialMultiplicationMatrix.subst_data,
    RationalMonicVandermondeResidual.subst_coefficientRows, RationalGaussianEmbedding.subst_embed,
    RationalGaussianEmbedding.subst_scalarZero, PTm.subst_zero, PTm.subst_succ, PTm.subst_mul] using fitted

end LeanProofs.IPRA.Analysis.RationalMonicEmbeddingUniformResidual
