import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.GaussianPolynomialMonicRemainderSpecialization
import IPRADerivations.Analysis.Polynomials.Horner.MonicDivision.RationalPolynomialMonicHornerReductionGaussianEmbedding
import IPRADerivations.Foundations.SequenceEntries

/-! # Read the original rational single-width remainder as scalar coefficients -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMonicScalarRemainderSpecialization

open_ipra
open GaussianPolynomialMonicCompanion (values values_lookup subst_values monicValues rowShape row_shape_at
  subst_rowShape)
open GaussianPolynomialMonicRemainderSpecialization (specialize_stage)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)
open GaussianRationalMonicReduction (reducedRemainder)
open RationalGaussianEmbedding (embed scalarZero subst_embed)
open RationalPolynomialMonicCompanionGaussianEmbedding (rowsEmbedded row_embedded_at subst_rowsEmbedded)
open RationalPolynomialMonicHornerReductionGaussianEmbedding
  (input remainder remainder_rows_embedded remainder_shape targetStage width)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "entry" => Foundations.MasterCertificate.entry

/-- Strip the single constant coefficient of each embedded row, preserving
the descending row order used by the original rational companion matrix. -/
def scalarRows (A m : PTm n) : PTm n := values (matrix A m one) m (embed scalarZero)

ipra_subst scalarRows [RationalGaussianEmbedding.subst_scalarZero]

theorem embedded_values_eq (A B m c x : PTm n)
    (hA : Γ ⊢[PRAAx] rowShape A m c) (hB : Γ ⊢[PRAAx] rowShape B m c)
    (embedded : Γ ⊢[PRAAx] rowsEmbedded A B m c) :
    Γ ⊢[PRAAx] values (matrix A m (succ c)) m (embed x) ≐ values B m (embed x) := by
  apply sequence_eq_of_entries
  ipra_enter [hi] with [hA, hB, embedded]
    using [subst_values, subst_matrix, subst_embed, subst_rowShape, subst_rowsEmbedded, Foundations.MasterCertificate.subst_entry]
  let sh := fun t : PTm n => Syn.shift t
  let i : PTm (n+1) := var 0
  let x₁ := sh x
  let A₁ := sh A
  let B₁ := sh B
  let m₁ := sh m
  let c₁ := sh c
  have first := RationalBivariateGaussianEmbedding.row_evaluation A₁ m₁ c₁ x₁ i hA hi
  have second := RationalPolynomialBuffersGaussianEmbedding.evaluation_transport (entry A₁ i) (entry B₁ i)
    (succ c₁) x₁ (row_shape_at _ _ _ _ hA hi) (row_shape_at _ _ _ _ hB hi) (row_embedded_at _ _ _ _ _ embedded hi)
  exact (values_lookup _ _ _ _ hi).eqTrans
    (first.eqSymm.eqTrans (second.eqTrans (values_lookup _ _ _ _ hi).eqSymm))

private theorem values_width_congr (A m c d x : PTm n) (h : Γ ⊢[PRAAx] c ≐ d) :
    Γ ⊢[PRAAx] values (matrix A m c) m (embed x) ≐ values (matrix A m d) m (embed x) := by
  ipra_congr (values (matrix (var 0) (var 1) (var 2)) (var 1) (embed (var 3)) : PTm 4)
    with [.eqRefl A, .eqRefl m, h, .eqRefl x]

/-- Specializing the exact rational bivariate remainder agrees with applying
the existing scalar monic division to the exact flattened inputs. -/
theorem scalar_remainder (F A m N : PTm n) (h : Γ ⊢[PRAAx] input F A m zero zero N) :
    Γ ⊢[PRAAx] scalarRows (remainder F A m zero zero N) m ≐
      reducedRemainder (monicValues (matrix F m one) m (embed scalarZero)) (scalarRows A (succ N)) m N := by
  let B := remainder F A m zero zero N
  let T := targetStage F A m zero zero (succ N) (succ N)
  let x : PTm n := embed scalarZero
  let c : PTm n := width zero zero (succ N)
  have bShape := remainder_shape F A m zero zero N h
  have tShape : Γ ⊢[PRAAx] rowShape T m c := GaussianPolynomialMonicHornerReduction.stage_shape _ _ _ _ _ _
  have hWidth : Γ ⊢[PRAAx] one ≐ succ c := by unfold c width; ipra_ring
  have exactRows := (values_width_congr B m one (succ c) scalarZero hWidth).eqTrans
    (embedded_values_eq B T m c scalarZero bShape tShape (remainder_rows_embedded F A m zero zero N h))
  exact exactRows.eqTrans (specialize_stage (matrix F m one) (matrix A (succ N) one) m zero zero (succ N) x (succ N)
    h.andE₁ (RationalBivariateGaussianEmbedding.embedded_row_shape F m zero)
    (RationalBivariateGaussianEmbedding.embedded_row_shape A (succ N) zero) (le_refl _))

end LeanProofs.IPRA.Analysis.RationalMonicScalarRemainderSpecialization
