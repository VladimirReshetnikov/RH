import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleEvaluation

/-! One nonzero value of each of the three reduced factors
suffices for full rank over a quotient domain. The samples may
come from any list, with a separate index for each factor. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_length)
open GaussianRationalHorner (hornerF horner_succ horner_zero horner_congr_entries qzero evaluate)
open GaussianRationalPolynomialBuffers (zeros zeros_lookup zeros_prefix)
open GaussianPolynomialMonicCompanion (rowShape values_lookup values_length)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qzero_add)
open RationalGaussianEmbedding (embed scalarZero embed_canonical)
open RationalBivariateGaussianEmbedding (embedded_row_length)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalMonicScalarRemainderSpecialization (scalarRows subst_scalarRows)
open RationalMonicEmbeddingDiagonal (sampledValues sampled_value_at)
open TerminalQuotientKernel (zeroAt subst_zeroAt at_cell)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalQuotientDomain (domain)
open TerminalCrossScalar (shaped)
open RationalMonicScalarNorm (norm multiplicationMatrix norm_nonzero_of_full_rank)
open RationalDeterminantPrimeProduct (determinant_numerator_positive)
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem nonzero_norm (F G m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (d : Γ ⊢[PRAAx] domain F m) (h : Γ ⊢[PRAAx] neg (zeroAt G m)) :
    Γ ⊢[PRAAx] nonzero (norm F G m) := by
  have full := TerminalQuotientDomain.full F G m hm len hf hg d h
  exact determinant_numerator_positive (multiplicationMatrix F G m) m
    (norm_nonzero_of_full_rank F G m full)

variable (f : TerminalCorrectedGram.Data n)

theorem full_of_live_factors (r : PTm n) (hm : Γ ⊢[PRAAx] le one f.degree)
    (d : Γ ⊢[PRAAx] f.fieldTest)
    (x : Γ ⊢[PRAAx] neg (zeroAt f.D f.degree))
    (y : Γ ⊢[PRAAx] neg (zeroAt f.G f.degree))
    (z : Γ ⊢[PRAAx] neg (zeroAt f.Z f.degree)) :
    Γ ⊢[PRAAx] f.full r := by
  have hd := (TerminalCrossScalar.ready f.modulus f.degree f.pairing f.columnCount (f.entryDegree+f.entryDegree) hm).andE₂.andE₂
  have len : Γ ⊢[PRAAx] length f.F ≐ f.degree := sequence_length _ _ _
  have hf := shaped (Γ := Γ) f.modulus f.degree
  exact f.full_of_factors r hm
    (nonzero_norm f.F f.D f.degree hm len hf hd d x)
    (nonzero_norm f.F f.G f.degree hm len hf (shaped _ _) d y)
    (nonzero_norm f.F f.Z f.degree hm len hf (shaped _ _) d z)

def detected (B i j k : PTm n) :=
  lt i f.degree ⋏ lt j f.degree ⋏ lt k f.degree ⋏
  neg (entry (sampledValues f.D f.degree B) i ≐ qzero) ⋏
  neg (entry (sampledValues f.G f.degree B) j ≐ qzero) ⋏
  neg (entry (sampledValues f.Z f.degree B) k ≐ qzero)

theorem full_of_three (r B i j k : PTm n) (hm : Γ ⊢[PRAAx] le one f.degree)
    (d : Γ ⊢[PRAAx] f.fieldTest) (h : Γ ⊢[PRAAx] detected f B i j k) :
    Γ ⊢[PRAAx] f.full r := by
  unfold detected at h
  ipra_rcases h as ⟨hi,hj,hk,x,y,z⟩
  exact full_of_live_factors f r hm d (sample_detects _ _ _ _ hi x)
    (sample_detects _ _ _ _ hj y) (sample_detects _ _ _ _ hk z)

#print axioms nonzero_norm
#print axioms full_of_live_factors
#print axioms full_of_three

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
