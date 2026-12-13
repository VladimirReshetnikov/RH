import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFloor

/-! Transfer a lower bound on a single paired determinant to
the algebraic Gram remainder. The solver denominator can be
increased without changing the required lower bound. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qzero evaluate)
open GaussianRationalLowerBounds (lower)
open RationalMonicEmbeddingDiagonal (sampledValues sampled_value_at)
open RationalMonicExactEmbeddingCap (actual_root_rows)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open RationalPolynomialDeterminantTermsGaussianEmbedding (embedded_shape)
open TerminalCrossGrid (comparisons)
open TerminalCrossProduct (term)
open TerminalCrossScalar (reduced)
variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (f : TerminalCorrectedGram.Data n)

def floorTest (B S i : PTm n) :=
  le one B ⋏ lt i f.degree ⋏ le (unit (floorBits f.gramCost B)) S ⋏
  lower (term (f.rootTable S) f.rowCount one one f.columnCount i) one B

theorem gram_nonzero (B S i : PTm n) (hm : Γ ⊢[PRAAx] le one f.degree)
    (h : Γ ⊢[PRAAx] floorTest f B S i) :
    Γ ⊢[PRAAx] neg (evaluate (scalarRows f.D f.degree) (entry (f.sampleList S) i) ≐ qzero) := by
  unfold floorTest at h
  ipra_rcases h as ⟨hb,hi,ht,low⟩
  let t := floorBits f.gramCost B
  let d := f.entryDegree+f.entryDegree
  have rows := actual_root_rows f.F f.degree S hm (le_trans (unit_positive t) ht)
  have e := comparisons (Γ := Γ) f.left f.right f.entryDegree f.rowCount f.columnCount
    (f.sampleList S) f.degree t
  have close := TerminalCrossEntries.compare f.F f.D f.degree f.gramTable f.columnCount d
    (f.sampleList S) S (f.rootTable S) f.rowCount one one zero t hm
    (embedded_shape f.pairing f.columnCount d)
    (reduced f.modulus f.degree f.pairing f.columnCount d hm) ht rows e
  have hit := at_index _ _ _ _ _ _ (sampledValues f.D f.degree (f.sampleList S))
    f.gramCost B i hb hi close low
  exact .impI (hit.wk.impE ((sampled_value_at f.D f.degree (f.sampleList S) i hi.wk).eqTrans Prf.hyp0))

#print axioms gram_nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
