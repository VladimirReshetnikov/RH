import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborResidueMatrix
import IPRADerivations.Foundations.SequenceCaps

/-! A primitive recursive search bound for integral matrix codes.
A bound on each signed entry controls the actual product code,
including the lengths and both layers of reverse lists. -/

set_option autoImplicit false
set_option maxHeartbeats 360000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCodeBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_sequence entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_row_at subst_rightMap)
open GaussianTranslatedNonconstant (recode)
open RationalGaussianEmbedding (scalarZero)
open SourceCoefficientReductionSignedScalar (recode_code)
open SpreadNeighborScalar (plus minus subst_plus subst_minus)
open SpreadNeighborIntegral (integer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Foundations.SequenceCaps (limit subst_limit packed)

def scalar (B : PTm n) := pairT (pairT (pairT B B) zero) scalarZero
def bound (N B : PTm n) := limit N (limit N (scalar B))

def small (q B : PTm n) :=
  le (monus (plus q) (minus q)) B ⋏ le (monus (minus q) (plus q)) B

def row (X N B i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (cell (Syn.shift X) (Syn.shift i) (var 0)) (scalar (Syn.shift B)))

def matrix (X N B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ row (Syn.shift X) (Syn.shift N) (Syn.shift B) (var 0))

ipra_subst scalar [RationalGaussianEmbedding.subst_scalarZero]
ipra_subst bound [subst_limit,subst_scalar]
ipra_subst small [subst_plus,subst_minus]
ipra_subst row [Syn.subst_shift,Syn.shift_subst,subst_cell,subst_scalar]
ipra_subst matrix [Syn.subst_shift,Syn.shift_subst,subst_row]

theorem code {q B : PTm n} (h : Γ ⊢[PRAAx] integer q) (s : Γ ⊢[PRAAx] small q B) :
    Γ ⊢[PRAAx] le (recode q) (scalar B) := by
  have e := congrPairT (recode_code (Γ := Γ) (⟨plus q,minus q⟩ : ZT n)) (.eqRefl scalarZero)
  exact le_congr (h.eqTrans e).eqSymm (.eqRefl _)
    (pairT_mono (pairT_mono (pairT_mono s.andE₁ s.andE₂) (le_refl _)) (le_refl _))

theorem row_bound (G X N B i : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] row (rightMap G X N N N) N B i) :
    Γ ⊢[PRAAx] le (entry (rightMap G X N N N) i) (limit N (scalar B)) := by
  refine le_congr (right_map_row_at _ _ _ _ _ _ hi).eqSymm (.eqRefl _) (packed _ _ _ _ ?_)
  ipra_enter [hj] with [hi,h] using [subst_sequence,subst_entry,subst_scalar,subst_row,subst_rightMap,
    GaussianRationalRowSpan.subst_combinationData]
  refine le_congr (entry_congr (right_map_row_at _ _ _ _ _ _ hi) (.eqRefl _)) (.eqRefl _) ?_
  ipra_elim h at (var 0) with [hj] using [subst_scalar,cell,subst_entry]

theorem matrix_bound (G X N B : PTm n) (h : Γ ⊢[PRAAx] matrix (rightMap G X N N N) N B) :
    Γ ⊢[PRAAx] le (rightMap G X N N N) (bound N B) := by
  refine packed _ _ _ _ ?_
  ipra_enter [hi] with [h] using [subst_sequence,subst_limit,subst_scalar,subst_matrix,subst_rightMap]
  refine row_bound _ _ _ _ _ hi ?_
  ipra_elim h at (var 0) with [hi] using [subst_row]

#print axioms matrix_bound
#print axioms code

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCodeBound
