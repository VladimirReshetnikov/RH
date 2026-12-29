import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmbeddedProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralBlocks
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBoundedArrowCode
import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableBounds
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius
import IPRADerivations.Foundations.BooleanBits
import IPRADerivations.Foundations.BoundedInduction

/-! # Testing and bounding canonical matrix pairs

The test accepts exactly the valid codes. For an integer matrix with
entry bound H, each normalized cell has numerator parts at most H and
denominator one. Two applications of the sequence bound therefore give
a cap on the entire canonical code. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalBoundedArrowCode

open_ipra
open LeanProofs.IPRA.Foundations.BooleanBits (Bit)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm bit bit_subst bit_cases bounded_reflection)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence)
open LeanProofs.IPRA.Foundations.Table (cell subst_cell table subst_table table_lookup)
open LeanProofs.IPRA.IntOrder (zabs)
open RationalEmbeddedLength (entries subst_entries entries_at)
open RationalGaussianEmbedding (bounded_embed_iff scalar_recode_equal)
open RationalIntegerNormalization (integerCode positivePart negativePart subst_normalize)
open RationalIntegralBlocks (integerRect subst_integerRect integer_at)
open RationalMatrixAlgebra
open RationalNormalForm (normalize_fixed_point)
open RationalSignedInteger (normalize_one)
open RationalSupMetric (numeratorOf subst_numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {k m C A U V H i j : PTm n}

ipra_bounded valid (k m C) as validSyntax valid_formula

private def validTest : BFm 3 := validSyntax (var 0) (var 1) (var 2)

def validBit (k m C : PTm n) := bit validTest ![k,m,C]

ipra_subst validBit [bit_subst]

theorem validBit_cases (k m C : PTm n) : Γ ⊢[PRAAx] Bit (validBit k m C) :=
  bit_cases validTest _

theorem validBit_iff (k m C : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (validBit k m C ≐ one) (valid k m C) := by
  have p := bounded_reflection (Γ := Γ) validTest ![k,m,C]
  rw [validTest,valid_formula,subst_valid] at p
  exact p

def matrixCap (m H : PTm n) :=
  sequence (var 1) m (sequence (var 1) m (pairT (pairT H H) zero))

ipra_subst matrixCap [subst_sequence,subst_pairT]

private theorem code_le {v : ZT n} (h : Γ ⊢[PRAAx] le (zabs v) H) :
    Γ ⊢[PRAAx] le (integerCode v) (pairT (pairT H H) zero) := by
  change Γ ⊢[PRAAx] le (positivePart v + negativePart v) H at h
  exact pairT_mono (pairT_mono (le_trans (le_add_right _ _) h) (le_trans (le_add_left _ _) h))
    (le_refl zero)

theorem canon_cell_le (ia : Γ ⊢[PRAAx] integerRect A m m) (h : Γ ⊢[PRAAx] entries A m m H)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] le (cell (canon A m) i j) (pairT (pairT H H) zero) := by
  have den := integer_at ia hi hj
  have e := (bounded_embed_iff _ _ (le_refl one)).iffMp (entries_at h hi hj)
  have size : Γ ⊢[PRAAx] le (zabs (numeratorOf (cell A i j))) H :=
    le_congr (Common.mul_one_right _) (Common.mul_one_right _)
      (le_congr (.eqRefl _) (congrMul (.eqRefl _) den) e)
  have wf := wellFormedRect_at (wellFormedRect_matMul (identityMat m) A m m m) hi hj
  have eq : Γ ⊢[PRAAx] cell (canon A m) i j ≐ integerCode (numeratorOf (cell A i j)) := by
    refine (normalize_fixed_point _ wf).eqSymm.eqTrans
      ((scalar_recode_equal _ _ (matEq_at (canon_matEq A m) hi hj)).eqTrans ?_)
    unfold RationalArithmetic.recode
    ipra_rw [den] using [subst_normalize,subst_numeratorOf]
    exact normalize_one _
  exact le_congr eq.eqSymm (.eqRefl _) (code_le size)

private theorem table_bound (body : PTm 3) (m x C : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
        le (cell (Syn.shift (Syn.shift (table body m m x))) (var 1) (var 0))
          (Syn.shift (Syn.shift C))))) :
    Γ ⊢[PRAAx] le (table body m m x) (sequence (var 1) m (sequence (var 1) m C)) := by
  apply TableBounds.table_le_cap
  have cells := h.allImpOpen.allImpOpen
  simp only [Syn.shift,subst_table] at cells
  have hi : (lt (var 0) (Syn.shift m) :: Γ.map Fm.shift) ⊢[PRAAx] lt (var 0) (Syn.shift m) := Prf.hyp0
  exact le_congr (table_lookup body _ _ _ (var 1) (var 0) (Order.shift_lt hi).wk Prf.hyp0)
    (.eqRefl _) cells

theorem canon_le_cap (ia : Γ ⊢[PRAAx] integerRect A m m) (h : Γ ⊢[PRAAx] entries A m m H) :
    Γ ⊢[PRAAx] le (canon A m) (matrixCap m H) := by
  have bound : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      Fm.all (lt (var 0) (Syn.shift (Syn.shift m)) ⟶
        le (cell (Syn.shift (Syn.shift (canon A m))) (var 1) (var 0))
          (Syn.shift (Syn.shift (pairT (pairT H H) zero))))) := by
    ipra_enter [hi,hj] with [ia,h] using [subst_integerRect,subst_entries,subst_canon,
      subst_pairT,subst_cell]
    exact canon_cell_le ia h hi hj
  exact table_bound _ m _ (pairT (pairT H H) zero) bound

theorem valid_of_entries (iu : Γ ⊢[PRAAx] integerRect U m m) (iv : Γ ⊢[PRAAx] integerRect V m m)
    (hu : Γ ⊢[PRAAx] entries U m m H) (hv : Γ ⊢[PRAAx] entries V m m H) :
    Γ ⊢[PRAAx] valid (pairT (canon U m) (canon V m)) m (matrixCap m H) :=
  valid_canon (canon_le_cap iu hu) (canon_le_cap iv hv)

#print axioms valid_formula
#print axioms subst_validBit
#print axioms validBit_cases
#print axioms validBit_iff
#print axioms canon_cell_le
#print axioms canon_le_cap
#print axioms valid_of_entries

end LeanProofs.IPRA.Analysis.RationalBoundedArrowCode
