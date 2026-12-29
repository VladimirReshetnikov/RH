import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Foundations.NaturalGram

/-! # Natural counts in rational matrix products

If one row and one column encode natural counts, their product entry is
the canonical rational code of the natural dot product. The other entries
of the two matrices are unrestricted. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowSpan (columnData subst_columnData)
open RationalRowSpanGaussianEmbedding (columnBody)
open RationalSignedInteger (natCode subst_natCode natCode_congr natCode_multiply natural_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f g : PTm 2} {A B M m K i j l x y : PTm n}

def naturalRow (f : PTm 2) (A m i x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    cell (Syn.shift A) (Syn.shift i) (var 0) ≐ natCode (inst2 f (var 0) (Syn.shift x)))

def naturalColumn (g : PTm 2) (B m j y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    cell (Syn.shift B) (var 0) (Syn.shift j) ≐ natCode (inst2 g (var 0) (Syn.shift y)))

ipra_subst naturalRow [subst_cell,subst_natCode,subst_inst2,Syn.subst_shift,Syn.shift_subst]
ipra_subst naturalColumn [subst_cell,subst_natCode,subst_inst2,Syn.subst_shift,Syn.shift_subst]

theorem naturalRow_at (h : Γ ⊢[PRAAx] naturalRow f A m i x) (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] cell A i l ≐ natCode (inst2 f l x) := by
  ipra_elim h at l with [hl] using [naturalRow,subst_cell,subst_natCode,subst_inst2]

theorem naturalColumn_at (h : Γ ⊢[PRAAx] naturalColumn g B m j y) (hl : Γ ⊢[PRAAx] lt l m) :
    Γ ⊢[PRAAx] cell B l j ≐ natCode (inst2 g l y) := by
  ipra_elim h at l with [hl] using [naturalColumn,subst_cell,subst_natCode,subst_inst2]

theorem matMul_natural_dot (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j K)
    (row : Γ ⊢[PRAAx] naturalRow f A m i x) (col : Γ ⊢[PRAAx] naturalColumn g B m j y) :
    Γ ⊢[PRAAx] cell (matMul A B M m K) i j ≐ natCode (NaturalGram.dot f g m x y) := by
  refine (matMul_cell A B M m K i j hi hj).eqTrans ?_
  refine natural_sum columnBody (NaturalGram.terms f g) m (columnData B (entry A i) j) (pairT x y) ?_
  ipra_enter [hl] with [row,col] using [RationalFiniteSum.subst_term,subst_columnData,subst_entry,
    subst_natCode,subst_naturalRow,subst_naturalColumn]
  refine (matMul_term _ _ _ _ _).eqTrans ((RationalAlgebra.multiply_congr
    (naturalRow_at row hl) (naturalColumn_at col hl)).eqTrans ?_)
  exact (natCode_multiply _ _).eqTrans (natCode_congr (NaturalGram.terms_at _ _ _ _ _).eqSymm)

theorem identityMat_eqb (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (identityMat m) i j ≐ natCode (eqb i j) := by
  ipra_cases eq_or_ne i j as [e,ne] with [hi,hj]
  · ipra_rw [eqb_of_eq e] using [subst_natCode]
    exact identityMat_diag _ _ _ hi hj e
  ipra_rw [eqb_of_ne ne] using [subst_natCode]
  exact identityMat_off _ _ _ hi hj ne

#print axioms naturalRow_at
#print axioms naturalColumn_at
#print axioms matMul_natural_dot
#print axioms identityMat_eqb

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
