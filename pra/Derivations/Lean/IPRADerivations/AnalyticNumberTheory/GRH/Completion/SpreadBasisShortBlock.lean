import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisShortIncreasing
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalReferenceGramCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisClasses

/-! Read the class selected by a supplementary column. Every
other class is zero. The comparison is made before applying
the filling matrix and needs no estimate for that matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData sum_zero_of_terms)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_right)
open GaussianScalarColumnSelection (cell_congr)
open GaussianTranslatedNonconstant (recode subst_recode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open SpreadNeighborRepeatedColumns (copies subst_copies offset_lt hit miss)
open TerminalReferenceGram (coordinates coordinate_at subst_coordinates)
open TerminalSourceShortNorm (stackedRows stacked_row_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def corresponds (X C c k v s j l : PTm n) := Fm.all
  (lt (var 0) (Syn.shift (k*c)) ⟶
    cell (Syn.shift (coordinates X c k v)) (var 0) (Syn.shift j) ≐
      recode (cell (Syn.shift (copies C k s c)) (var 0) (Syn.shift l)))

ipra_subst corresponds [LeanProofs.IPRA.Foundations.BoundedFormulas.subst_up_shift',subst_cell,subst_recode]

variable {X C c k v s j l p t : PTm n}

theorem block_at (h : Γ ⊢[PRAAx] corresponds X C c k v s j l)
    (hj : Γ ⊢[PRAAx] lt j v) (hp : Γ ⊢[PRAAx] lt p c) (ht : Γ ⊢[PRAAx] lt t k) :
    Γ ⊢[PRAAx] cell (entry X p) t j ≐ recode (cell (copies C k s c) (k*p+t) l) := by
  have off := offset_lt ht hp
  have qr := div_mod_unique_at (Common.pos_of_one_le (le_trans (Common.one_le_succ _) ht))
    (.eqRefl (k*p+t)) ht
  have e : Γ ⊢[PRAAx] cell (coordinates X c k v) (k*p+t) j ≐ recode (cell (copies C k s c) (k*p+t) l) := by
    ipra_elim h at (k*p+t) with [off] using [corresponds,subst_cell,subst_recode]
  exact ((coordinate_at _ _ _ _ _ _ off hj).eqTrans
    (cell_congr (Foundations.SequenceComposition.entry_congr (.eqRefl _) qr.andE₁)
      qr.andE₂ (.eqRefl _))).eqSymm.eqTrans e

theorem active_dot (F i : PTm n) (h : Γ ⊢[PRAAx] corresponds X C c k v s j l)
    (hj : Γ ⊢[PRAAx] lt j v) (hl : Γ ⊢[PRAAx] lt l (s*c))
    (hp : Γ ⊢[PRAAx] lt p c) (e : Γ ⊢[PRAAx] p ≐ quo l s) :
    Γ ⊢[PRAAx] scalarDot F (entry X p) k i j ≐ scalarDot F C k i (rem l s) := by
  unfold scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [h,hj,hl,hp,e] using [subst_corresponds,subst_scalarData,subst_entry]
  have a := block_at h hj hp ht
  have b := a.eqTrans (GaussianTranslatedNonconstant.recode_congr (hit _ ht hp hl e))
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) b).eqTrans
    ((qmul_recode_right _ _).eqTrans (scalar_body_at _ _ _ _ _).eqSymm))

theorem other_dot (F i : PTm n) (h : Γ ⊢[PRAAx] corresponds X C c k v s j l)
    (hj : Γ ⊢[PRAAx] lt j v) (hl : Γ ⊢[PRAAx] lt l (s*c))
    (hp : Γ ⊢[PRAAx] lt p c) (e : Γ ⊢[PRAAx] neg (p ≐ quo l s)) :
    Γ ⊢[PRAAx] scalarDot F (entry X p) k i j ≐ qzero := by
  unfold scalarDot
  apply sum_zero_of_terms
  ipra_enter [ht] with [h,hj,hl,hp,e] using [subst_corresponds,subst_scalarData,subst_entry,subst_qzero]
  have a := block_at h hj hp ht
  have b := a.eqTrans (GaussianTranslatedNonconstant.recode_congr (miss _ ht hp hl e))
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _) b).eqTrans
    ((qmul_recode_right _ _).eqTrans (qmul_zero_right _)))

#print axioms block_at
#print axioms active_dot
#print axioms other_dot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short
