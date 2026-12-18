import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnBlockCode
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnFixedSuffix
import IPRADerivations.Foundations.WordZipSum

/-! # The fixed-column sum as a sum over rectangular blocks

Fix the lower-right word T and sum over the upper-right word X.
The weight of a singular block matrix is zero. Both word intervals
therefore include every rectangular matrix over the base field. -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular (field)
open LeanProofs.IPRA.Foundations.PrefixSum (signedSuffix signedSuffix_at)
open LeanProofs.IPRA.Foundations.WordZip (rowData subst_rowData rowsData subst_rowsData)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N i X : PTm n}

def blockWeight (f : ZB) := Foundations.WordZip.row (signedSuffix (raw f))
def blockWeights (f : ZB) := Foundations.WordZip.rows (signedSuffix (raw f))

def blockData (p N i S T x : PTm n) :=
  rowData (pw p (monus N i)) (pw p i) (monus N i) T (suffixData p N i S x)

def blocksData (p N i S x : PTm n) :=
  rowsData (pw p (monus N i)) (pw p i) (monus N i) (suffixData p N i S x)

def blockSum (f : ZB) (p N i S T x : PTm n) :=
  (blockWeight f).sum (pw (pw p i) (monus N i)) (blockData p N i S T x)

ipra_subst blockData [subst_rowData,subst_suffixData]
ipra_subst blocksData [subst_rowsData,subst_suffixData]
ipra_subst blockSum [ZB.subst_sum,subst_blockData]

theorem blockWeight_at (f : ZB) (S T x : PTm n) (hX : Γ ⊢[PRAAx] lt X (pw (pw p i) (monus N i))) :
    ZT.toZ Γ ((blockWeight f).val X (blockData p N i S T x)) =
      ZT.toZ Γ ((raw f).val (blockCode p N i S T X) (rawData p N x)) := by
  unfold blockWeight blockData suffixData
  rw [Foundations.WordZip.row_at _ _ _ _ hX,signedSuffix_at]
  rfl

theorem blockWeights_at (f : ZB) (p N i S T x : PTm n) :
    ZT.toZ Γ ((blockWeights f).val T (blocksData p N i S x)) =
      ZT.toZ Γ (blockSum f p N i S T x) :=
  Foundations.WordZip.rows_at _ _ _ _ _ _

theorem fixed_blocks (f : ZB) (S x : PTm n) (hf : Γ ⊢[PRAAx] field p N)
    (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] ZT.eq (fixedSum f p N i S x)
      ((blockWeights f).sum (pw (pw p (monus N i)) (monus N i)) (blocksData p N i S x)) := by
  have h := le_trans Common.one_le_two hf.andE₁
  have e := congrAp2 powF (.eqRefl (monus N i)) (block_radix p hi)
  apply ZT.derive
  rw [ZT.toZ_eq (fixed_suffix _ _ _ hf hi)]
  refine Eq.trans ?_ (ZT.toZ_eq (Foundations.WordZip.sum_rows _ _ _ (pw_one_le h _) (pw_one_le h _)))
  simp only [ZB.toZ_sum]
  rw [natEq (congrAp2 _ e (.eqRefl _)),natEq (congrAp2 _ e (.eqRefl _))]

def blockCancellation (f : ZB) (p N i S x : PTm n) :=
  Fm.all (lt (var 0) (pw (pw (Syn.shift p) (monus (Syn.shift N) (Syn.shift i)))
      (monus (Syn.shift N) (Syn.shift i))) ⟶
    ZT.eq (blockSum f (Syn.shift p) (Syn.shift N) (Syn.shift i) (Syn.shift S) (var 0) (Syn.shift x))
      (ZT.ofNat zero))

ipra_subst blockCancellation [Syn.shift_subst,Syn.subst_shift,subst_blockSum,ZT.subst_eq,ZT.subst_ofNat]

theorem fixed_zero_of_blocks {f : ZB} {S x : PTm n}
    (hf : Γ ⊢[PRAAx] field p N) (hi : Γ ⊢[PRAAx] le i N)
    (h : Γ ⊢[PRAAx] blockCancellation f p N i S x) :
    Γ ⊢[PRAAx] ZT.eq (fixedSum f p N i S x) (ZT.ofNat zero) := by
  apply ZT.derive
  rw [ZT.toZ_eq (fixed_blocks _ _ _ hf hi)]
  refine (Foundations.SignedIncidence.constant_sum (K := ZT.ofNat zero) ?_).trans (by simp)
  unfold blockCancellation at h
  ipra_enter [ht] using [subst_blocksData]
  apply ZT.derive
  rw [blockWeights_at]
  exact ZT.toZ_eq (h.allOpen.wk.impE ht)

#print axioms blockWeight_at
#print axioms fixed_blocks
#print axioms fixed_zero_of_blocks

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
