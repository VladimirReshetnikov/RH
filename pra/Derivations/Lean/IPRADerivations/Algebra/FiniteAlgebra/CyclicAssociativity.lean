import IPRADerivations.Algebra.FiniteAlgebra.CyclicConvolution
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalWeightedExchange
import IPRADerivations.Core.BindTactic
import IPRADerivations.Core.RewriteTactics

/-! # Associativity and rotation of rational cyclic products

At output c the two orders of convolution have the same weighted
entries Xᵢ Yⱼ Z_{c−i−j}. Interchanging the finite sums gives equality
of packed vectors, including for unreduced input coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr packed_vectors_eq_of_entries)
open LeanProofs.IPRA.AnalyticNumberTheory.ShiftedDivisors (modSub subst_modSub modSub_lt modSub_rotate)
open LeanProofs.IPRA.Analysis
open GaussianRationalFubini (row_entry)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalFiniteFubini (row)
open RationalFiniteSum (sum_well_formed)
open RationalNormalForm (normalize_fixed_point wellFormed subst_wellFormed)
open RationalWeightedExchange (sameColumn)
open private vectorBody from IPRADerivations.Algebra.FiniteAlgebra.RationalProducts
open private multiply_left_swap from IPRADerivations.Algebra.FiniteAlgebra.RationalProductLinearity
open private cyclicConvRationalBody cyclicConvRationalBody_at from
  IPRADerivations.Algebra.FiniteAlgebra.CyclicConvolution

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def convArgs (m c X Y : PTm n) := pairT m (pairT c (pairT X Y))
private def convWeight : PTm 2 := entry (var 1) (var 0)

private theorem convWeight_at (i X : PTm n) :
    Γ ⊢[PRAAx] inst2 convWeight i X ≐ entry X i := by
  ipra_eval [convWeight,subst_entry]

private def convGrid : PTm 3 :=
  let d : PTm 3 := var 2
  let m := fstT d
  let c := fstT (sndT d)
  let Y := fstT (sndT (sndT d))
  let Z := sndT (sndT (sndT d))
  multiply (entry Y (var 1)) (entry Z (modSub m (modSub m c (var 0)) (var 1)))

private theorem convGrid_at (m c Y Z i j : PTm n) :
    Γ ⊢[PRAAx] inst3 convGrid i j (convArgs m c Y Z) ≐
      multiply (entry Y j) (entry Z (modSub m (modSub m c i) j)) := by
  ipra_eval [convGrid,convArgs,subst_multiply,subst_entry,subst_modSub]

private theorem convGrid_row (m c Y Z i : PTm n) :
    Γ ⊢[PRAAx] row convGrid i m (convArgs m c Y Z) ≐ cyclicConvRational m (modSub m c i) Y Z := by
  refine RationalKernel.sum_eq _ _ _ _ _ ?_
  ipra_bind j _hj shifting [m,c,Y,Z,i] using [convArgs,subst_pairT,subst_modSub]
  rw [← GaussianRationalFubini.row_body_at]
  exact ipra_chain [row_entry convGrid i' j (convArgs m' c' Y' Z'),
    convGrid_at m' c' Y' Z' i' j,
    ← cyclicConvRationalBody_at m' (modSub m' c' i') Y' Z' j]

private theorem convGrid_rows (m c X Y Z : PTm n) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 cyclicConvRationalBody (var 0)
        (Syn.shift (convArgs m c X (rationalProduct (cyclicTensor m) m Y Z))) ≐
      multiply (inst2 convWeight (var 0) (Syn.shift X))
        (row convGrid (var 0) (Syn.shift m) (Syn.shift (convArgs m c Y Z)))) := by
  ipra_bind i hi shifting [m,c,X,Y,Z] using [convArgs,subst_pairT,subst_rationalProduct,subst_cyclicTensor]
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ i) hi)
  have read := cyclic_product_at_conv m' Y' Z' _ (modSub_lt pos c' i)
  exact ipra_chain [cyclicConvRationalBody_at m' c' X' (rationalProduct (cyclicTensor m') m' Y' Z') i,
    multiply_congr (convWeight_at i X').eqSymm (read.eqTrans (convGrid_row m' c' Y' Z' i).eqSymm)]

private theorem sub_swap {m : PTm n} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (c i j : PTm n) :
    Γ ⊢[PRAAx] modSub m (modSub m c i) j ≐ modSub m (modSub m c j) i := by
  refine ipra_chain [← modSub_rotate hm c i j, ?_, modSub_rotate hm c j i]
  ipra_congr_app modSub [.eqRefl m,.eqRefl c,rem_of_eq (Γ := Γ) (M := m) (add_comm i j)] using [subst_modSub]

private theorem convGrid_cells (m c X Y Z : PTm n) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      sameColumn convGrid convGrid convWeight convWeight (Syn.shift m)
        (Syn.shift (convArgs m c Y Z)) (Syn.shift (convArgs m c X Z))
        (Syn.shift X) (Syn.shift Y) (var 0)) := by
  unfold sameColumn
  ipra_bind j _hj, i hi shifting [m,c,X,Y,Z] using
    [convArgs,subst_pairT,subst_multiply,subst_inst2,subst_inst3]
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ i) hi)
  have idx := entry_congr (.eqRefl Z') (sub_swap pos c' i j)
  exact ipra_chain [
    multiply_congr (convWeight_at i X') (convGrid_at m' c' Y' Z' i j),
    multiply_left_swap (entry X' i) (entry Y' j) _,
    multiply_congr (.eqRefl _) (multiply_congr (.eqRefl _) idx),
    ← multiply_congr (convWeight_at j Y') (convGrid_at m' c' X' Z' j i)]

/-- Left multiplications commute, even on arbitrary packed input codes. -/
theorem cyclic_product_left_comm (m X Y Z : PTm n) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor m) m X (rationalProduct (cyclicTensor m) m Y Z) ≐
      rationalProduct (cyclicTensor m) m Y (rationalProduct (cyclicTensor m) m X Z) := by
  refine packed_vectors_eq_of_entries m _ _ ⟨vectorBody, _, rfl⟩ ⟨vectorBody, _, rfl⟩ ?_
  ipra_bind c hc shifting [m,X,Y,Z] using [subst_rationalProduct,subst_cyclicTensor]
  refine ipra_chain [cyclic_product_at_conv m' X' _ c hc, ?_, ← cyclic_product_at_conv m' Y' _ c hc]
  exact RationalWeightedExchange.exchange convGrid convGrid convWeight convWeight
    cyclicConvRationalBody cyclicConvRationalBody m' m'
    (convArgs m' c Y' Z') (convArgs m' c X' Z') X' Y' _ _
    (convGrid_rows m' c X' Y' Z') (convGrid_rows m' c Y' X' Z') (convGrid_cells m' c X' Y' Z')

theorem cyclic_product_assoc (m X Y Z : PTm n) :
    Γ ⊢[PRAAx] rationalProduct (cyclicTensor m) m (rationalProduct (cyclicTensor m) m X Y) Z ≐
      rationalProduct (cyclicTensor m) m X (rationalProduct (cyclicTensor m) m Y Z) := by
  refine ipra_chain [cyclic_product_comm m _ Z, cyclic_product_left_comm m Z X Y, ?_]
  ipra_congr_app rationalProduct [.eqRefl (cyclicTensor m),.eqRefl m,.eqRefl X,
    cyclic_product_comm (Γ := Γ) m Z Y] using [subst_rationalProduct]

/-- Moving a rotation through the left factor gives the original product
coordinate exactly because every rational product entry is normalized. -/
theorem cyclic_product_rotation (m k X Y j : PTm n) (hk : Γ ⊢[PRAAx] lt k m)
    (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry (rationalProduct (cyclicTensor m) m X
      (rationalProduct (cyclicTensor m) m (rationalBasis m k) Y)) (rem (k+j) m) ≐
      entry (rationalProduct (cyclicTensor m) m X Y) j := by
  let P := rationalProduct (cyclicTensor m) m X Y
  have wf : Γ ⊢[PRAAx] wellFormed (entry P j) := by
    unfold P
    ipra_rw [cyclic_product_at_conv m X Y j hj] using [subst_wellFormed]
    exact sum_well_formed _ _ _
  exact ipra_chain [entry_congr (cyclic_product_left_comm m X (rationalBasis m k) Y) (.eqRefl _),
    cyclic_basis_rotation m k P j hk hj, normalize_fixed_point _ wf]

#print axioms cyclic_product_left_comm
#print axioms cyclic_product_assoc
#print axioms cyclic_product_rotation

end LeanProofs.IPRA.Algebra.FiniteAlgebra
