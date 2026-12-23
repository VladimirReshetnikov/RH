import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIntegralProduct
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianIntegralResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLinear

/-! The kernel of a residue row is closed under right multiplication
by any integral matrix. The exchange of the column and coefficient
sums takes place before reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 185000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborColumnClosure

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalMatrixFiniteSums (scalarBody scalar_body_at subst_scalarData)
open SpreadNeighborIntegral (integral subst_integral)
open SpreadNeighborIntegralResidue (holds subst_holds total multiply)
open SpreadNeighborLinear (exchange contract contract_at summand_at)
open SpreadNeighborScalar (residue subst_residue)
open SpreadNeighborResidueMatrix (linear subst_linear entry body body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X Y D N j t : PTm n}

def rows : PTm 2 :=
  let z := sndT (var 1)
  residue (cell (fstT z) (fstT (var 1)) (var 0)) (sndT z)

theorem at_row (X D t j : PTm n) :
    Γ ⊢[PRAAx] inst2 rows j (pairT t (pairT X D)) ≐ residue (cell X t j) D := by
  ipra_eval [rows,subst_residue,subst_cell]

theorem product (hd : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] integral X N) (hy : Γ ⊢[PRAAx] integral Y N)
    (ht : Γ ⊢[PRAAx] lt t N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] holds (cell (rightMap X Y N N N) t j) D
      (linear rows N D (pairT t (pairT X D)) Y j) := by
  ipra_rw [right_map_cell _ _ _ _ _ _ _ ht hj] using [subst_holds]
  refine total scalarBody (body rows) N _ _ D hd ?_
  ipra_enter [ha] with [hd,hx,hy,ht,hj] using [subst_integral,subst_holds,subst_scalarData]
  ipra_rw [scalar_body_at,body_at,at_row] using [subst_holds]
  exact multiply hd (.andI (entry hx ht ha) (.eqRefl _)) (.andI (entry hy ha hj) (.eqRefl _))

theorem contracted (R : PTm 2) (z N X D t : PTm n) :
    Γ ⊢[PRAAx] inst2 (contract R rows) t (pairT N (pairT z (pairT X D))) ≐
      linear R N D z X t := by
  refine (contract_at _ _ _ _ _ _).eqTrans ?_
  apply sum_congr_bounded
  ipra_enter [ha]
  ipra_rw [summand_at,at_row,body_at]

def term (R : PTm 2) : PTm 2 :=
  let u := var 1
  let v := sndT u
  let w := sndT v
  let e := sndT w
  inst2 R (var 0) (fstT u) * linear rows (fstT v) (fstT w)
    (pairT (var 0) (pairT (fstT e) (fstT w))) (fstT (sndT e)) (sndT (sndT e))

def data (z N D X Y j : PTm n) := pairT z (pairT N (pairT D (pairT X (pairT Y j))))

ipra_subst data

theorem term_at (R : PTm 2) (z N D X Y j t : PTm n) :
    Γ ⊢[PRAAx] inst2 (term R) t (data z N D X Y j) ≐
      inst2 R t z * linear rows N D (pairT t (pairT X D)) Y j := by
  ipra_eval [term,data,subst_linear,subst_inst2]
  exact congrMul (congrInst2 R (.eqRefl _) (fst_pair _ _)) (.eqRefl _)

theorem exchange_at (R : PTm 2) (z N D X Y j : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (term R)) N (data z N D X Y j) ≐
      linear (contract R rows) N D (pairT N (pairT z (pairT X D))) Y j := by
  refine exchange _ _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [ha] using [subst_data,subst_linear]
  exact term_at _ _ _ _ _ _ _ _

theorem vanish (R : PTm 2) (z : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (hx : Γ ⊢[PRAAx] integral X N) (hy : Γ ⊢[PRAAx] integral Y N)
    (hj : Γ ⊢[PRAAx] lt j N)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      rem (linear R (Syn.shift N) (Syn.shift D) (Syn.shift z) (Syn.shift X) (var 0))
        (Syn.shift D) ≐ zero)) :
    Γ ⊢[PRAAx] rem (linear R N D z (rightMap X Y N N N) j) D ≐ zero := by
  have pos := Common.pos_of_one_le hd
  have e : Γ ⊢[PRAAx] ap2 (sumF zero) N zero ≐ zero := by
    apply sum_zero_of_bounded
    ipra_enter [hl]
    simp only [inst2,PTm.subst_zero]
    exact .eqRefl _
  refine .eqTrans ?_ ((congrAp2 remF (exchange_at R z N D X Y j) (.eqRefl D)).eqTrans ?_)
  · apply rem_sum_congr _ _ _ _ _ pos
    ipra_enter [ha] with [hd,hx,hy,hj] using [subst_integral,subst_rightMap,subst_data]
    ipra_rw [body_at,term_at]
    exact rem_mul_congr (Common.pos_of_one_le hd) (.eqRefl _) (product hd hx hy ha hj).andE₂
  · refine (rem_sum_congr _ zero _ zero _ pos ?_).eqTrans ((congrAp2 remF e (.eqRefl _)).eqTrans (rem_zero _))
    ipra_enter [ha] with [hd]
    ipra_rw [body_at,contracted]
    simp only [inst2,PTm.subst_zero]
    exact (rem_mul_congr (Common.pos_of_one_le hd)
      ((h.allOpen.wk.impE ha).eqTrans (rem_zero _).eqSymm) (.eqRefl _)).eqTrans
        (congrAp2 remF (zero_mul _) (.eqRefl _))

#print axioms vanish

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborColumnClosure
