import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketProjectionSlotRows

/-! Split a class into retained and omitted slots, keeping the actual squared Euclidean norm of each omitted row. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteSum (sum subst_sum sum_index_congr)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalBlockSums (blockBody block_body_at)
open GaussianRationalHorner (qadd)
open GaussianRationalSyntheticDivision (qadd_congr)
open SpreadCodedMatrixAlgebra (canonicalCells subst_canonicalCells)
open SpreadMatrixCompression (rowGram subst_rowGram)
open SpreadMatrixTrace (diagonal diagonal_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def tailData (D K R : PTm n) := pairT D (pairT K R)
ipra_subst tailData

def tailBody : PTm 2 :=
  let D := fstT (var 1)
  let K := fstT (sndT (var 1))
  let R := sndT (sndT (var 1))
  sum (offB (offB diagonal)) (monus K D) (pairT D (pairT (K*var 0) R))

theorem tail_at (D K R c : PTm n) :
    Γ ⊢[PRAAx] inst2 tailBody c (tailData D K R) ≐
      sum (offB (offB diagonal)) (monus K D) (pairT D (pairT (K*c) R)) := by
  ipra_eval [tailBody,tailData,monus,subst_sum,subst_ap2]

theorem head_at (Z D K C d c : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le D K)
    (v : Γ ⊢[PRAAx] canonicalCells Z (K*C) d) (hc : Γ ⊢[PRAAx] lt c C) :
    Γ ⊢[PRAAx] inst2 (blockBody diagonal) c (pairT D (rowGram (kept Z D K C d) (D*C) d)) ≐
      sum (offB diagonal) D (pairT (K*c) (rowGram Z (K*C) d)) := by
  refine (block_body_at _ _ _ _).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hd,h,v,hc] using [subst_kept,subst_rowGram,subst_canonicalCells]
  ipra_scope j sh Δ shifting [D,K,C,c]
  have x := lt_congr (congrAdd (mul_comm c' D') (.eqRefl j)) (mul_comm C' D')
    (Order.mul_add_lt_mul hc hj)
  have e := scatter_slot D' K' c' j hd hj
  refine (offset_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (offset_at _ _ _ _).eqSymm)
  simp only [diagonal_at]
  refine (kept_row _ _ _ _ _ _ hd h v x).eqTrans ?_
  ipra_rw [e] using [subst_cell]

theorem slot_split (Z D K C d c : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] le D K)
    (v : Γ ⊢[PRAAx] canonicalCells Z (K*C) d) (hc : Γ ⊢[PRAAx] lt c C) :
    let R := rowGram Z (K*C) d
    let S := rowGram (kept Z D K C d) (D*C) d
    Γ ⊢[PRAAx] qadd (inst2 (blockBody diagonal) c (pairT D S))
      (inst2 tailBody c (tailData D K R)) ≐ inst2 (blockBody diagonal) c (pairT K R) := by
  intro R S
  have b := sum_index_congr (offB diagonal) (eq_add_of_le h) (.eqRefl (pairT (K*c) R))
  exact (qadd_congr (head_at _ _ _ _ _ _ hd h v hc) (tail_at _ _ _ _)).eqTrans
    ((GaussianRationalMatrixFiniteSums.sum_split _ _ _ _).eqSymm.eqTrans
      (b.eqSymm.eqTrans (block_body_at _ _ _ _).eqSymm))

#print axioms tail_at
#print axioms head_at
#print axioms slot_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketProjection
