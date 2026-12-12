import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadRealTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectorTrace

/-! Flatten one diagonal entry of Y* P Y. The inner row index
varies first, in the same order as the two cleared projector
channels. The input Y itself need not be canonically encoded. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRealTrace

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum sum_multiply multiply_body_at)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalBlockSums (sum_blocks block_body_at)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRightMapComposition (right_map_assoc_at)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadProjectorTrace (entryAt subst_entryAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (P Y M j : PTm n) := pairT M (pairT j (pairT Y P))

def term (P Y M j u : PTm n) :=
  qmul (cell Y (quo u M) j) (qmul (point (cell Y (rem u M) j)) (entryAt P M u))

ipra_subst data
ipra_subst term

def body : PTm 2 :=
  let z := sndT (var 1)
  term (sndT (sndT z)) (fstT (sndT z)) (fstT (var 1)) (fstT z) (var 0)

theorem body_at (P Y M j u : PTm n) :
    Γ ⊢[PRAAx] inst2 body u (data P Y M j) ≐ term P Y M j u := by
  ipra_eval [body,data,subst_term]

private theorem inner (P Y M N j k : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (hj : Γ ⊢[PRAAx] lt j N) (hk : Γ ⊢[PRAAx] lt k M) :
    let B := rightMap (adjoint Y M N) P N M M
    Γ ⊢[PRAAx] sum (offB body) M (pairT (M*k) (data P Y M j)) ≐
      inst2 scalarBody k (scalarData B Y j j) := by
  intro B
  refine Prf.eqTrans ?_ ((scalar_body_at B Y j j k).eqTrans
    ((qmul_commutative _ _).eqTrans (qmul_congr (.eqRefl _) (right_map_cell _ _ _ _ _ _ _ hj hk)))).eqSymm
  refine Prf.eqTrans ?_ (sum_multiply _ _ _ _)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hj,hM] using [subst_data,subst_scalarData,subst_adjoint,subst_cell]
  have pos := BlockSum.qr_block (i := Syn.shift k) (Common.pos_of_one_le hM) hi
  refine (offset_at body _ _ _).eqTrans ((body_at _ _ _ _ _).eqTrans ?_)
  unfold term entryAt
  ipra_rw [mul_comm (Syn.shift M) (Syn.shift k),pos.andE₁,pos.andE₂] using [subst_cell,subst_qmul,subst_point]
  exact ((multiply_body_at _ _ _ _).eqTrans (qmul_congr (.eqRefl _)
    ((scalar_body_at _ _ _ _ _).eqTrans (qmul_congr (adjoint_at _ _ _ _ _ hi hj) (.eqRefl _))))).eqSymm

theorem flatten (P Y M N j : PTm n) (hM : Γ ⊢[PRAAx] le one M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] sum body (M*M) (data P Y M j) ≐
      cell (rightMap (adjoint Y M N) (rightMap P Y M M N) N M N) j j := by
  refine (sum_blocks body _ _ _).eqTrans (Prf.eqTrans ?_
    ((right_map_cell _ _ _ _ _ _ _ hj hj).eqSymm.eqTrans
      (right_map_assoc_at (adjoint Y M N) P Y N M M N j j hj hj)))
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [hM,hj] using [subst_data,subst_scalarData,subst_rightMap,subst_adjoint]
  exact (block_body_at body _ _ _).eqTrans (inner _ _ _ _ _ _ hM hj hk)

#print axioms flatten

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRealTrace
