import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadGramSquares
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPositiveType

/-! Column-major expansion of a square matrix trace pairing.
Index t reads the row t mod L and the column t div L. -/

set_option autoImplicit false
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPairingFlat

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalFiniteSum (sum)
open GaussianRationalBlockSums (sum_blocks block_body_at)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (right_map_cell subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at)
open SpreadMatrixTrace (diagonal_at)
open SpreadProjectionPairing (pairing)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slot (A L t : PTm n) := cell A (rem t L) (quo t L)

def data (A B L : PTm n) := pairT L (pairT A B)

def body : PTm 2 :=
  let L := fstT (var 1)
  let v := sndT (var 1)
  qmul (point (slot (fstT v) L (var 0))) (slot (sndT v) L (var 0))

ipra_subst slot
ipra_subst data

theorem body_at (A B L t : PTm n) :
    Γ ⊢[PRAAx] inst2 body t (data A B L) ≐ qmul (point (slot A L t)) (slot B L t) := by
  change Γ ⊢[PRAAx] Syn.subst ![t,data A B L] body ≐ _
  simp only [body,data,subst_qmul,subst_point,subst_slot,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair _ _,snd_pair _ _,fst_pair _ _,snd_pair _ _] using [subst_qmul,subst_point,subst_slot]

theorem block_at (A B L j : PTm n) (hL : Γ ⊢[PRAAx] le one L) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] sum (offB body) L (pairT (L*j) (data A B L)) ≐
      cell (GaussianRationalRightMapRank.rightMap (adjoint A L L) B L L L) j j := by
  refine Prf.eqTrans ?_ (right_map_cell (adjoint A L L) B L L L j j hj hj).eqSymm
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hi] with [hL,hj] using [subst_data,subst_adjoint,subst_scalarData]
  have qr := BlockSum.qr_block (i := Syn.shift j) (Common.pos_of_one_le hL) hi
  refine (offset_at body _ _ _).eqTrans ((body_at _ _ _ _).eqTrans ?_)
  unfold slot
  ipra_rw [mul_comm (Syn.shift L) (Syn.shift j),qr.andE₁,qr.andE₂] using [subst_cell,subst_point]
  exact (qmul_congr (adjoint_at _ _ _ _ _ hi hj).eqSymm (.eqRefl _)).eqTrans
    (scalar_body_at _ _ _ _ _).eqSymm

theorem expand (A B L : PTm n) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] sum body (L*L) (data A B L) ≐ pairing A B L L := by
  refine (sum_blocks body L L _).eqTrans ?_
  unfold pairing SpreadMatrixTrace.tr
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hL] using [subst_data,subst_rightMap,subst_adjoint]
  rw [diagonal_at]
  exact (block_body_at body _ _ _).eqTrans (block_at _ _ _ _ hL hj)

#print axioms expand

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPairingFlat
