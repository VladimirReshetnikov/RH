import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIntegralProduct
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianIntegralResidue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceTable

/-! Lift the trace agreement on pairs of basis vectors to the
product X* T. Its row t is exactly the residue functional on the
t-th column of the forward matrix X. -/

set_option autoImplicit false
set_option maxHeartbeats 190000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceProducts

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qadd_congr qzero_add)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open GaussianTranslatedNonconstant (recode)
open GaussianRationalConjugation (point point_add point_zero point_canonical point_embed point_congr)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalMatrixFiniteSums (scalarBody scalar_body_at subst_scalarData)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadNeighborIntegral (integral subst_integral integer column)
open SpreadNeighborIntegralBasis (Basis shape data subst_data traceRow)
open SpreadNeighborTraceTable (gram trace)
open SpreadNeighborResidueMatrix (linear entry body body_at)
open SpreadNeighborIntegralResidue (holds subst_holds total multiply)
open SpreadNeighborScalar (residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def row (B : Basis) (T N D i f y j : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    holds (cell (Syn.shift T) (var 0) (Syn.shift j)) (Syn.shift D)
      (inst2 (gram B) (var 0) (data (Syn.shift i) (Syn.shift f) (Syn.shift j) (Syn.shift y))))

def agrees (B : Basis) (T N D i f y : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    row B (Syn.shift T) (Syn.shift N) (Syn.shift D) (Syn.shift i) (Syn.shift f)
      (Syn.shift y) (var 0))

ipra_subst row [Syn.subst_shift,Syn.shift_subst,subst_holds,subst_cell,subst_data]
ipra_subst agrees [Syn.subst_shift,Syn.shift_subst,subst_row]

variable {B : Basis} {T N D i f y X j a t : PTm n}

theorem basis_pair (h : Γ ⊢[PRAAx] agrees B T N D i f y)
    (hj : Γ ⊢[PRAAx] lt j N) (ha : Γ ⊢[PRAAx] lt a N) :
    Γ ⊢[PRAAx] holds (cell T a j) D (inst2 (gram B) a (data i f j y)) := by
  have l : Γ ⊢[PRAAx] row B T N D i f y j := by ipra_elim h at j with [hj] using [subst_row]
  ipra_elim l at a with [ha] using [subst_holds,subst_cell,subst_data]

theorem real {q : PTm n} (h : Γ ⊢[PRAAx] integer q) : Γ ⊢[PRAAx] point q ≐ recode q := by
  have e : Γ ⊢[PRAAx] point (recode q) ≐ point q :=
    (point_add _ _).eqTrans ((qadd_congr point_zero (.eqRefl _)).eqTrans
      (qzero_add _ (point_canonical q)))
  exact e.eqSymm.eqTrans ((point_congr h).eqTrans ((point_embed _).eqTrans h.eqSymm))

theorem evaluate (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] agrees B T N D i f y) (g : Γ ⊢[PRAAx] integral X N)
    (ht : Γ ⊢[PRAAx] lt t N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] holds (cell (rightMap (adjoint X N N) T N N N) t j) D
      (linear (gram B) N D (data i f j y) X t) := by
  ipra_rw [right_map_cell _ _ _ _ _ _ _ ht hj] using [subst_holds]
  refine total scalarBody (body (gram B)) N _ (pairT (data i f j y) (pairT D (pairT X t))) D hd ?_
  ipra_enter [ha] with [hd,h,g,ht,hj] using [subst_agrees,subst_integral,subst_holds,subst_data,
    subst_scalarData,subst_adjoint]
  have u := entry g ha ht
  ipra_rw [scalar_body_at,body_at,adjoint_at _ _ _ _ _ ha ht,qmul_commutative,real u,
    qmul_recode_right] using [subst_holds]
  exact multiply hd (basis_pair h hj ha) (.andI u (.eqRefl _))

theorem column_trace (hd : Γ ⊢[PRAAx] le one D) (hb : Γ ⊢[PRAAx] shape B N D y)
    (h : Γ ⊢[PRAAx] agrees B T N D i f y) (g : Γ ⊢[PRAAx] integral X N)
    (ht : Γ ⊢[PRAAx] lt t N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] holds (cell (rightMap (adjoint X N N) T N N N) t j) D
      (inst2 (traceRow B) j (data i f (column X y t) y)) := by
  ipra_rw [trace _ _ _ _ _ _ _ _ _ hb] using [subst_holds]
  exact evaluate hd h g ht hj

#print axioms column_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborTraceProducts
