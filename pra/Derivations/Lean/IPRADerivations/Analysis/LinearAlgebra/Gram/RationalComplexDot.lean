import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowEvaluation
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianCoordinates

/-! # Combining two rational dot products into a single complex sum

Each summand may have a different program as long as it computes the
product of the complex row entry and the embedded column entry. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalFunctionalPairing

open_ipra
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul)
open RationalAlgebra (multiply_congr)
open RationalGaussianEmbedding (embed)
open RationalGaussianRealPart (realBody imagBody real_product imag_product pair_sum)
open RationalMatrixAlgebra (matMul_cell_eq_sum)
open RationalRowEvaluation (dot subst_dot)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R S d G : PTm n}

def complexDot (R S d G : PTm n) := pairT (dot R d G) (dot S d G)

ipra_subst complexDot [subst_pairT,subst_dot]

theorem complexDot_sum (t : PTm 2) (x : PTm n)
    (terms : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift d) ⟶
      inst2 t (var 0) (Syn.shift x) ≐ qmul
        (pairT (cell (Syn.shift R) zero (var 0)) (cell (Syn.shift S) zero (var 0)))
        (embed (cell (Syn.shift G) (var 0) zero)))) :
    Γ ⊢[PRAAx] complexDot R S d G ≐ GaussianRationalFiniteSum.sum t d x := by
  have h : Γ ⊢[PRAAx] lt zero one := le_refl one
  refine (congrPairT (matMul_cell_eq_sum (realBody t) x h h ?_)
    (matMul_cell_eq_sum (imagBody t) x h h ?_)).eqTrans (pair_sum t d x).eqSymm
  · ipra_enter [hi]
    simp only [realBody,inst2,subst_fstT]
    exact (congrFst (terms.allOpen.wk.impE hi)).eqTrans
      ((real_product _ _).eqTrans (multiply_congr (fst_pair _ _) (.eqRefl _)))
  · ipra_enter [hi]
    simp only [imagBody,inst2,subst_sndT]
    exact (congrSnd (terms.allOpen.wk.impE hi)).eqTrans
      ((imag_product _ _).eqTrans (multiply_congr (snd_pair _ _) (.eqRefl _)))

#print axioms complexDot_sum

end LeanProofs.IPRA.Analysis.RationalFunctionalPairing
