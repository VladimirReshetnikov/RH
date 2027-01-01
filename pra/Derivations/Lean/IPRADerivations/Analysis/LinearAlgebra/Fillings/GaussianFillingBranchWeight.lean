import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFinalBlocks
import IPRADerivations.Analysis.Polynomials.Evaluation.GaussianKroneckerMonomial

/-! # The character of the last diagonal entries

Each slot with an extra box contributes its last diagonal entry.
The character respects conjugation and squared absolute values. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open GaussianRationalConjugation (point point_congr point_one)
open GaussianRationalConjugationFiniteOperations (point_product point_body_at)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qone subst_qone qone_canonical qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open TerminalFillingProductAction (height subst_height)
open TerminalNullFrame.MonomialValue (paired_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def weightBody : PTm 2 :=
  let k := var 0
  let x := sndT (var 1)
  below (height (entry (fstT (var 1)) k)) (height (entry (fstT x) k)) (entry (sndT x) k) qone

def blockWeight (A D S d : PTm n) := qprod weightBody d (pairT A (pairT D S))

ipra_subst blockWeight

theorem weight_at (A D S k : PTm n) :
    Γ ⊢[PRAAx] inst2 weightBody k (pairT A (pairT D S)) ≐
      below (height (entry A k)) (height (entry D k)) (entry S k) qone := by
  ipra_eval [weightBody,subst_below,subst_entry,subst_height,subst_qone]

private theorem weight_conj (h H s : PTm n) :
    Γ ⊢[PRAAx] below h H (point s) qone ≐ point (below h H s qone) := by
  ipra_cases lt_or_le h H as [drop,keep]
  · exact (of_lt _ _ drop).eqTrans (point_congr (of_lt _ _ drop)).eqSymm
  · exact (of_le _ _ keep).eqTrans ((point_congr (of_le _ _ keep)).eqTrans point_one).eqSymm

private theorem weight_square (h H s : PTm n) :
    let t := below h H s qone
    Γ ⊢[PRAAx] below h H (qmul (point s) s) qone ≐ qmul (point t) t := by
  dsimp only
  ipra_cases lt_or_le h H as [drop,keep]
  · exact (of_lt _ _ drop).eqTrans (qmul_congr (point_congr (of_lt _ _ drop)) (of_lt _ _ drop)).eqSymm
  · exact ipra_chain [of_le _ _ keep,← qmul_one_right _ qone_canonical,
      ← qmul_congr ((point_congr (of_le _ _ keep)).eqTrans point_one) (of_le _ _ keep)]

theorem blockWeight_adjoint (A D S d : PTm n) :
    Γ ⊢[PRAAx] blockWeight A D (conjugates S d) d ≐ point (blockWeight A D S d) := by
  refine Prf.eqTrans ?_ (point_product _ _ _).eqSymm
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] using [subst_conjugates]
  ipra_scope k sh Δ shifting [S]
  rw [point_body_at]
  refine ipra_chain [weight_at _ _ _ _,?_,← point_congr (weight_at _ _ _ _)]
  ipra_rw [conjugates_at S' hk] using [subst_below]
  exact weight_conj _ _ _

theorem blockWeight_gram (A D S d : PTm n) :
    let t := blockWeight A D S d
    Γ ⊢[PRAAx] blockWeight A D (squares S d) d ≐ qmul (point t) t := by
  refine Prf.eqTrans ?_ (qmul_congr (point_product _ _ _) (.eqRefl _)).eqSymm
  refine paired_product _ _ _ _ _ _ _ ?_
  ipra_enter [hk] using [subst_squares]
  ipra_scope k sh Δ shifting [S]
  rw [point_body_at]
  refine ipra_chain [weight_at _ _ _ _,?_,← qmul_congr (point_congr (weight_at _ _ _ _)) (weight_at _ _ _ _)]
  ipra_rw [squares_at S' hk] using [subst_below]
  exact weight_square _ _ _

#print axioms subst_blockWeight
#print axioms weight_at
#print axioms blockWeight_adjoint
#print axioms blockWeight_gram

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
