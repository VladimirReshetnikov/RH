import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPhaseRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPhaseDyadicExchange

/-! # Compute a phase sum with a separate grid at each output

The scalar weights, base matrices and frequencies determine the
unscreened program. The change of variables is only used to prove
that the omitted terms sum to zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic.Dyadic

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalGreedySubspaceSelection (matSum)
open RationalMatrixAlgebra (matEq)
open RationalMatrixFamilies

structure Table where
  dimension : PTm 2
  exponent : PTm 2
  weight : PTm 2
  metric : PTm 2
  left : PTm 2
  right : PTm 2
  first : PTm 2
  second : PTm 2

namespace Table

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {S : Table} {A C M p q T : PTm 2} {I m z : PTm n}

def raw (S : Table) (M : PTm 2) :=
  let h := half S.exponent
  weightedSamples (length (var 1) S.exponent) S.dimension h M S.weight S.metric
    (character S.left S.dimension h M S.first) (character S.right S.dimension h M S.second)

def test (S : Table) (A C p q T : PTm 2) (I m z : PTm n) :=
  exchanges A C S.weight p q S.exponent S.first S.second S.metric S.left S.right T
    I (inst2 (length (var 1) S.exponent) zero z) (inst2 S.dimension zero z) m z

ipra_subst test [subst_exchanges,subst_inst2]

theorem cancel (hm : Γ ⊢[PRAAx] inst2 M zero z ≐ m)
    (width : Γ ⊢[PRAAx] widths M I z m)
    (law : Γ ⊢[PRAAx] S.test A C p q T I m z) :
    Γ ⊢[PRAAx] matEq (matSum (omitAt A C M (S.raw M)) I z m) (zeroMat m m) m m := by
  refine cancel_omitted (.eqRefl _) hm (.eqRefl _) width ?_ law
  refine weighted_rows _ _ _ _ _ (.eqRefl _) (.eqRefl _) ?_ hm
  rw [half_at]
  exact .eqRefl _

#print axioms cancel

end Table
end LeanProofs.IPRA.Analysis.RationalNegacyclic.Dyadic
