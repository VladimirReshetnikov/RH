import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrefixTwoSided
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnRadical

/-! # Two-sided radical sums when the product fixes the first block

The lower diagonal block can be arbitrary. The relevant companion
polynomial is X − 1, of degree one over every base field. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Algebra.FiniteFields (companionMatrix linear_one)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded hiding size
open LeanProofs.IPRA.Analysis
open RationalFiniteSum (sum)
open RationalProjectedEnergy (cosetIndex cosetData)
open RationalSignedPairing (moved)
open RationalGaussianEmbedding (scalarZero)
open PackedRectangle (size unit triangular subst_triangular)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N b T Z i j z : PTm n} {D W : PTm 2}

theorem fixed_prefix_two_sided (hf : Γ ⊢[PRAAx] field p N)
    (hl : Γ ⊢[PRAAx] le one b) (hb : Γ ⊢[PRAAx] lt b N)
    (ht : Γ ⊢[PRAAx] lt T (size p (monus N b) (monus N b)))
    (hi : Γ ⊢[PRAAx] lt i (Tuple.total p N one))
    (hj : Γ ⊢[PRAAx] lt j (Tuple.total p N one))
    (a : Γ ⊢[PRAAx] tupleWord p N
      (inst2 (Tuple.permutation false) i (pairT j (Tuple.args p N one))) ≐
        triangular p N b (monus N b) (unit p b) Z T)
    (v : Γ ⊢[PRAAx] components D W p N z) :
    let idx := cosetIndex radicalTupleAt (Tuple.permutation false)
    let x := cosetData i j (radicalData p N b) (Tuple.args p N one)
    Γ ⊢[PRAAx] sum (moved idx (tuplePacket D W)) (size p b (monus N b))
      (pairT x (tupleData p N z)) ≐ scalarZero := by
  have hp := radical_prime hf
  have e := blockCode_copies (Γ := Γ) (companionMatrix p one (monus p one))
    T Z hf.andE₁ (le_refl one) (le_of_lt hb)
  ipra_rw [one_mul N,one_mul b,linear_copies b hp] at e using [subst_blockCode,subst_triangular]
  exact prefix_two_sided_at (one_mul N).eqSymm (one_mul b).eqSymm (linear_one hp)
    (linear_nonzero hf.andE₁) hl hb ht hi hj (a.eqTrans e.eqSymm) v

#print axioms fixed_prefix_two_sided

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
