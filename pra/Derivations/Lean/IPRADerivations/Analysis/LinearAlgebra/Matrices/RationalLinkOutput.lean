import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLinkCharges
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalPositivePartBound
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFiberOutput

/-! # Bounds for one output from its individual matrix pieces

On the diagonal the zero piece is ineligible. For the mixed sum
it suffices to bound the signed pairing, before taking its positive part.
Both estimates charge inputs by the piece of their second factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers)
open LeanProofs.IPRA.Combinatorics.WeightedTests
open RationalClearedSums
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_associative)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply subst_natCode)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalMetricTraceInequalities (hsNormSq subst_hsNormSq)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalFiniteSum (denominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X B out link W : PTm 2}
variable {H s K x i j r C N a l y c g M u : PTm n}

theorem eligible_term (h : Γ ⊢[PRAAx] neg (j ≐ zero) ⟶ rationalLE
    (multiply (natCode r) (hsNormSq H H (inst2 X j (pairT i x)) s s)) (natCode C)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode r)
      (inst2 (eligibleRow X) j (pairT (pairT H H) (pairT s (pairT i x))))) (natCode C) := by
  refine rationalLE_congr (multiply_congr (.eqRefl _) (eligibleRow_at _ _ _ _ _ _).eqSymm)
    (.eqRefl _) ?_
  unfold eligibleSquare
  refine rationalLE_congr (multiply_associative _ _ _) (.eqRefl _) ?_
  refine rationalLE_congr (multiply_congr (natCode_multiply _ _).eqSymm (.eqRefl _)) (.eqRefl _) ?_
  ipra_rcases eq_or_ne j zero as e | ne with [h]
  · have z := monus_eq_zero_of_eq (eqb_of_eq e)
    have eq := (congrMul (.eqRefl r) z).eqTrans (mul_zero _)
    exact rationalLE_congr (multiply_congr (natCode_congr eq.eqSymm) (.eqRefl _))
      (.eqRefl _) (zero_weight_le _ _)
  have o := Common.monus_one_of_zero (eqb_of_ne ne)
  have eq := (congrMul (.eqRefl r) o).eqTrans ((mul_comm r one).eqTrans (one_mul _))
  exact rationalLE_congr (multiply_congr (natCode_congr eq.eqSymm) (.eqRefl _))
    (.eqRefl _) (h.impE ne)

theorem mixed_term (h : Γ ⊢[PRAAx] rationalLE (multiply (natCode r)
    (crossValue H H (inst2 B i u) (inst2 X j (pairT i x)) s j)) (natCode C)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode r)
      (inst2 (crossError B X) j (pairT i (errorData H H s u x)))) (natCode C) :=
  rationalLE_congr (multiply_congr (.eqRefl _) (cross_error_at _ _ _ _ _ _ _ _ _).eqSymm)
    (.eqRefl _) (positive_part_le h)

def squareBounds (out link W X : PTm 2) (N K i a l y r H s x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶ neg (var 0 ≐ zero) ⟶
    rationalLE (multiply (natCode (Syn.shift r))
      (hsNormSq (Syn.shift H) (Syn.shift H) (inst2 X (var 0) (pairT (Syn.shift i) (Syn.shift x)))
        (Syn.shift s) (Syn.shift s)))
      (natCode (splitMass out link W (Syn.shift N) (Syn.shift i) (var 0)
        (Syn.shift a) (Syn.shift l) (Syn.shift y))))

def signedBounds (out link W B X : PTm 2) (N K i a l y r H s u x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    rationalLE (multiply (natCode (Syn.shift r))
      (crossValue (Syn.shift H) (Syn.shift H) (inst2 B (Syn.shift i) (Syn.shift u))
        (inst2 X (var 0) (pairT (Syn.shift i) (Syn.shift x))) (Syn.shift s) (var 0)))
      (natCode (splitMass out link W (Syn.shift N) (Syn.shift i) (var 0)
        (Syn.shift a) (Syn.shift l) (Syn.shift y))))

ipra_subst squareBounds [Syn.subst_shift,Syn.shift_subst]
ipra_subst signedBounds [Syn.subst_shift,Syn.shift_subst]

private theorem eligible_terms (h : Γ ⊢[PRAAx] squareBounds out link W X N K i a l y r H s x) :
    Γ ⊢[PRAAx] termBounds out link W (eligibleRow X) N K i a l y r
      (pairT (pairT H H) (pairT s (pairT i x))) := by
  unfold termBounds
  ipra_enter [hj] using [subst_rationalLE,subst_multiply,subst_natCode,subst_pairT,subst_splitMass,subst_inst2]
  exact eligible_term (h.allOpen.wk.impE hj)

private theorem signed_terms (h : Γ ⊢[PRAAx] signedBounds out link W B X N K i a l y r H s u x) :
    Γ ⊢[PRAAx] termBounds out link W (crossError B X) N K i a l y r (pairT i (errorData H H s u x)) := by
  unfold termBounds
  ipra_enter [hj] using [subst_rationalLE,subst_multiply,subst_natCode,subst_pairT,subst_splitMass,
    subst_inst2,subst_errorData]
  exact mixed_term (h.allOpen.wk.impE hj)

theorem diagonal_output (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (hi : Γ ⊢[PRAAx] lt i M) (cover : Γ ⊢[PRAAx] covers link N K l) :
    let Z := diagonalBody X
    let v := pieceData H s K x
    let d := g * (c * denominator Z M v)
    (Γ ⊢[PRAAx] squareBounds out link W X N K i a l y d H s x) →
    (Γ ⊢[PRAAx] le (g * (c * inst2 (weights Z) i (params Z M v))) (Fibers.mass out W N i a y)) := by
  intro Z v d h
  have clear := cleared Z M v (diagonal_nonnegative X M K x hs hp)
  refine output_le (clears_at clear hi) (diagonal_at _ _ _ _ _ _) cover ?_
  exact eligible_terms h

theorem mixed_output (hi : Γ ⊢[PRAAx] lt i M) (cover : Γ ⊢[PRAAx] covers link N K l) :
    let Z := errorBody (crossError B X)
    let v := errorData H H s u x
    let d := g * (c * denominator Z M (pairT K v))
    (Γ ⊢[PRAAx] signedBounds out link W B X N K i a l y d H s u x) →
    (Γ ⊢[PRAAx] le (g * (c * inst2 (weights Z) i (params Z M (pairT K v)))) (Fibers.mass out W N i a y)) := by
  intro Z v d h
  have clear := cleared (Γ := Γ) Z M (pairT K v) (error_nonnegative B X H s M K u x)
  refine output_le (clears_at clear hi) (error_at _ _ _ _) cover ?_
  exact signed_terms h

#print axioms eligible_term
#print axioms mixed_term
#print axioms diagonal_output
#print axioms mixed_output

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
