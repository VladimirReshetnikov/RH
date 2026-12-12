import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborIdentity

/-! Closure of the signed integral matrices under multiplication.
In particular, two isometries into a common target give an integral
isometry between the two sources. -/

set_option autoImplicit false
set_option maxHeartbeats 340000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIntegralProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul qadd_canonical qmul_canonical)
open GaussianRationalSyntheticCoefficientValues (qadd_recode_left qadd_recode_right
  qmul_recode_left qmul_recode_right)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianTranslatedNonconstant (recode_eq)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalMatrixFiniteSums (scalar_body_at subst_scalarData)
open GaussianPolynomialDeterminantTerms (subst_cell)
open SourceCoefficientReductionSignedScalar (signed_zero signed_mul signed_add)
open SpreadNeighborIntegral (integer subst_integer integral subst_integral)
open SpreadNeighborNumerator (integer_of_signed)
open SpreadNeighborResidueMatrix (entry)
open SpreadNeighborLattice (isometry product relative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem add {a b : PTm n} (h : Γ ⊢[PRAAx] integer a) (g : Γ ⊢[PRAAx] integer b) :
    Γ ⊢[PRAAx] integer (qadd a b) := by
  have e := (qadd_congr h g).eqTrans (signed_add _ _ _ _)
  exact integer_of_signed ((recode_eq _ (qadd_canonical _ _)).eqTrans
    (((qadd_recode_left _ _).eqTrans (qadd_recode_right _ _)).eqSymm.eqTrans e))

theorem multiply {a b : PTm n} (h : Γ ⊢[PRAAx] integer a) (g : Γ ⊢[PRAAx] integer b) :
    Γ ⊢[PRAAx] integer (qmul a b) := by
  have e := (qmul_congr h g).eqTrans (signed_mul _ _ _ _)
  exact integer_of_signed ((recode_eq _ (qmul_canonical _ _)).eqTrans
    (((qmul_recode_left _ _).eqTrans (qmul_recode_right _ _)).eqSymm.eqTrans e))

theorem total (A : PTm 2) (N x : PTm n) (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
    integer (inst2 A (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] integer (sum A N x) := by
  ipra_induct_upto N (trivial) using [subst_integer,subst_sum]
  · ipra_rw [GaussianRationalFiniteSum.sum_zero] using [subst_integer]
    exact integer_of_signed ((GaussianTranslatedNonconstant.recode_congr signed_zero.eqSymm).eqTrans
      (recode_eq _ (SourceCoefficientReductionSignedScalar.signed_canonical _ _)))
  · ipra_step [ih,hj] using [subst_integer,subst_sum]
    ipra_rw [GaussianRationalFiniteSum.sum_succ] using [subst_integer]
    exact add ih (h.allOpen.wk2.impE hj)

variable {A B N M X Y t u v : PTm n} {T : PTm 2}

theorem matrix (h : Γ ⊢[PRAAx] integral A N) (g : Γ ⊢[PRAAx] integral B N) :
    Γ ⊢[PRAAx] integral (rightMap A B N N N) N := by
  ipra_enter [hi,hj] with [h,g] using [subst_integer,subst_rightMap,subst_integral,subst_cell]
  ipra_rw [right_map_cell _ _ _ _ _ _ _ hi hj] using [subst_integer]
  apply total
  ipra_enter [hk] with [h,g,hi,hj] using [subst_integral,subst_integer,subst_scalarData]
  ipra_rw [scalar_body_at] using [subst_integer]
  exact multiply (entry h hi hk) (entry g hk hj)

theorem through (h : Γ ⊢[PRAAx] isometry T M N t v A B) (g : Γ ⊢[PRAAx] isometry T M N u v X Y) :
    Γ ⊢[PRAAx] isometry T M N t u (rightMap Y A N N N) (rightMap B X N N N) := by
  ipra_obtain ⟨a,b,c,d⟩ := h
  ipra_obtain ⟨r,s,p,q⟩ := g
  exact .andI (matrix s a) (.andI (matrix b r)
    (.andI (.andI (product c.andE₁ p.andE₂) (product p.andE₁ c.andE₂)) (relative p.andE₂ d q)))

#print axioms through

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIntegralProduct
