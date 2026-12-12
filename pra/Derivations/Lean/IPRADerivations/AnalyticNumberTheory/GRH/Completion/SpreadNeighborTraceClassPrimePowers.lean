import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassPeriodProduct

/-! Read a list P of prime bases and the exponents E one below
the actual exponents. Its entries satisfy the prime-power product
recurrence. This is a statement about the computed table, separate
from the number-field interpretation of its entries. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (qmul subst_qmul qadd subst_qadd qzero subst_qzero)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr qmul_zero_left)
open GaussianRationalConjugation (point point_congr point_embed)
open SourceCoefficientReductionSignedScalar (signed signed_zero signed_congr signed_congr_parts
  signed_mul signed_add signed_canonical subst_signed)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open SpreadOrthogonalProjector (adjoint subst_adjoint adjoint_at gram subst_gram)
open SpreadMatrixTrace (same subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b m p i j k t : PTm n}

open GaussianRationalFiniteProduct (qprod subst_qprod product_zero product_succ)
open GaussianRationalSyntheticDivision (qone)

def ramanujanFactor (p e i j : PTm n) :=
  let N := pw p (succ e)
  let t := pw p e
  signed (N*eqb (rem i N) (rem j N)) (t*eqb (rem i t) (rem j t))

ipra_subst ramanujanFactor [pw,subst_signed]

variable (P E : PTm 2)

def baseInput := pred P
def scaleInput := pred (pw P E)

def ramanujan (k x i j : PTm n) :=
  coefficients (baseInput P) (scaleInput P E) k x i j

ipra_subst ramanujan [subst_coefficients]

theorem power_factor (k x i j : PTm n) (hp : Γ ⊢[PRAAx] le two (inst2 P k x)) :
    Γ ⊢[PRAAx] inst2 (factorBody (baseInput P) (scaleInput P E)) k (pairT x (pairT i j)) ≐
      ramanujanFactor (inst2 P k x) (inst2 E k x) i j := by
  have h := Common.pos_of_two_le hp
  have u : inst2 (baseInput P) k x = pred (inst2 P k x) := by simp [baseInput,inst2]
  have v : inst2 (scaleInput P E) k x = pred (pw (inst2 P k x) (inst2 E k x)) := by
    simp [scaleInput,inst2,pw]
  refine (factor_at _ _ _ _ _ _).eqTrans ?_
  rw [u,v]
  ipra_rw [← h,← Common.pos_pw h (inst2 E k x)] using [subst_weight]
  unfold weight ramanujanFactor
  dsimp only
  ipra_rw [pw_succ,mul_comm (inst2 P k x) (pw (inst2 P k x) (inst2 E k x))] using [subst_signed]

theorem ramanujan_zero (x i j : PTm n) : Γ ⊢[PRAAx] ramanujan P E zero x i j ≐ qone :=
  product_zero _ _

theorem ramanujan_succ (k x i j : PTm n) (hp : Γ ⊢[PRAAx] le two (inst2 P k x)) :
    Γ ⊢[PRAAx] ramanujan P E (succ k) x i j ≐
      qmul (ramanujan P E k x i j) (ramanujanFactor (inst2 P k x) (inst2 E k x) i j) :=
  (product_succ _ _ _).eqTrans (qmul_congr (.eqRefl _) (power_factor P E k x i j hp))

#print axioms ramanujan_zero
#print axioms ramanujan_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
