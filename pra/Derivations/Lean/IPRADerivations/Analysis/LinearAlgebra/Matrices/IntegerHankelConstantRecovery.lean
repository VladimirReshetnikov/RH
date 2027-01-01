import IPRADerivations.Analysis.LinearAlgebra.Matrices.IntegerHankelRecovery
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger

/-! # Recovering a scaled column of power traces

A rational constant gives a multiple of the first Hankel column.
The first 2m traces determine both this column and its computed
coefficient code, even when the system is singular. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.Analysis.IntegerHankelRecovery

open_ipra
open LeanProofs.IPRA.Foundations.Table (cell table)
open IntegerHankel (trace subst_trace extendsTrace subst_extendsTrace extend_at same_hankel)
open RationalAlgebra (multiply_congr)
open RationalArgmin (denominator_positive)
open RationalArithmetic (multiply multiply_guard represents)
open RationalFiniteSum (canonical_equal)
open RationalIntegerNormalization (integerCode normalize normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open RationalRepresentations (represents_multiply scalar_congr)
open RationalSignedInteger (represents_one)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_integer {a b : ZT n} {q : PTm n}
    (h : Γ ⊢[PRAAx] ZT.eq a (numeratorOf q*b)) :
    Γ ⊢[PRAAx] normalize a (denominatorOf q) ≐ multiply q (integerCode b) := by
  have hd := denominator_positive (Γ := Γ) q
  have rep : Γ ⊢[PRAAx] represents q (numeratorOf q) (denominatorOf q) := ZT.derive rfl
  exact canonical_equal _ _ _ _ _ _ (normalize_well_formed _ _ hd) (multiply_guard _ _)
    (scalar_congr (.eqRefl _) h (.eqRefl _) (normalize_preserves_value a _ hd))
    (scalar_congr (.eqRefl _) (ZT.derive rfl) (Common.mul_one_right _)
      (represents_multiply _ _ _ _ _ _ rep (represents_one b))) hd hd (ZT.derive rfl)

def scaledBody : PTm 3 := multiply (fstT (var 2)) (trace (sndT (var 2)) (var 0))

def scaled (T m q : PTm n) := table scaledBody m one (pairT q T)

def constantCode (T m q : PTm n) := recover T (scaled T m q) m

ipra_subst scaled
ipra_subst constantCode

theorem scaled_at (T m q i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j one) :
    Γ ⊢[PRAAx] cell (scaled T m q) i j ≐ multiply q (trace T i) := by
  ipra_table hi hj [scaledBody,subst_trace]

theorem scaled_eq {T U m : PTm n} (q : PTm n) (h : Γ ⊢[PRAAx] extendsTrace T U m) :
    Γ ⊢[PRAAx] scaled T m q ≐ scaled U m q := by
  ipra_table_ext [hi,hj] with [h] using [subst_extendsTrace]
  have e := extend_at h (lt_of_lt_of_le hi (le_add_right _ _))
  exact (scaled_at _ _ _ _ _ hi hj).eqTrans ((multiply_congr (.eqRefl _) e).eqTrans
    (scaled_at _ _ _ _ _ hi hj).eqSymm)

theorem same_constant {T U m : PTm n} (q : PTm n) (h : Γ ⊢[PRAAx] extendsTrace T U m) :
    Γ ⊢[PRAAx] constantCode T m q ≐ constantCode U m q := by
  unfold constantCode recover
  ipra_rw [same_hankel _ _ _ h,scaled_eq q h]
    using [RationalFirstColumnSolver.subst_read,RationalFullRankSolver.subst_solve]

#print axioms scaled_integer
#print axioms subst_scaled
#print axioms subst_constantCode
#print axioms scaled_at
#print axioms scaled_eq
#print axioms same_constant

end LeanProofs.IPRA.Analysis.IntegerHankelRecovery
