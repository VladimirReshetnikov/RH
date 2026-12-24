import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalBinomialPascal
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalNonnegativeFiniteSums
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalTraceBounds
import IPRADerivations.Core.BindTactic
import IPRADerivations.Core.InductTactics

/-! # Lower bounds from both ends of a binomial transform

The endpoint weights equal one. If the interior entries are nonnegative,
the two endpoint values alone give a lower bound. A common summand can
then be cancelled from the transform and its bound. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalBinomial

open_ipra
open RationalAlgebra (add_congr add_commutative multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE reflexive)
open RationalArithmetic (add)
open RationalDivision (positive multiply_one_left add_rationalEq_congr rationalEq_recode)
open RationalEnergyComparison (cancel_add)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalNonnegativeFiniteSums (sum_nonnegative le_add_of_nonnegative)
open RationalOrderLaws (product_nonneg rationalLE_add_nonneg positive_of_le_pos positive_nonneg)
open RationalRepresentationOrder (natCode_nonneg_rat)
open RationalSumReversal (sum_first)
open RationalSumSegments (sum_congr)
open private next_at from
  IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalBinomialPascal

variable {n : ℕ} {Γ : List (Fm PTm n)} {m i : PTm n}

def nonnegativeInterior (f : PTm 2) (m x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ le one (var 0) ⟶
    rationalLE scalarZero (inst2 f (var 0) (Syn.shift x)))

ipra_subst nonnegativeInterior [Syn.subst_shift,Syn.shift_subst,subst_inst2,
  subst_rationalLE,subst_scalarZero,InductTactics.subst_one]

private theorem interior_at {f : PTm 2} {x : PTm n} (h : Γ ⊢[PRAAx] nonnegativeInterior f m x)
    (hi : Γ ⊢[PRAAx] lt i m) (hp : Γ ⊢[PRAAx] le one i) :
    Γ ⊢[PRAAx] rationalLE scalarZero (inst2 f i x) := by
  ipra_elim h at i with [hi,hp] using [nonnegativeInterior,subst_inst2,subst_rationalLE,
    subst_scalarZero,InductTactics.subst_one]

private theorem middle_nonnegative (f : PTm 2) (x : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] nonnegativeInterior f m x) :
    Γ ⊢[PRAAx] rationalLE scalarZero (sum (offB (termBody f)) (pred m) (pairT one (pairT m x))) := by
  refine sum_nonnegative (offB (termBody f)) (pred m) (pairT one (pairT m x)) ?_
  unfold nonnegativeRows
  ipra_bind j hj with [hm,h] shifting [m,x] using [subst_nonnegativeInterior,subst_pairT,
    InductTactics.subst_one,PTm.subst_pred]
  have hi := le_congr (.eqRefl _) (Common.pos_of_one_le hm).eqSymm (Common.succ_le_succ hj)
  have value := interior_at h hi (Common.one_le_succ j)
  refine rationalLE_congr (.eqRefl _)
    ((next_at (termBody f) j (pairT m' x')).eqTrans (term_at f m' x' (succ j))).eqSymm ?_
  exact product_nonneg (natCode_nonneg_rat _) value

/-- The sum of the original, unweighted endpoint values is a lower bound. -/
theorem endpoints_le (f : PTm 2) (x : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] nonnegativeInterior f m x) :
    Γ ⊢[PRAAx] rationalLE (add (inst2 f zero x) (inst2 f m x)) (transform f m x) := by
  have first := (sum_congr (termBody f) (Common.pos_of_one_le hm) (.eqRefl (pairT m x))).eqTrans
    (sum_first (termBody f) (pred m) (pairT m x))
  have start := rationalLE_congr (.eqRefl _) ((add_commutative _ _).eqTrans first.eqSymm)
    (le_add_of_nonnegative (middle_nonnegative f x hm h) _)
  have ends : Γ ⊢[PRAAx] add (inst2 (termBody f) zero (pairT m x))
      (inst2 (termBody f) m (pairT m x)) ≐ add (inst2 f zero x) (inst2 f m x) :=
    ipra_chain [add_congr (term_at f m x zero) (term_at f m x m),
      add_congr (multiply_congr (coeff_zero m) (.eqRefl _)) (multiply_congr (coeff_self m) (.eqRefl _)),
      add_congr (multiply_one_left _) (multiply_one_left _),
      add_rationalEq_congr (rationalEq_recode _) (rationalEq_recode _)]
  exact rationalLE_congr ends (RationalFiniteSum.sum_succ (termBody f) m (pairT m x)).eqSymm
    (rationalLE_add_nonneg start (reflexive _))

/-- A positive boundary contribution survives cancellation of the common summand Y. -/
theorem transform_positive (f : PTm 2) (x : PTm n) {X Y Z : PTm n}
    (hm : Γ ⊢[PRAAx] le one m)
    (total : Γ ⊢[PRAAx] transform f m x ≐ add X Y)
    (boundary : Γ ⊢[PRAAx] add (inst2 f zero x) (inst2 f m x) ≐ add Z Y)
    (hz : Γ ⊢[PRAAx] positive Z)
    (interior : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶ le one (var 0) ⟶
      positive (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] positive X := by
  refine positive_of_le_pos hz (cancel_add (rationalLE_congr
    (boundary.eqTrans (add_commutative Z Y)) (total.eqTrans (add_commutative X Y))
    (endpoints_le f x hm ?_)))
  unfold nonnegativeInterior
  ipra_enter [hi,hp]
  exact positive_nonneg ((interior.allOpen.wk.wk.impE hi).impE hp)

#print axioms subst_nonnegativeInterior
#print axioms endpoints_le
#print axioms transform_positive

end LeanProofs.IPRA.Analysis.RationalBinomial
