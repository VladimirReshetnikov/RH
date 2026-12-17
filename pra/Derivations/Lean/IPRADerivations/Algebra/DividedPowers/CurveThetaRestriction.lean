import IPRADerivations.Algebra.DividedPowers.CurveThetaQuotient
import IPRADerivations.Algebra.DividedPowers.TableRestriction
import IPRADerivations.Algebra.DividedPowers.TablePrefix
import IPRADerivations.Algebra.DividedPowers.CurveHistoryPrefix
import IPRADerivations.Algebra.DividedPowers.TableLength

/-! # Restriction of the theta test of a curve to a shorter table

`curveThetaTest c a b z k m P e` is an identity in the ring of divided-power
tables of length `c.N`, between tables computed from the curve history of that
length: the `x` column, its rescaling by the speed `z`, constants, and three
evaluations of the polynomial `P` and its derivatives at the `x` column.

The ring map `restrict : Carrier c →+* Carrier (atLength c i)` sends the class
of a table to the class of the same table read at the length `i ≤ c.N`. Each
table of the test, computed at the long length, has the same entries below `i`
as the table computed at the short length: the history by
`curve_history_through`, the evaluations by `eval_table_agree`. Hence the test
restricts (`curve_theta_restrict`), with the constant `e` replaced by its
restriction. The modulus is unchanged. The two prefix facts are also stated
on their own: `curve_x_through` and `of_table_curve_eval_long`. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.SequencePrefix (sameThrough same_through_at)
open Coefficients
open RationalMap

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] in
private theorem below_of_through {X Y i : PTm n} (h : Γ ⊢[PRAAx] sameThrough X Y i) :
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift i) ⟶
      entry (Syn.shift X) (var 0) ≐ entry (Syn.shift Y) (var 0)) := by
  ipra_enter [hl] with [h] using [Foundations.SequencePrefix.subst_sameThrough]
  exact same_through_at h (le_of_lt hl)

private theorem const_through (q F N i X : PTm n) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] sameThrough (jetConst q F (succ N) X) (jetConst q F (succ i) X) i := by
  unfold sameThrough
  ipra_enter [hl] with [hi] using [subst_jetConst]
  exact (sequence_decode constantBody (Common.lt_succ_of_le (le_trans hl hi))).eqTrans
    (sequence_decode constantBody (Common.lt_succ_of_le hl)).eqSymm

/-- The `x` column of the curve history of length `N` agrees through `i ≤ N` with the column of
the history of length `i`. -/
theorem curve_x_through (q F R S a b N i : PTm n) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] sameThrough (sequence readX (succ N) (curveHistory q F R S a b N))
      (sequence readX (succ i) (curveHistory q F R S a b i)) i := by
  have hist := curve_history_through q F R S a b N i hi
  unfold sameThrough
  ipra_enter [hl] with [hi,hist] using [subst_sequence,subst_curveHistory,
    Foundations.SequencePrefix.subst_sameThrough]
  refine (sequence_decode readX (Common.lt_succ_of_le (le_trans hl hi))).eqTrans (Prf.eqTrans ?_
    (sequence_decode readX (Common.lt_succ_of_le hl)).eqSymm)
  refine (readX_at _ _).eqTrans (Prf.eqTrans ?_ (readX_at _ _).eqSymm)
  exact congrFst (congrFst (same_through_at hist hl))

private theorem rescale_through (q F R S N i z X Y : PTm n) (hi : Γ ⊢[PRAAx] le i N)
    (same : Γ ⊢[PRAAx] sameThrough X Y i) :
    Γ ⊢[PRAAx] sameThrough (jetRescale q F R S (succ N) z X) (jetRescale q F R S (succ i) z Y) i := by
  unfold sameThrough
  ipra_enter [hl] with [hi,same] using [subst_jetRescale,Foundations.SequencePrefix.subst_sameThrough]
  refine (jet_rescale_at _ _ _ _ _ _ _ _ (Common.lt_succ_of_le (le_trans hl hi))).eqTrans (Prf.eqTrans ?_
    (jet_rescale_at _ _ _ _ _ _ _ _ (Common.lt_succ_of_le hl)).eqSymm)
  exact mul_pair_congr _ _ _ _ (.eqRefl _) (same_through_at same hl)

/-- An evaluation at the `x` column of the long history has, at the short length, the class of the
evaluation at the `x` column of the short history. -/
theorem of_table_curve_eval_long (c : TableContext Γ) (i : PTm n) (hi : Γ ⊢[PRAAx] le i c.N)
    (a b d Q : PTm n) :
    ofTable (atLength c i) (evalTable c.q c.F c.R c.S d (succ c.N)
      (sequence readX (succ c.N) (curveHistory c.q c.F c.R c.S a b c.N)) Q) =
    ofTable (atLength c i) (evalTable c.q c.F c.R c.S d (succ i)
      (sequence readX (succ i) (curveHistory c.q c.F c.R c.S a b i)) Q) :=
  of_table_prefix (atLength c i) _ _ (below_of_through
    (eval_table_agree c.q c.F c.R c.S d (succ c.N) (succ i) _ _ Q i
      (Common.lt_succ_of_le hi) (Common.lt_succ_of_le (le_refl i))
      (curve_x_through c.q c.F c.R c.S a b c.N i hi)))

variable [ModularCoefficients]

/-- The theta test of a curve at the table length `c.N` restricts to the length `i ≤ c.N`. -/
theorem curve_theta_restrict (c : TableContext Γ) (i : PTm n) (hi : Γ ⊢[PRAAx] le i c.N)
    (a b z k m P : PTm n) (e : Carrier c) (h : curveThetaTest c a b z k m P e) :
    curveThetaTest (atLength c i) a b z k m P (restrict c i hi e) := by
  have sx := curve_x_through c.q c.F c.R c.S a b c.N i hi
  have eX := of_table_prefix (atLength c i) _ _ (below_of_through sx)
  have eRX := of_table_prefix (atLength c i) _ _
    (below_of_through (rescale_through c.q c.F c.R c.S c.N i z _ _ hi sx))
  have eC : ∀ Y : PTm n, ofTable (atLength c i) (jetConst c.q c.F (succ c.N) Y) =
      ofTable (atLength c i) (jetConst c.q c.F (succ i) Y) := fun Y =>
    of_table_prefix (atLength c i) _ _ (below_of_through (const_through c.q c.F c.N i Y hi))
  have eE := of_table_curve_eval_long c i hi a b
  have key := congrArg (restrict c i hi) h
  simp only [thetaExponent, H, K, map_add, map_mul, map_sub, map_pow, map_ofNat, restrict_table,
    eX, eRX, eC, eE] at key
  simp only [curveThetaTest, thetaPolynomialTest, thetaExponent, H, K]
  exact key

#print axioms curve_x_through
#print axioms of_table_curve_eval_long
#print axioms curve_theta_restrict

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
