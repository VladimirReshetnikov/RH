import IPRADerivations.Algebra.DividedPowers.TablePowerSlope

/-! # The chain rule for polynomial evaluation on divided powers

The outer polynomial stores ordinary coefficients, so its derivative
multiplies each shifted coefficient by its original index. The inner
table stores raw derivatives, where differentiation simply shifts. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def derivativeBody : PTm 2 :=
  coeffScale (fstT (var 1)) (fstT (sndT (var 1))) (succ (var 0))
    (entry (sndT (sndT (var 1))) (succ (var 0)))

def polyDerivative (q F M A : PTm n) :=
  sequence derivativeBody M (pairT q (pairT F A))
omit [Coefficients] in
ipra_subst polyDerivative [subst_sequence]

theorem poly_derivative_at (q F M A i : PTm n) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] entry (polyDerivative q F M A) i ≐ coeffScale q F (succ i) (entry A (succ i)) := by
  refine (sequence_decode derivativeBody hi).eqTrans ?_
  ipra_eval [derivativeBody,subst_coeffScale,subst_entry]

#print axioms poly_derivative_at

namespace TableRing

variable (c : TableContext Γ)

theorem of_table_zero_long (M : PTm n) (h : Γ ⊢[PRAAx] le c.N M) :
    ofTable c (jetZero c.q c.F M) = 0 :=
  of_table_sequence_long c _ M _ h

theorem slope_zero : slope c (jetZero c.q c.F (succ c.N)) = 0 := by
  apply of_table_congr
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_tableDiff,subst_jetZero]
  exact (table_diff_at _ _ _ hi).eqTrans ((jet_zero_at _ _ _ _ (Common.succ_le_succ hi)).eqTrans
    (jet_zero_at _ _ _ _ hi).eqSymm)

variable [ModularCoefficients]

private def chainRule (m M Z A : PTm n) :=
  let t := tableTaylor c.q c.F c.R c.S (succ c.N)
  slope c (t (succ m) Z A) = ofTable c (t m Z (polyDerivative c.q c.F M A)) * slope c Z

private theorem chain_base (M Z A : PTm n) : chainRule c zero M Z A := by
  unfold chainRule
  dsimp only
  rw [slope_congr c (table_taylor_succ _ _ _ _ _ _ _ _), slope_add c _ _ _ (le_refl _),
    slope_congr c (table_taylor_zero _ _ _ _ _ _ _), slope_zero,
    slope_act c _ _ _ (le_refl _), slope_congr c (table_power_zero _ _ _ _ _ _),
    slope_unit c _ (le_refl _), of_table_congr c (table_taylor_zero _ _ _ _ _ _ _),
    of_table_zero_long c _ (le_succ_self _)]
  ring

private theorem chain_step (m M Z A : PTm n) (h : Γ ⊢[PRAAx] lt m M) (ih : chainRule c m M Z A) :
    chainRule c (succ m) M Z A := by
  unfold chainRule at *
  dsimp only at ih ⊢
  rw [slope_congr c (table_taylor_succ _ _ _ _ _ _ _ _), slope_add c _ _ _ (le_refl _), ih,
    slope_table_monomial, of_table_congr c (table_taylor_succ _ _ _ _ _ _ _ _),
    of_table_add_long c _ _ _ (le_succ_self _), _root_.add_mul]
  rw [of_table_congr c (jet_act_congr _ _ _ _ _ (poly_derivative_at _ _ _ _ _ h) (.eqRefl _))]

theorem slope_table_taylor (m M Z A : PTm n) (h : Γ ⊢[PRAAx] le m M) :
    let t := tableTaylor c.q c.F c.R c.S (succ c.N)
    slope c (t (succ m) Z A) = ofTable c (t m Z (polyDerivative c.q c.F M A)) * slope c Z := by
  dsimp only
  unfold slope
  rw [← of_table_mul, of_table_eq]
  unfold reduceTable
  ipra_induct_upto m using [subst_jetAct,subst_coeffUnit,subst_tableTaylor,subst_polyDerivative,
    subst_tableDiff,subst_tableMul]
  · exact (of_table_eq c).1 (chain_base c M Z A)
  · ipra_step [ih,hi] with [h] using [subst_jetAct,subst_coeffUnit,subst_tableTaylor,subst_polyDerivative,
      subst_tableDiff,subst_tableMul,Syn.shift]
    exact (of_table_eq (shifted c _ _)).1 (chain_step _ (var 0) (Syn.shift M) (Syn.shift Z) (Syn.shift A)
      (lt_of_lt_of_le hi h) ((of_table_eq _).2 ih))

theorem slope_eval_table (d Z A : PTm n) :
    slope c (evalTable c.q c.F c.R c.S (succ d) (succ c.N) Z A) =
      ofTable c (evalTable c.q c.F c.R c.S d (succ c.N) Z (polyDerivative c.q c.F (succ d) A)) *
        slope c Z :=
  slope_table_taylor c (succ d) (succ d) Z A (le_refl _)

#print axioms of_table_zero_long
#print axioms slope_zero
#print axioms slope_table_taylor
#print axioms slope_eval_table

end TableRing
end LeanProofs.IPRA.Algebra.DividedPowers
