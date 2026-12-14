import IPRADerivations.Algebra.DividedPowers.CurveCubic
import IPRADerivations.Algebra.DividedPowers.EulerTableStep
import IPRADerivations.Algebra.DividedPowers.TableReaders

/-! # The computed point of the translated cubic

Read the coordinates from the same history. First keep the explicit
unit factor on X when assembling the row identities. Passing to the
table ring removes this factor even for unreduced coefficient codes. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem curve_point_initial (c : TableContext Γ) (a b : PTm n) :
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let x := sequence readX (succ c.N) H
    let y := sequence readY (succ c.N) H
    (Γ ⊢[PRAAx] entry x zero ≐ coeffZero c.q c.F) ∧ (Γ ⊢[PRAAx] entry y zero ≐ coeffZero c.q c.F) := by
  have eq := curve_history_zero (Γ := Γ) c.q c.F c.R c.S a b c.N
  have hi := Common.lt_succ_of_le (zero_le (Γ := Γ) c.N)
  exact ⟨(sequence_decode readX hi).eqTrans (readX_row eq), (sequence_decode readY hi).eqTrans (readY_row eq)⟩

variable [ModularCoefficients]

private theorem curve_tables (q F R S a b N : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let H := curveHistory q F R S a b N
    let x := sequence readX (succ N) H
    let y := sequence readY (succ N) H
    let mul := tableMul q F R S (succ N)
    let add := jetAdd q F (succ N)
    Γ ⊢[PRAAx] add (mul y y) (mul (jetConst q F (succ N) a) (mul x y)) ≐
      add (mul (jetUnit q F R S (succ N)) x) (mul (mul x x) x) := by
  dsimp only
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using
    [subst_jetAdd,subst_tableMul,subst_jetUnit,subst_jetConst,subst_sequence,subst_curveHistory,pw]
  ipra_scope i sh Δ shifting [q,F,R,S,a,b,N]
  let H := curveHistory q' F' R' S' a' b' N'
  have pos := le_trans Common.one_le_two hq
  have eq := curve_history_cubic q' F' R' S' a' b' N' i hq hF hR (Common.le_of_lt_succ hi)
  refine (jet_add_at _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_ (jet_add_at _ _ _ _ _ _ hi).eqSymm)
  refine (sum_congr _ _ (table_mul_read readY readY _ _ _ _ _ _ _ _ hi) ?_).eqTrans (eq.eqTrans ?_)
  · refine (entry_congr (table_const_mul _ _ _ _ _ _ _ pos) (.eqRefl _)).eqTrans ?_
    exact (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans
      (mul_pair_congr _ _ _ _ (.eqRefl _) (table_mul_read readX readY _ _ _ _ _ _ _ _ hi))
  · refine .eqSymm (sum_congr _ _ ?_ ?_)
    · refine (entry_congr (table_const_mul _ _ _ _ _ _ _ pos) (.eqRefl _)).eqTrans ?_
      exact (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans
        (mul_pair_congr _ _ _ _ (.eqRefl _) (sequence_decode readX hi))
    · have sq := table_mul_sequence (Γ := Δ) readX readX q' F' R' S' (succ N') H H
      refine (entry_congr (table_mul_congr _ _ _ _ _ sq (.eqRefl _)) (.eqRefl _)).eqTrans ?_
      exact table_mul_read (binomialProductBody readX readX) readX _ _ _ _ _ _ _ _ hi

theorem curve_point (c : TableContext Γ) (a b : PTm n) :
    let H := curveHistory c.q c.F c.R c.S a b c.N
    let x := sequence readX (succ c.N) H
    let y := sequence readY (succ c.N) H
    onCurve c (jetConst c.q c.F (succ c.N) a) x y := by
  have bound := le_of_lt (Common.lt_succ_of_le (le_refl (Γ := Γ) c.N))
  have eq := of_table_congr c (curve_tables c.q c.F c.R c.S a b c.N c.hq c.hF c.hR)
  simp only [of_table_add_long c _ _ _ bound, of_table_mul_long c _ _ _ bound,
    of_table_unit_long c _ bound, _root_.one_mul] at eq
  unfold onCurve
  simpa only [_root_.pow_succ _ 2,_root_.pow_two,_root_.mul_assoc] using eq

#print axioms curve_point_initial
#print axioms curve_point

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
