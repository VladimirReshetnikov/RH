import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTaylorMonomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTaylorRow
import IPRADerivations.Algebra.FiniteSeries.ScalarProductSum

/-! # One coefficient of a cleared curve times a quadratic summand -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.DividedPowers

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightedRows (p k F R S T A d : PTm n) :=
  Fm.all (le (var 0) (Syn.shift d) ⟶
    entry (Syn.shift T) (var 0) ≐ actionScalar (pw (Syn.shift p) (Syn.shift k)) (Syn.shift F) (Syn.shift R)
      (Syn.shift S) (signedWeight (Syn.shift p) (Syn.shift k) (var 0) (entry (Syn.shift A) (var 0))))
ipra_subst weightedRows [subst_entry,subst_actionScalar,subst_signedWeight,pw,Syn.subst_shift,Syn.shift_subst]

theorem weighted_rows_of_raw (p k F R S H A d : PTm n)
    (hq : Γ ⊢[PRAAx] le one (pw p k))
    (rows : Γ ⊢[PRAAx] rawTaylorRows p k F R S H A d) :
    Γ ⊢[PRAAx] weightedRows p k F R S (sequence readT (succ d) (derivativeRows p k F d H)) A d := by
  unfold weightedRows
  ipra_enter [hi] with [hq,rows] using [pw,subst_sequence,subst_derivativeRows,subst_rawTaylorRows]
  exact taylor_row _ _ _ _ _ _ _ _ _ hq hi rows

theorem weighted_contribution_at (p k F R S T A d h m j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : Γ ⊢[PRAAx] weightedRows p k F R S T A d)
    (hm : Γ ⊢[PRAAx] le m d) (hj : Γ ⊢[PRAAx] le j (quo m two)) :
    let q := pw p k
    let Z := inst2 orderExpBody j (quadraticInput p k F R S d h)
    Γ ⊢[PRAAx] entry (jetMul q F R S (succ d) T Z) m ≐
      actionScalar q F R S (taylorWeight p k m A h j) := by
  intro q Z
  have pos := le_trans Common.one_le_two hq
  have he := le_congr (double_index j) (.eqRefl _) (Division.mul_le_of_le_quo (.eqRefl two) hj)
  have term := quadratic_input_at p k F R S d h j hp hq hF hR
  refine (entry_congr (jet_mul_congr q F R S (succ d) (.eqRefl T) term) (.eqRefl _)).eqTrans ?_
  refine (jet_mul_monomial_at _ _ _ _ _ _ _ _ _ pos hF
    (Common.lt_succ_of_le hm) he).eqTrans ?_
  refine (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans ?_
  let i := monus m (j+j)
  have row : Γ ⊢[PRAAx] entry T i ≐ actionScalar q F R S (signedWeight p k i (entry A i)) := by
    unfold weightedRows at rows
    refine Prf.impE ?_ (le_trans (Common.monus_le_self m (j+j)) hm)
    ipra_elims rows at [i] using [subst_entry,subst_actionScalar,subst_signedWeight,pw]
  exact (mul_pair_congr q F R S row (.eqRefl _)).eqTrans
    (scalar_unit_product _ _ _ _ _ _ hq hF hR)

theorem taylor_contribution_at (p k F R S H A d h m j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : Γ ⊢[PRAAx] rawTaylorRows p k F R S H A d)
    (hm : Γ ⊢[PRAAx] le m d) (hj : Γ ⊢[PRAAx] le j (quo m two)) :
    let q := pw p k
    let T := sequence readT (succ d) (derivativeRows p k F d H)
    let Z := inst2 orderExpBody j (quadraticInput p k F R S d h)
    Γ ⊢[PRAAx] entry (jetMul q F R S (succ d) T Z) m ≐
      actionScalar q F R S (taylorWeight p k m A h j) :=
  weighted_contribution_at _ _ _ _ _ _ _ _ _ _ _ hp hq hF hR
    (weighted_rows_of_raw _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) rows) hm hj

theorem taylor_contribution (p k F R S H A d h j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (rows : Γ ⊢[PRAAx] rawTaylorRows p k F R S H A d)
    (hj : Γ ⊢[PRAAx] le j (quo d two)) :
    let q := pw p k
    let T := sequence readT (succ d) (derivativeRows p k F d H)
    let Z := inst2 orderExpBody j (quadraticInput p k F R S d h)
    Γ ⊢[PRAAx] entry (jetMul q F R S (succ d) T Z) d ≐
      actionScalar q F R S (taylorWeight p k d A h j) :=
  taylor_contribution_at p k F R S H A d h d j hp hq hF hR rows (le_refl d) hj

#print axioms weighted_rows_of_raw
#print axioms weighted_contribution_at
#print axioms taylor_contribution_at
#print axioms taylor_contribution

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
