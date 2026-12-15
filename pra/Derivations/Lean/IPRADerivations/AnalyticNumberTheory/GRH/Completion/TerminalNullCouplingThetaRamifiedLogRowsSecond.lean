import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedLogRow
import IPRADerivations.Algebra.DividedPowers.ProjectedLogRows

/-! # High ramified rows from the second derivative

The projection has period p−1 and retains the quadratic row. Comparing
entries strictly above degree two avoids imposing any condition on
the quadratic correction of the logarithm. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.DividedPowers.Cleared (projected_log_row_at)
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open Fermat (subst_prime)
open Coefficients

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ramifiedLogSecondLeft (p k D R S d H : PTm n) :=
  let q := pw p k
  let N := succ d
  let L := jetAct q D R S N (generatorPower q D R S (p+one)) (jetDilation q D N p H)
  let E := jetEuler q D N
  E (jetAdd q D N (E L) (jetScale q D N (pred q) L))
ipra_subst ramifiedLogSecondLeft [pw,subst_jetAct,subst_generatorPower,subst_jetDilation,
  subst_jetEuler,subst_jetAdd,subst_jetScale]

def ramifiedLogSecondRight (p k D R S d a : PTm n) :=
  let q := pw p k
  let N := succ d
  let X := MonicBasis.basis q D one
  let A := congruencePart q D N (CurveBranch.ramified.period p) (pred p) (translatedX p k D R S d a)
  logSecondTarget q D R S N p X (jetRescale q D R S N X A)
ipra_subst ramifiedLogSecondRight [pw,MonicBasis.subst_basis,subst_congruencePart,CurveBranch.subst_period,
  subst_translatedX,subst_logSecondTarget,subst_jetRescale]

def ramifiedLogSecondEquation (p k D R S d a H : PTm n) :=
  ramifiedLogSecondLeft p k D R S d H ≐ ramifiedLogSecondRight p k D R S d a
ipra_subst ramifiedLogSecondEquation [subst_ramifiedLogSecondLeft,subst_ramifiedLogSecondRight]

def ramifiedLogSecondAbove (p k D R S d a H : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (succ d)) ⟶ lt two (var 0) ⟶
    entry (ramifiedLogSecondLeft (Syn.shift p) (Syn.shift k) (Syn.shift D) (Syn.shift R)
      (Syn.shift S) (Syn.shift d) (Syn.shift H)) (var 0) ≐
    entry (ramifiedLogSecondRight (Syn.shift p) (Syn.shift k) (Syn.shift D) (Syn.shift R)
      (Syn.shift S) (Syn.shift d) (Syn.shift a)) (var 0))
ipra_subst ramifiedLogSecondAbove [subst_entry,subst_ramifiedLogSecondLeft,subst_ramifiedLogSecondRight,
  Syn.subst_shift,Syn.shift_subst]

theorem ramified_log_row_second_at (p k D R S d a h H j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hj : Γ ⊢[PRAAx] lt j (succ d)) (high : Γ ⊢[PRAAx] lt two j)
    (eq : Γ ⊢[PRAAx] entry (ramifiedLogSecondLeft p k D R S d H) j ≐
      entry (ramifiedLogSecondRight p k D R S d a) j) :
    Γ ⊢[PRAAx] ramifiedLogRow (pw p k) p D R S (slopeData p k D R S d a h) j (entry H j) := by
  let q := pw p k
  let X := MonicBasis.basis q D one
  let I := CurveBranch.ramified.period p
  have base := le_trans hp.andE₁ (le_base_pw (le_refl one))
  have hI : Γ ⊢[PRAAx] le one I :=
    Common.le_of_lt_succ (le_congr (.eqRefl _) (Common.pos_of_two_le base) base)
  exact projected_log_row_at p k D I R S X d a h H j hp hq hD hR hI hj high eq

theorem ramified_log_rows_second_high (p k D R S d a h H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (eq : Γ ⊢[PRAAx] ramifiedLogSecondAbove p k D R S d a H) :
    Γ ⊢[PRAAx] ramifiedLogRows (pw p k) p D R S (slopeData p k D R S d a h) d H := by
  unfold ramifiedLogRows
  ipra_enter [hj,high] with [hp,hq,hD,hR,eq] using [subst_prime,pw,subst_slopeData,
    subst_ramifiedLogSecondAbove]
  ipra_scope j sh Δ
  ipra_specialize eq at j as row with [hj,high] using [ramifiedLogSecondAbove,subst_entry,
    subst_ramifiedLogSecondLeft,subst_ramifiedLogSecondRight]
  exact ramified_log_row_second_at _ _ _ _ _ _ _ _ _ _ hp hq hD hR hj high row

theorem ramified_log_rows_second (p k D R S d a h H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (eq : Γ ⊢[PRAAx] ramifiedLogSecondEquation p k D R S d a H) :
    Γ ⊢[PRAAx] ramifiedLogRows (pw p k) p D R S (slopeData p k D R S d a h) d H := by
  unfold ramifiedLogRows
  ipra_enter [hj,high] with [hp,hq,hD,hR,eq] using [subst_prime,pw,subst_slopeData,
    subst_ramifiedLogSecondEquation]
  exact ramified_log_row_second_at _ _ _ _ _ _ _ _ _ _ hp hq hD hR hj high
    (entry_congr eq (.eqRefl _))

#print axioms subst_ramifiedLogSecondLeft
#print axioms subst_ramifiedLogSecondRight
#print axioms subst_ramifiedLogSecondEquation
#print axioms subst_ramifiedLogSecondAbove
#print axioms ramified_log_row_second_at
#print axioms ramified_log_rows_second_high
#print axioms ramified_log_rows_second

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
