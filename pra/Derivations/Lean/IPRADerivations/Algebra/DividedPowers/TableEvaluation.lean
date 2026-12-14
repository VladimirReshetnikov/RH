import IPRADerivations.Algebra.DividedPowers.TableProduct
import IPRADerivations.Algebra.FiniteSeries.JetEvaluation

/-! # Polynomial evaluation with divided-power multiplication -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def powerStart : PTm 1 :=
  let a := fstT (fstT (var 0))
  let b := sndT (fstT (var 0))
  jetUnit (fstT a) (sndT a) (fstT b) (sndT b) (fstT (sndT (var 0)))

private def powerStep : PTm 3 :=
  let a := fstT (fstT (var 2))
  let b := sndT (fstT (var 2))
  let c := sndT (var 2)
  tableMul (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (var 1) (sndT c)

def tablePower (q F R S N Z m : PTm n) :=
  ap2 (rec2 powerStart powerStep) m (productData q F R S N Z)
omit [Coefficients] in
ipra_subst tablePower [subst_ap2,subst_productData]

theorem table_power_zero (q F R S N Z : PTm n) :
    Γ ⊢[PRAAx] tablePower q F R S N Z zero ≐ jetUnit q F R S N := by
  refine (rec2_zero powerStart powerStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 powerStart (productData q F R S N Z) ≐ _
  ipra_eval [inst1,powerStart,productData,subst_jetUnit]

theorem table_power_succ (q F R S N Z m : PTm n) :
    Γ ⊢[PRAAx] tablePower q F R S N Z (succ m) ≐ tableMul q F R S N (tablePower q F R S N Z m) Z := by
  refine (rec2_succ powerStart powerStep m _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 powerStep m (tablePower q F R S N Z m) (productData q F R S N Z) ≐ _
  ipra_eval [powerStep,productData,subst_tableMul]

def tableTaylorBody : PTm 2 :=
  let u := fstT (fstT (fstT (var 1)))
  let v := sndT (fstT (fstT (var 1)))
  let w := sndT (fstT (var 1))
  jetAct (fstT u) (sndT u) (fstT v) (sndT v) (fstT w)
    (entry (sndT (var 1)) (var 0))
    (tablePower (fstT u) (sndT u) (fstT v) (sndT v) (fstT w) (sndT w) (var 0))

theorem table_taylor_body (q F R S N Z A i : PTm n) :
    Γ ⊢[PRAAx] inst2 tableTaylorBody i (taylorData q F R S N Z A) ≐
      jetAct q F R S N (entry A i) (tablePower q F R S N Z i) := by
  ipra_eval [tableTaylorBody,taylorData,subst_jetAct,subst_tablePower,subst_entry]

/-- Sum the first m terms of the polynomial given by the rows of A. -/
def tableTaylor (q F R S N m Z A : PTm n) :=
  jetSum tableTaylorBody q F N m (taylorData q F R S N Z A)
omit [Coefficients] in
ipra_subst tableTaylor [subst_jetSum,subst_taylorData]

theorem table_taylor_zero (q F R S N Z A : PTm n) :
    Γ ⊢[PRAAx] tableTaylor q F R S N zero Z A ≐ jetZero q F N :=
  jet_sum_zero _ _ _ _ _

theorem table_taylor_succ (q F R S N m Z A : PTm n) :
    Γ ⊢[PRAAx] tableTaylor q F R S N (succ m) Z A ≐
      jetAdd q F N (tableTaylor q F R S N m Z A)
        (jetAct q F R S N (entry A m) (tablePower q F R S N Z m)) :=
  (jet_sum_succ _ _ _ _ _ _).eqTrans
    (jet_add_congr _ _ _ (.eqRefl _) (table_taylor_body _ _ _ _ _ _ _ _))

/-- Include all terms through degree d, independently of the table length N. -/
def evalTable (q F R S d N Z A : PTm n) :=
  tableTaylor q F R S N (succ d) Z A
omit [Coefficients] in
ipra_subst evalTable [subst_tableTaylor]

#print axioms table_power_zero
#print axioms table_power_succ
#print axioms table_taylor_body
#print axioms table_taylor_zero
#print axioms table_taylor_succ

end LeanProofs.IPRA.Algebra.DividedPowers
