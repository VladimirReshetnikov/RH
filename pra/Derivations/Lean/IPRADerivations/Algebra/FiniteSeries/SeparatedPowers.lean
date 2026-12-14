import IPRADerivations.Algebra.FiniteSeries.CharacterPoints
import IPRADerivations.Algebra.FiniteSeries.RootPowers
import IPRADerivations.Algebra.FiniteSeries.RootTable

/-! # Root powers as separated character values -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- A root whose distinct powers remain distinct over every residue field.
This strengthens having order m in a general coefficient algebra. -/
def separatedPowers (p F R S Z m : PTm n) :=
  (coeffPower p F R S Z m ≐ coeffUnit p F R S) ⋏
  Fm.all (lt (var 0) (Syn.shift m) ⟶ neg (var 0 ≐ zero) ⟶
    separatedFromOne (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S)
      (coeffPower (Syn.shift p) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift Z) (var 0)))
omit [Coefficients] in
ipra_subst separatedPowers [subst_coeffPower,subst_coeffUnit,subst_separatedFromOne,neg,
  Syn.subst_shift,Syn.shift_subst]

theorem root_power_eq (p F R S Z m i j : PTm n)
    (hz : Γ ⊢[PRAAx] coeffPower p F R S Z m ≐ coeffUnit p F R S)
    (eq : Γ ⊢[PRAAx] rem i m ≐ rem j m) :
    Γ ⊢[PRAAx] coeffPower p F R S Z i ≐ coeffPower p F R S Z j :=
  (root_power_rem _ _ _ _ _ _ _ hz).eqTrans ((coeff_power_congr _ _ _ _ (.eqRefl _) eq).eqTrans
    (root_power_rem _ _ _ _ _ _ _ hz).eqSymm)

theorem separated_power (p F R S Z m k : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hm : Γ ⊢[PRAAx] le one m) (root : Γ ⊢[PRAAx] separatedPowers p F R S Z m)
    (ne : Γ ⊢[PRAAx] neg (rem k m ≐ zero)) :
    Γ ⊢[PRAAx] separatedRoot p F R S (coeffPower p F R S Z k) m := by
  unfold separatedPowers at root
  refine .andI (root_power_period _ _ _ _ _ _ _ hp hF hR root.andE₁) ?_
  have bound := (div_mod_at (x := k) (Common.pos_of_one_le hm)).andE₂
  have off := root.andE₂
  ipra_rw [root_power_rem _ _ _ _ _ _ k root.andE₁] using [subst_separatedFromOne]
  ipra_elim off at (rem k m) with [bound,ne] using [subst_separatedFromOne,subst_coeffPower,neg]

theorem point_product (p F R S t Z K L j v : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hj : Γ ⊢[PRAAx] lt j t) (hv : Γ ⊢[PRAAx] lt v t) :
    Γ ⊢[PRAAx] coeffMul p F R S (entry (pointTable p F R S t Z L) j)
      (entry (pointTable p F R S t Z K) v) ≐ coeffPower p F R S Z (entry L j + entry K v) :=
  (mul_pair_congr _ _ _ _ (point_table_at _ _ _ _ _ _ _ _ hj) (point_table_at _ _ _ _ _ _ _ _ hv)).eqTrans
    (coeff_power_add _ _ _ _ _ _ _ hp hF hR).eqSymm

theorem point_power (p F R S t Z m K L e u j : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hz : Γ ⊢[PRAAx] coeffPower p F R S Z m ≐ coeffUnit p F R S)
    (hu : Γ ⊢[PRAAx] lt u t) (hj : Γ ⊢[PRAAx] lt j t)
    (eq : Γ ⊢[PRAAx] rem (entry K u * pw p e) m ≐ rem (entry L j) m) :
    Γ ⊢[PRAAx] coeffPower p F R S (entry (pointTable p F R S t Z K) u) (pw p e) ≐
      entry (pointTable p F R S t Z L) j := by
  refine (coeff_power_congr _ _ _ _ (point_table_at _ _ _ _ _ _ _ _ hu) (.eqRefl _)).eqTrans ?_
  refine (coeff_power_mul _ _ _ _ _ _ _ hp hF hR).eqSymm.eqTrans ?_
  exact (root_power_eq _ _ _ _ _ _ _ _ hz eq).eqTrans (point_table_at _ _ _ _ _ _ _ _ hj).eqSymm

#print axioms root_power_eq
#print axioms separated_power
#print axioms point_product
#print axioms point_power

end LeanProofs.IPRA.Algebra.FiniteSeries
