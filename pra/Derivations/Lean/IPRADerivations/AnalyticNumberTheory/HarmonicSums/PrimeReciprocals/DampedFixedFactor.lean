import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.DampedPrimeProduct
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.BinaryDampedReciprocal
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalWeightedPrefix

/-! # A fixed damped factor for each prime row

A row stores q − 2. The determinant comparison uses q and its predecessor,
while the adjusted weight uses the base q − 1 directly. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.WeightedSelection (base)
open BinaryDamping (beta)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianRootSchedule (subst_binaryLength)
open RationalFiniteProduct (adjusted)

def primeNorm (g : PTm 2) : PTm 2 := succ (succ g)

def fixedFactor (g : PTm 2) (r m D : PTm 1) : PTm 2 :=
  let q := primeNorm g
  let v := scale q m D
  let t := inst1 r (var 1)
  fraction (pw (pred q*v + removed q m D) t) (pw (q*v) t)

private theorem fixed_raw (g : PTm 2) (r m D i : PTm 1) :
    let d := inst2 (base g) i (var 0)
    let v := inst2 (scale (primeNorm g) m D) i (var 0)
    let e := inst2 (removed (primeNorm g) m D) i (var 0)
    inst2 (fixedFactor g r m D) i (var 0) =
      fraction (pw (pred (succ d)*v + e) r) (pw (succ d*v) r) := by
  simp only [fixedFactor,primeNorm,base,inst2,subst_fraction,pw,subst_ap2,
    PTm.subst_add,PTm.subst_mul,PTm.subst_pred,PTm.subst_succ,
    subst_inst1,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,inst1_var]

theorem fixed_at (g : PTm 2) (r m D i : PTm 1) :
    let q := succ (succ (inst2 g i (var 0)))
    let c := m*D
    let u := pw c (beta D q)
    let v := pw (succ c) (beta D q)
    inst2 (fixedFactor g r m D) i (var 0) =
      fraction (pw (pred q*v + monus v u) r) (pw (q*v) r) := by
  rw [fixed_raw]
  simp only [base,removed,scale,primeNorm,beta,inst2,pw,subst_ap2,
    PTm.subst_monus,PTm.subst_succ,PTm.subst_mul,subst_binaryLength,
    subst_inst1,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,inst1_var]

theorem fixed_adjusted {Γ : List (Fm PTm 1)} (g : PTm 2) (r m D i : PTm 1) {f : PTm 1}
    (h : Γ ⊢[PRAAx] inst2 (fixedFactor g r m D) i (var 0) ≐ f) :
    Γ ⊢[PRAAx] adjusted f (inst2 (base g) i (var 0))
      (inst2 (scale (primeNorm g) m D) i (var 0))
      (inst2 (removed (primeNorm g) m D) i (var 0)) r := by
  rw [fixed_raw] at h
  apply RationalDivision.rationalEq_of_eq
  refine (RationalNonnegativePowers.fraction_congr ?_ (.eqRefl _)).eqTrans h
  exact congrAp2 powF (.eqRefl _) (congrAdd (congrMul (pred_succ _).eqSymm (.eqRefl _)) (.eqRefl _))

#print axioms fixed_at
#print axioms fixed_adjusted

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
