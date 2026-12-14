import IPRADerivations.Algebra.FiniteSeries.TupleProduct
import IPRADerivations.Algebra.FiniteSeries.PowerComposition

/-! Products of truncated series with natural multiplicities stored in a table. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def weightedPowerBody (f : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := sndT (var 1)
  let d := sndT c
  jetPower (fstT a) (sndT a) (fstT b) (sndT b) (fstT c)
    (inst2 f (var 0) (sndT d)) (entry (fstT d) (var 0))

theorem weighted_power_at (f : PTm 2) (q F R S N W x h : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedPowerBody f) h (productData q F R S N (pairT W x)) ≐
      jetPower q F R S N (inst2 f h x) (entry W h) := by
  ipra_eval [weightedPowerBody,productData,subst_jetPower,subst_entry,subst_inst2]
  exact jet_power_congr _ _ _ _ _ (congrInst2 f (.eqRefl _) (snd_pair _ _).sndE.sndE) (.eqRefl _)

def weightedProduct (f : PTm 2) (q F R S N m W x : PTm n) :=
  jetProduct (weightedPowerBody f) q F R S N m (productData q F R S N (pairT W x))
omit [Coefficients] in
ipra_subst weightedProduct [subst_jetProduct,subst_productData]

theorem weighted_product_zero (f : PTm 2) (q F R S N W x : PTm n) :
    Γ ⊢[PRAAx] weightedProduct f q F R S N zero W x ≐ jetUnit q F R S N :=
  jet_product_zero _ _ _ _ _ _ _

theorem weighted_product_succ (f : PTm 2) (q F R S N m W x : PTm n) :
    Γ ⊢[PRAAx] weightedProduct f q F R S N (succ m) W x ≐
      jetMul q F R S N (weightedProduct f q F R S N m W x)
        (jetPower q F R S N (inst2 f m x) (entry W m)) :=
  (jet_product_succ _ _ _ _ _ _ _ _).eqTrans
    (jet_mul_congr _ _ _ _ _ (.eqRefl _) (weighted_power_at _ _ _ _ _ _ _ _ _))

theorem weighted_product_congr (f g : PTm 2) (q F R S N m W x y : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] weightedProduct f q F R S N m W x ≐ weightedProduct g q F R S N m W y := by
  unfold weightedProduct
  refine jet_product_congr _ _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_productData]
  exact (weighted_power_at f _ _ _ _ _ _ _ _).eqTrans
    ((jet_power_congr _ _ _ _ _ (rows.allOpen.wk.impE hi) (.eqRefl _)).eqTrans
      (weighted_power_at g _ _ _ _ _ _ _ _).eqSymm)

#print axioms weighted_power_at
#print axioms subst_weightedProduct
#print axioms weighted_product_zero
#print axioms weighted_product_succ
#print axioms weighted_product_congr

end LeanProofs.IPRA.Algebra.FiniteSeries
