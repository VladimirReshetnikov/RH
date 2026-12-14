import IPRADerivations.Algebra.FiniteSeries.Constants

/-! # Products of an indexed family of finite coefficient tables -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def productStart : PTm 1 :=
  let a := fstT (fstT (var 0))
  let b := sndT (fstT (var 0))
  jetUnit (fstT a) (sndT a) (fstT b) (sndT b) (fstT (sndT (var 0)))

private def productStep (f : PTm 2) : PTm 3 :=
  let a := fstT (fstT (var 2))
  let b := sndT (fstT (var 2))
  let c := sndT (var 2)
  jetMul (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (var 1) (inst2 f (var 0) (sndT c))

/-- Multiply f(i,x) in order, starting with the unit table. -/
def jetProduct (f : PTm 2) (q F R S N L x : PTm n) :=
  ap2 (rec2 productStart (productStep f)) L (productData q F R S N x)
omit [Coefficients] in
ipra_subst jetProduct [subst_ap2,subst_productData]

theorem jet_product_zero (f : PTm 2) (q F R S N x : PTm n) :
    Γ ⊢[PRAAx] jetProduct f q F R S N zero x ≐ jetUnit q F R S N := by
  refine (rec2_zero productStart (productStep f) _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 productStart (productData q F R S N x) ≐ _
  ipra_eval [inst1,productStart,productData,subst_jetUnit]

theorem jet_product_succ (f : PTm 2) (q F R S N L x : PTm n) :
    Γ ⊢[PRAAx] jetProduct f q F R S N (succ L) x ≐
      jetMul q F R S N (jetProduct f q F R S N L x) (inst2 f L x) := by
  refine (rec2_succ productStart (productStep f) L _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 (productStep f) L (jetProduct f q F R S N L x)
    (productData q F R S N x) ≐ _
  ipra_eval [productStep,productData,subst_jetMul,subst_inst2]
  exact jet_mul_congr _ _ _ _ _ (.eqRefl _) (congrInst2 _ (.eqRefl _) (snd_pair _ _).sndE)

theorem jet_product_congr (f g : PTm 2) (q F R S N L x y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ inst2 g (var 0) (Syn.shift y))) :
    Γ ⊢[PRAAx] jetProduct f q F R S N L x ≐ jetProduct g q F R S N L y := by
  ipra_induct_upto L using [subst_jetProduct]
  · exact (jet_product_zero _ _ _ _ _ _ _).eqTrans (jet_product_zero _ _ _ _ _ _ _).eqSymm
  · ipra_step [ih,hi] using [subst_jetProduct]
    refine (jet_product_succ _ _ _ _ _ _ _ _).eqTrans
      (Prf.eqTrans ?_ (jet_product_succ _ _ _ _ _ _ _ _).eqSymm)
    exact jet_mul_congr _ _ _ _ _ ih (h.allOpen.wk2.impE hi)

theorem jet_product_constant (q F R S N L A : PTm n) :
    Γ ⊢[PRAAx] jetProduct (var 1) q F R S N L A ≐ jetPower q F R S N A L := by
  ipra_induct L using [subst_jetProduct,subst_jetPower]
  · exact (jet_product_zero _ _ _ _ _ _ _).eqTrans (jet_power_zero _ _ _ _ _ _).eqSymm
  · ipra_step [ih] using [subst_jetProduct,subst_jetPower]
    refine (jet_product_succ _ _ _ _ _ _ _ _).eqTrans
      (Prf.eqTrans ?_ (jet_power_succ _ _ _ _ _ _ _).eqSymm)
    exact jet_mul_congr _ _ _ _ _ ih (.eqRefl _)

#print axioms jet_product_zero
#print axioms jet_product_succ
#print axioms jet_product_congr
#print axioms jet_product_constant

end LeanProofs.IPRA.Algebra.FiniteSeries
