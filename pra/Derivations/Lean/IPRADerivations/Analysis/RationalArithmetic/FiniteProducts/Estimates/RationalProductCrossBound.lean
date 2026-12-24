import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.RationalFiniteProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalOrderLaws
import IPRADerivations.Core.InductTactics

/-! # Products of rational comparisons with natural powers

Keep the natural factors on opposite sides of the comparison. This
avoids division, so zero factors are allowed and only the left-hand
rational factor needs a sign hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalFiniteProduct

open_ipra
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr reflexive subst_rationalLE)
open RationalArithmetic (multiply subst_multiply)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero)
open RationalNaturalProducts (multiply_shuffle)
open RationalOppositeSignProduct (multiply_nonneg)
open RationalOrderLaws (rationalLE_mul_nonneg)
open RationalRepresentationOrder (natCode_nonneg_rat)
open RationalSignedInteger (natCode subst_natCode natCode_multiply natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f g R T r : PTm n}

def cross (f g R T r : PTm n) : Fm PTm n :=
  rationalLE scalarZero f ⋏
    rationalLE (multiply f (natCode (pw T r))) (multiply g (natCode (pw R r)))

ipra_subst cross [subst_rationalLE,subst_scalarZero,subst_multiply,subst_natCode,pw]

theorem cross_congr {a b u v : PTm n}
    (ef : Γ ⊢[PRAAx] f ≐ a) (eg : Γ ⊢[PRAAx] g ≐ b)
    (eR : Γ ⊢[PRAAx] R ≐ u) (eT : Γ ⊢[PRAAx] T ≐ v)
    (h : Γ ⊢[PRAAx] cross f g R T r) : Γ ⊢[PRAAx] cross a b u v r :=
  .andI (rationalLE_congr (.eqRefl _) ef h.andE₁)
    (rationalLE_congr (multiply_congr ef (natCode_congr (congrAp2 powF (.eqRefl r) eT)))
      (multiply_congr eg (natCode_congr (congrAp2 powF (.eqRefl r) eR))) h.andE₂)

private theorem gather (a b u v r : PTm n) :
    Γ ⊢[PRAAx] multiply (multiply a (natCode (pw u r))) (multiply b (natCode (pw v r))) ≐
      multiply (multiply a b) (natCode (pw (u*v) r)) :=
  (multiply_shuffle _ _ _ _).eqTrans (multiply_congr (.eqRefl _)
    ((natCode_multiply _ _).eqTrans (natCode_congr (pw_mul_bases u v r).eqSymm)))

theorem cross_mul {a b u v : PTm n}
    (h : Γ ⊢[PRAAx] cross f g R T r) (k : Γ ⊢[PRAAx] cross a b u v r) :
    Γ ⊢[PRAAx] cross (multiply f a) (multiply g b) (R*u) (T*v) r :=
  .andI (multiply_nonneg f a h.andE₁ k.andE₁)
    (rationalLE_congr (gather f a T v r) (gather g b R u r)
      (rationalLE_mul_nonneg (multiply_nonneg _ _ h.andE₁ (natCode_nonneg_rat _))
        (multiply_nonneg _ _ k.andE₁ (natCode_nonneg_rat _)) h.andE₂ k.andE₂))

theorem cross_one (r : PTm n) :
    Γ ⊢[PRAAx] cross scalarOne scalarOne one one r :=
  .andI (natCode_nonneg_rat one) (reflexive _)

theorem product_cross (F G R T : PTm 2) (J y r : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      cross (inst2 F (var 0) (Syn.shift y)) (inst2 G (var 0) (Syn.shift y))
        (inst2 R (var 0) (Syn.shift y)) (inst2 T (var 0) (Syn.shift y)) (Syn.shift r))) :
    Γ ⊢[PRAAx] cross (product F J y) (product G J y)
      (ap2 (prodF R) J y) (ap2 (prodF T) J y) r := by
  ipra_induct_upto J (⟨le_QF _ _,le_QF _ _⟩) using [subst_cross,subst_product]
  · exact cross_congr (product_zero F y).eqSymm (product_zero G y).eqSymm
      (prod_zero R y).eqSymm (prod_zero T y).eqSymm (cross_one r)
  · ipra_step [ih,hi] using [subst_cross,subst_product]
    exact cross_congr (product_succ F _ _).eqSymm (product_succ G _ _).eqSymm
      (prod_succ' R _ _).eqSymm (prod_succ' T _ _).eqSymm
      (cross_mul ih (rows.allOpen.wk2.impE hi))

#print axioms cross_congr
#print axioms cross_one
#print axioms cross_mul
#print axioms product_cross

end LeanProofs.IPRA.Analysis.RationalFiniteProduct
