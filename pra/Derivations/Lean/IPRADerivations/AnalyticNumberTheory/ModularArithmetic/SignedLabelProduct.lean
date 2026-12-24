import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.SignedLabelSums
import IPRADerivations.Foundations.LabelDifferenceSum

/-! # A product of labels for signed coefficients

For each signed summand choose one natural representative r of its
difference in the label space. Only the labels of those representatives
enter the product. Their order in the list is used for the fold. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Foundations.SumLabelFold
open LeanProofs.IPRA.IntOrder (zabs)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} (L : PTm 2) (op : PTm 3)
variable {w p k y : PTm n}

def reads (w : PTm n) (z : ZT n) (r g : PTm n) :=
  (inst2 L z.pos w ≐ inst2 L (z.neg+r) w) ⋏ (inst2 L r w ≐ g)
ipra_subst reads [subst_inst2]

def products (f : ZB) (r g : PTm 2) (N a b d w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ reads L (Syn.shift w) (f.val (var 0) (Syn.shift a))
    (inst2 r (var 0) (Syn.shift b)) (inst2 g (var 0) (Syn.shift d)))
ipra_subst products [subst_reads,ZB.subst_val,subst_inst2]

theorem product_label (f : ZB) (r g : PTm 2) (N a b d : PTm n)
    (law : Γ ⊢[PRAAx] preservesAdd L op w)
    (terms : Γ ⊢[PRAAx] products L f r g N a b d w)
    (principal : Γ ⊢[PRAAx] fold L op g N d w ≐ inst2 L zero w) :
    Γ ⊢[PRAAx] inst2 L (f.sum N a).pos w ≐ inst2 L (f.sum N a).neg w := by
  have parts := map_difference_sum L op f r N a b w law (by
    ipra_enter [hi]
    exact (terms.allOpen.wk.impE hi).andE₁)
  have total := map_sum L op r g N b d w law (by
    ipra_enter [hi]
    exact (terms.allOpen.wk.impE hi).andE₂)
  exact parts.eqTrans ((map_add_left L op w _ law (total.eqTrans principal)).eqTrans
    (congrInst2 L (add_zero _) (.eqRefl w)))

theorem multiple_of_product (f : ZB) (r g : PTm 2) (N a b d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hy : Γ ⊢[PRAAx] dvd (pw p k) y)
    (detect : Γ ⊢[PRAAx] neg (inst2 L y w ≐ inst2 L zero w))
    (law : Γ ⊢[PRAAx] preservesAdd L op w)
    (period : Γ ⊢[PRAAx] inst2 L (pw p (succ k)) w ≐ inst2 L zero w)
    (terms : Γ ⊢[PRAAx] products L f r g N a b d w)
    (principal : Γ ⊢[PRAAx] fold L op g N d w ≐ inst2 L zero w) :
    Γ ⊢[PRAAx] dvd (pw p (succ k)) (zabs (f.sum N a)) :=
  signed_label_multiple L op _ hp hy detect law period
    (product_label L op f r g N a b d law terms principal)

#print axioms subst_reads
#print axioms subst_products
#print axioms product_label
#print axioms multiple_of_product

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
