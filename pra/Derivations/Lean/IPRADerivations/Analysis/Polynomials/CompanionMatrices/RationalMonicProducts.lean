import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicProductList
import IPRADerivations.Foundations.SequenceLookupTactic

/-! # Simultaneous products by a fixed element of a monic quotient

Multiplication preserves the indexing of the input list. Summing the
individual precision demands gives a single bound for evaluating all
products at the same approximate root. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMonicProductList

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (bounded_radius_mono_den)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded subst_distanceBounded)
open RationalConstantEvaluation (value subst_value)
open RationalMonicEulerQuotient (original)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def productsBody : PTm 2 :=
  let a := fstT (var 1)
  let b := sndT (var 1)
  productList (fstT a) (sndT a) (entry (sndT b) (var 0)) (fstT b)

def products (F J m L : PTm n) :=
  sequence productsBody (length L) (pairT (pairT F J) (pairT m L))

ipra_subst products [subst_sequence,subst_length,subst_pairT]

theorem products_length (F J m L : PTm n) :
    Γ ⊢[PRAAx] length (products F J m L) ≐ length L :=
  sequence_length _ _ _

theorem product_at (F J m L i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length L)) :
    Γ ⊢[PRAAx] entry (products F J m L) i ≐ productList F J (entry L i) m := by
  ipra_seq hi [productsBody,subst_productList,subst_entry]

private def budgetBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := sndT (var 1)
  productDemand (fstT a) (sndT a) (entry (sndT b) (var 0)) (fstT b) (fstT c) (sndT c)

def productBudget (F J m R L D : PTm n) :=
  ap2 (sumF budgetBody) (length L) (pairT (pairT (pairT F J) (pairT m L)) (pairT R D))

ipra_subst productBudget [subst_ap2,subst_length,subst_pairT]

theorem budget_at (F J m R L D i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length L)) :
    Γ ⊢[PRAAx] le (productDemand F J (entry L i) m R D) (productBudget F J m R L D) := by
  refine le_congr ?_ (.eqRefl _) (sum_term_le budgetBody hi)
  ipra_eval! [budgetBody,subst_productDemand,subst_entry]

theorem precision_at (F J m R L z D U i : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i (length L)) (hu : Γ ⊢[PRAAx] le (productBudget F J m R L D) U)
    (hz : Γ ⊢[PRAAx] bounded z R one)
    (root : Γ ⊢[PRAAx] bounded (evaluate (original F m) z) one U) :
    Γ ⊢[PRAAx] distanceBounded (value (entry (products F J m L) i) m z)
      (qmul (value J m z) (value (entry L i) m z)) one D := by
  ipra_rw [product_at F J m L i hi] using [subst_distanceBounded,subst_value]
  exact product_precision _ _ _ _ _ _ _ hm hd hz (bounded_radius_mono_den
    (productDemand_positive _ _ _ _ _ _ hd) (le_trans (budget_at _ _ _ _ _ _ _ hi) hu) root)

#print axioms subst_products
#print axioms products_length
#print axioms product_at
#print axioms subst_productBudget
#print axioms budget_at
#print axioms precision_at

end LeanProofs.IPRA.Analysis.RationalMonicProductList
