import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerProductColumn

/-! Sum complete final-letter blocks, then interchange the direction and source-column sums before any modular reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open MinorSubst (address subst_address)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem product_prefix (p F S H M d N b m s t r k j l a u : PTm n) :
    let P := primary p F S H M d N b m s r k a
    let Q := partnerForm M d N b m t r a
    Γ ⊢[PRAAx] ap2 (sumF (colB productGrid)) u
      (pairT a (productData p F S H M d N b m s t r k j l)) ≐
      partialSum (product p F S H P Q) l (count P*u) j := by
  dsimp only
  ipra_induct u using [subst_productData,subst_primary,subst_partnerForm,subst_product,
    subst_partialSum,subst_count]
  · ipra_rw [sum_zero,mul_zero,partial_zero] using [subst_partialSum]
  · ipra_step [ih] using [subst_productData,subst_primary,subst_partnerForm,subst_product,
      subst_partialSum,subst_count]
    ipra_rw [sum_succ',partial_block]
    exact congrAdd ih ((VectorGrid.read_column _ _ _ _).eqTrans
      (product_grid_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))

def productTotalBody : PTm 2 := pB productGrid

def productTotal (p F S H M d N b m s t r k j l : PTm n) :=
  ap2 (sumF productTotalBody) m (pairT N (productData p F S H M d N b m s t r k j l))
ipra_subst productTotal

theorem product_total_at (p F S H M d N b m s t r k j l a : PTm n) :
    let P := primary p F S H M d N b m s r k a
    let Q := partnerForm M d N b m t r a
    let R := product p F S H P Q
    Γ ⊢[PRAAx] inst2 productTotalBody a (pairT N (productData p F S H M d N b m s t r k j l)) ≐
      partialSum R l (count R) j := by
  intro P Q R
  have len : Γ ⊢[PRAAx] count Q ≐ N := linear_count _ _ _ _
  have size : Γ ⊢[PRAAx] count R ≐ count P*N :=
    (product_count _ _ _ _ _ _).eqTrans (congrMul (.eqRefl _) len)
  ipra_rw [size] using [subst_partialSum]
  exact (pB_at productGrid _ _ _).eqTrans (product_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

def columnTotalBody : PTm 2 := oB productGrid

def columnTotal (p F S H M d N b m s t r k j l : PTm n) :=
  ap2 (sumF columnTotalBody) N (pairT m (productData p F S H M d N b m s t r k j l))
ipra_subst columnTotal

theorem column_total_at (p F S H M d N b m s t r k j l v : PTm n) :
    Γ ⊢[PRAAx] inst2 columnTotalBody v (pairT m (productData p F S H M d N b m s t r k j l)) ≐
      columnBlock p F S H M d N b m s t r k j l v :=
  oB_at productGrid _ _ _

theorem column_total_eq_product (p F S H M d N b m s t r k j l : PTm n) :
    Γ ⊢[PRAAx] columnTotal p F S H M d N b m s t r k j l ≐
      productTotal p F S H M d N b m s t r k j l :=
  fubini productGrid N m _

#print axioms product_prefix
#print axioms product_total_at
#print axioms column_total_at
#print axioms column_total_eq_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
