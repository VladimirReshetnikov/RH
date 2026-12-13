import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffBlock
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftSubstLinear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridKernel

/-! Group the final letter of the sparse product while summing over the common source column. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open MinorSubst (address subst_address)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def primary (p F S H M d N b m s r k a : PTm n) :=
  power p F S H (linear M d N (address b m s r a)) k
ipra_subst primary [subst_power,subst_linear,subst_address]

def partnerForm (M d N b m t r a : PTm n) := linear M d N (address b m t r a)
ipra_subst partnerForm [subst_linear,subst_address]

def productData (p F S H M d N b m s t r k j l : PTm n) :=
  pairT (pairT (pairT (pairT p F) (pairT S H)) (pairT (pairT M d) (pairT N b)))
    (pairT (pairT (pairT m s) (pairT t r)) (pairT k (pairT j l)))
ipra_subst productData

def productGrid : PTm 3 :=
  let u := fstT (fstT (var 2))
  let z := sndT (fstT (var 2))
  let y := fstT (sndT (var 2))
  let h := sndT (sndT (var 2))
  let p := fstT (fstT u)
  let F := sndT (fstT u)
  let S := fstT (sndT u)
  let H := sndT (sndT u)
  let M := fstT (fstT z)
  let d := sndT (fstT z)
  let N := fstT (sndT z)
  let b := sndT (sndT z)
  let m := fstT (fstT y)
  let r := sndT (sndT y)
  chunk p F S H (primary p F S H M d N b m (sndT (fstT y)) r (fstT h) (var 1))
    (partnerForm M d N b m (fstT (sndT y)) r (var 1)) (var 0)
    (fstT (sndT h)) (sndT (sndT h))

def columnBody : PTm 2 := rowB productGrid

def columnData (p F S H M d N b m s t r k j l v : PTm n) :=
  pairT v (productData p F S H M d N b m s t r k j l)
ipra_subst columnData

def columnBlock (p F S H M d N b m s t r k j l v : PTm n) :=
  ap2 (sumF columnBody) m (columnData p F S H M d N b m s t r k j l v)
ipra_subst columnBlock

theorem product_grid_at (p F S H M d N b m s t r k j l v a : PTm n) :
    Γ ⊢[PRAAx] inst3 productGrid v a (productData p F S H M d N b m s t r k j l) ≐
      chunk p F S H (primary p F S H M d N b m s r k a)
        (partnerForm M d N b m t r a) v j l := by
  ipra_eval [productGrid,productData,subst_chunk,subst_primary,subst_partnerForm]

theorem column_body_at (p F S H M d N b m s t r k j l v a : PTm n) :
    Γ ⊢[PRAAx] inst2 columnBody a (columnData p F S H M d N b m s t r k j l v) ≐
      chunk p F S H (primary p F S H M d N b m s r k a)
        (partnerForm M d N b m t r a) v j l :=
  (VectorGrid.read_row _ _ _ _).eqTrans (product_grid_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

#print axioms product_grid_at
#print axioms column_body_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
