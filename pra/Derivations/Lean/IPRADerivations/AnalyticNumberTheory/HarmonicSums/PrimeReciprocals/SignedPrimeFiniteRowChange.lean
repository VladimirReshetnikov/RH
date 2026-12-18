import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalFiniteRows
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeBalancedRows
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeSpecialization

/-! # Effect of a finite representative on the indexed balance

The coefficient is the full archimedean weight used in the balance.
The logarithm of the discarded quotient is signed, so large discarded
denominators and numerators contribute in opposite directions. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SubstitutionRetraction (coordinates)
open RationalFinitePart (finiteRow adjustmentRow row_change)
open RationalLogarithmRate (factorRow)
open RationalProductValues (regular)
open SignedBlocks (subst_zle)

variable {Γ : List (Fm PTm 1)} {f : PTm 2} {u m D : PTm 1}

theorem weighted_row_change (N W : PTm 1) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] regular f m u) :
    let old := realAt (factorRow f u D)
    let next := realAt (finiteRow f u N D)
    let difference := ZT.ofNat W*(next-old)
    let change := realAt (adjustmentRow f u N D)
    indexed Γ m ⊢[PRAAx] zle difference (ZT.ofNat W*(change+ZT.ofNat two)) ⋏
      zle (ZT.ofNat W*(change-ZT.ofNat (num 4))) difference := by
  intro old next difference change
  have nz := h.allOpen.wk.impE (Prf.hyp0 (Γ := Γ.map Fm.shift))
  have a := (row_change f u N D one (Order.shift_one_le hd).wk nz).subst coordinates
  have b : indexed Γ m ⊢[PRAAx]
      zle (ZT.ofNat one*(next-old)) (ZT.ofNat one*(change+ZT.ofNat two)) ⋏
      zle (ZT.ofNat one*(change-ZT.ofNat (num 4))) (ZT.ofNat one*(next-old)) := by
    simpa only [indexed,coordinates,Fm.subst_and,subst_zle,ZT.subst_mul,ZT.subst_sub,
      ZT.subst_add,ZT.subst_ofNat,ZB.subst_val,PTm.subst_num,one,two,PTm.subst_succ,
      PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,
      next,old,change,realAt] using a
  unfold difference
  ipra_split
  · ipra_zle 𝔞 W*zsl b.andE₁
  · ipra_zle 𝔞 W*zsl b.andE₂

theorem balance_of_adjustment {s : Scale} {A B : ZB} {v N : PTm 1} {H : ZT 1}
    (hd : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] regular f m u)
    (test : indexed Γ m ⊢[PRAAx] balancedBudget s
      (realAt (factorRow f u D) + realAt (adjustmentRow f u N D) + ZT.ofNat two) A B v H) :
    indexed Γ m ⊢[PRAAx] balancedBudget s (realAt (finiteRow f u N D)) A B v H := by
  have b := weighted_row_change N (s.U*s.F*s.c) hd h
  unfold balancedBudget at test ⊢
  ipra_zle zsl test + zsl b.andE₁

#print axioms weighted_row_change
#print axioms balance_of_adjustment

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
