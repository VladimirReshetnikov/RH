import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexCancel

/-! Replace the two inverse polynomials and all three inverse
identities with a forward change in the common quotient. The two
indices may come from different local changes of basis. -/

set_option autoImplicit false
set_option maxHeartbeats 115000
set_option maxRecDepth 6600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalMonicScalarNorm (multiplicationMatrix)
open RationalMonicSplitProduct (productRemainder product_remainder_shape subst_productRemainder)
open TerminalIndexedAction (action)
open TerminalIndexedMatrix (same mul trans symm refl compose)
open TerminalInverseCheck (witness)
open TerminalInverseColumn (regular)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def forward (F D E X Y m : PTm n) :=
  same (action F Y m) (mul (action F E m) (mul (action F D m) (action F X m) m) m) m

theorem of_product (F D E X Y m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (e : Γ ⊢[PRAAx] Y ≐ productRemainder F E (productRemainder F D X m) m) :
    Γ ⊢[PRAAx] forward F D E X Y m := by
  unfold forward
  ipra_rw [e] using [TerminalIndexedMatrix.subst_same,TerminalIndexedMatrix.subst_mul,
    TerminalIndexedAction.subst_action]
  have t := compose (refl (action F E m) m) (TerminalIndexedAction.product F D X m hm len hf)
  exact trans (TerminalIndexedAction.product F E _ m hm len hf) t

private theorem apply_left (F W Y T m : PTm n) {A : PTm n}
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (left : Γ ⊢[PRAAx] same (action F Y m) A m) (right : Γ ⊢[PRAAx] same (action F T m) A m) :
    Γ ⊢[PRAAx] same (action F (productRemainder F W Y m) m)
      (action F (productRemainder F W T m) m) m := by
  have e := trans left (symm right)
  have a := compose (refl (action F W m) m) e
  have b := TerminalIndexedAction.product F W Y m hm len hf
  have c := TerminalIndexedAction.product F W T m hm len hf
  have d := TerminalIndexedMatrix.symm c
  have q := TerminalIndexedMatrix.trans b a
  have t := TerminalIndexedMatrix.trans q d
  exact t

private theorem reverse_outer (F D E X Y m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (he : Γ ⊢[PRAAx] rowShape E m zero)
    (re : Γ ⊢[PRAAx] regular (multiplicationMatrix F E m) m)
    (f : Γ ⊢[PRAAx] forward F D E X Y m) :
    Γ ⊢[PRAAx] productRemainder F D X m ≐ productRemainder F (witness F E m) Y m := by
  let W := witness F E m
  let Z := productRemainder F D X m
  let T := productRemainder F E Z m
  have t := of_product F D E X T m hm len hf (.eqRefl _)
  unfold forward at t f
  have b := apply_left F W Y T m hm len hf f t
  unfold T at b
  unfold W at b
  have c := undo_action F E Z m hm len hf he (product_remainder_shape F D X m) re
  have v := TerminalIndexedMatrix.trans b c
  have y := TerminalIndexedMatrix.symm v
  exact equal_products F D X W Y m y

theorem reverse_pair (F D E G H Y m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hd : Γ ⊢[PRAAx] rowShape D m zero) (he : Γ ⊢[PRAAx] rowShape E m zero)
    (rd : Γ ⊢[PRAAx] regular (multiplicationMatrix F D m) m)
    (re : Γ ⊢[PRAAx] regular (multiplicationMatrix F E m) m)
    (f : Γ ⊢[PRAAx] forward F D E (productRemainder F G H m) Y m) :
    let X := productRemainder F G H m
    let U := witness F D m
    let W := witness F E m
    let Z := productRemainder F W Y m
    Γ ⊢[PRAAx] X ≐ productRemainder F U Z m ⋏
      X ≐ productRemainder F Z U m ⋏ Z ≐ productRemainder F Y W m := by
  intro X U W Z
  have z := reverse_outer F D E X Y m hm len hf he re f
  have t := undo F D G H m hm len hf hd rd
  have e : Γ ⊢[PRAAx] productRemainder F U (productRemainder F D X m) m ≐ productRemainder F U Z m := by
    ipra_congr (productRemainder (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl F,.eqRefl U,z,.eqRefl m] using [subst_productRemainder]
  have a := t.eqTrans e
  exact .andI a (.andI (a.eqTrans (swap F U Z m hm len hf)) (swap F W Y m hm len hf))

#print axioms of_product
#print axioms reverse_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
