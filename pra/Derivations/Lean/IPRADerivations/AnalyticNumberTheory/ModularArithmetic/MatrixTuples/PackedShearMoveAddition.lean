import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearEnumeration

/-! # Addition and translation of indexed shear moves

Add labels modulo q and solution words modulo P. Scaling by h kills
carries in the labels when P = h q. The encoded zero pair is index
zero, and translation by an index is undone by its encoded opposite. -/

set_option autoImplicit false
set_option maxHeartbeats 1060000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q P m t W T h R Z S X a b : PTm n}

theorem shearMove_zero (m t W T h : PTm n)
    (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] shearMove q P m t W T h zero zero := by
  refine .andI (zero_lt m t hq) (.andI (zero_lt m t hp) ?_)
  exact ipra_chain [add_eq P m t (mul_zero m m t W hp) (shearTarget_zero m t W h hp hq),
    add_zero hp (zero_lt m t hp), ← zero_mul_matrix m t t T hp]

theorem shearMove_add (hp : Γ ⊢[PRAAx] le two P) (hq : Γ ⊢[PRAAx] le two q)
    (e : Γ ⊢[PRAAx] P ≐ h*q) (x : Γ ⊢[PRAAx] shearMove q P m t W T h R Z)
    (y : Γ ⊢[PRAAx] shearMove q P m t W T h S X) :
    Γ ⊢[PRAAx] shearMove q P m t W T h (add q m t R S) (add P m t Z X) := by
  have u := le_trans Common.one_le_two hp
  have v := le_trans Common.one_le_two hq
  refine .andI (add_lt m t R S v) (.andI (add_lt m t Z X u) ?_)
  exact ipra_chain [add_eq P m t (mul_add m m t W Z X u) (shearTarget_add W hp hq e x.andE₁ y.andE₁),
    add_exchange _ _ _ _ _ _ u, add_eq P m t x.andE₂.andE₂ y.andE₂.andE₂, ← add_mul m t t Z X T u]

def shearSumIndex (q P m t W T h a b : PTm n) :=
  shearEncode q P m t W T h
    (add q m t (shearReadLabel P m t W T a) (shearReadLabel P m t W T b))
    (add P m t (shearReadWord q P m t W T h a) (shearReadWord q P m t W T h b))

def shearNegIndex (q P m t W T h a : PTm n) :=
  shearEncode q P m t W T h
    (sub q m t zero (shearReadLabel P m t W T a))
    (sub P m t zero (shearReadWord q P m t W T h a))

ipra_subst shearSumIndex [subst_shearEncode,subst_add,subst_shearReadLabel,subst_shearReadWord]
ipra_subst shearNegIndex [subst_shearEncode,subst_sub,subst_shearReadLabel,subst_shearReadWord]

theorem shearEncode_zero (q P m t W T h : PTm n) :
    Γ ⊢[PRAAx] shearEncode q P m t W T h zero zero ≐ zero :=
  (congrAdd (IPRA.zero_mul _) (rank_zero affineHomTest _)).eqTrans (IPRA.add_zero _)

theorem shearRead_zero (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le one q)
    (hc : Γ ⊢[PRAAx] constantShearCounts q P m t W T h) :
    Γ ⊢[PRAAx] shearReadLabel P m t W T zero ≐ zero ⋏ shearReadWord q P m t W T h zero ≐ zero := by
  have z := (shearEncode_spec hc (shearMove_zero m t W T h hp hq)).andE₂
  ipra_rw [shearEncode_zero q P m t W T h] at z using [subst_shearReadLabel,subst_shearReadWord]
  exact z

theorem shearSumIndex_zero (hp : Γ ⊢[PRAAx] le one P) (hq : Γ ⊢[PRAAx] le one q)
    (hc : Γ ⊢[PRAAx] constantShearCounts q P m t W T h)
    (ha : Γ ⊢[PRAAx] lt a (shearDegree q P m t W T)) :
    Γ ⊢[PRAAx] shearSumIndex q P m t W T h a zero ≐ a := by
  have z := shearRead_zero hp hq hc
  have x := shearRead_spec hc ha
  exact (shearEncode_eq q P m t W T h
    ((add_eq q m t (.eqRefl _) z.andE₁).eqTrans (add_zero hq x.andE₁.andE₁))
    ((add_eq P m t (.eqRefl _) z.andE₂).eqTrans (add_zero hp x.andE₁.andE₂.andE₁))).eqTrans x.andE₂

theorem shearSumIndex_spec (hp : Γ ⊢[PRAAx] le two P) (hq : Γ ⊢[PRAAx] le two q)
    (e : Γ ⊢[PRAAx] P ≐ h*q) (hc : Γ ⊢[PRAAx] constantShearCounts q P m t W T h)
    (ha : Γ ⊢[PRAAx] lt a (shearDegree q P m t W T))
    (hb : Γ ⊢[PRAAx] lt b (shearDegree q P m t W T)) :
    let c := shearSumIndex q P m t W T h a b
    let r := shearReadLabel P m t W T
    let z := shearReadWord q P m t W T h
    Γ ⊢[PRAAx] lt c (shearDegree q P m t W T) ⋏
      r c ≐ add q m t (r a) (r b) ⋏ z c ≐ add P m t (z a) (z b) :=
  shearEncode_spec hc (shearMove_add hp hq e (shearRead_spec hc ha).andE₁ (shearRead_spec hc hb).andE₁)

private theorem opposite_of_read (p m t : PTm n) (h : Γ ⊢[PRAAx] R ≐ S) :
    Γ ⊢[PRAAx] sub p m t zero R ≐ sub p m t zero S := by
  ipra_rw [h] using [subst_sub]

theorem shearNegIndex_spec (hp : Γ ⊢[PRAAx] le two P) (hq : Γ ⊢[PRAAx] le two q)
    (e : Γ ⊢[PRAAx] P ≐ h*q) (hc : Γ ⊢[PRAAx] constantShearCounts q P m t W T h)
    (ha : Γ ⊢[PRAAx] lt a (shearDegree q P m t W T)) :
    let c := shearNegIndex q P m t W T h a
    let r := shearReadLabel P m t W T
    let z := shearReadWord q P m t W T h
    Γ ⊢[PRAAx] lt c (shearDegree q P m t W T) ⋏
      r c ≐ sub q m t zero (r a) ⋏ z c ≐ sub P m t zero (z a) ⋏
      shearNegIndex q P m t W T h c ≐ a := by
  have x := shearRead_spec hc ha
  have y := shearMove_reverse hp hq e x.andE₁
  have c := shearEncode_spec hc y.andE₁
  have r := (opposite_of_read q m t c.andE₂.andE₁).eqTrans y.andE₂.andE₁
  have z := (opposite_of_read P m t c.andE₂.andE₂).eqTrans y.andE₂.andE₂
  exact ipra_and [c.andE₁,c.andE₂.andE₁,c.andE₂.andE₂,(shearEncode_eq q P m t W T h r z).eqTrans x.andE₂]

private theorem translate_back (hp : Γ ⊢[PRAAx] le one P) (hr : Γ ⊢[PRAAx] lt R (size P m t))
    (sum : Γ ⊢[PRAAx] X ≐ add P m t R S) (rev : Γ ⊢[PRAAx] Z ≐ sub P m t zero S) :
    Γ ⊢[PRAAx] add P m t X Z ≐ R :=
  ipra_chain [add_eq P m t sum rev, add_assoc _ _ _ _ _ hp,
    add_eq P m t (.eqRefl R) (add_sub_left S hp (zero_lt m t hp)), add_zero hp hr]

theorem shearSumIndex_return (hp : Γ ⊢[PRAAx] le two P) (hq : Γ ⊢[PRAAx] le two q)
    (e : Γ ⊢[PRAAx] P ≐ h*q) (hc : Γ ⊢[PRAAx] constantShearCounts q P m t W T h)
    (ha : Γ ⊢[PRAAx] lt a (shearDegree q P m t W T))
    (hb : Γ ⊢[PRAAx] lt b (shearDegree q P m t W T)) :
    let c := shearSumIndex q P m t W T h a b
    let d := shearNegIndex q P m t W T h b
    Γ ⊢[PRAAx] shearSumIndex q P m t W T h c d ≐ a := by
  have x := shearRead_spec hc ha
  have y := shearSumIndex_spec hp hq e hc ha hb
  have z := shearNegIndex_spec hp hq e hc hb
  exact (shearEncode_eq q P m t W T h
    (translate_back (le_trans Common.one_le_two hq) x.andE₁.andE₁ y.andE₂.andE₁ z.andE₂.andE₁)
    (translate_back (le_trans Common.one_le_two hp) x.andE₁.andE₂.andE₁ y.andE₂.andE₂ z.andE₂.andE₂.andE₁)).eqTrans x.andE₂

#print axioms shearMove_zero
#print axioms shearMove_add
#print axioms shearEncode_zero
#print axioms shearRead_zero
#print axioms shearSumIndex_zero
#print axioms shearSumIndex_spec
#print axioms shearNegIndex_spec
#print axioms shearSumIndex_return

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
