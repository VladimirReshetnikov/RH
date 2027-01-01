import IPRADerivations.Foundations.FilteredThreeGroups

/-! # Reading the two tests at an index in the grouped order

The first test takes priority. On the remainder of the list the
second test decides the split between the last two groups. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Foundations.FilteredEnumeration

open_ipra
open FilteredEnumerationCode (sel_congr)
open MasterCertificate (entry_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i i' : PTm n}
  (K F G : PTm 2) (N x y z : PTm n)

theorem three_label_congr (eq : Γ ⊢[PRAAx] i ≐ i') :
    Γ ⊢[PRAAx] threeLabel K F G N x y z i ≐ threeLabel K F G N x y z i' :=
  sel_congr K (entry_congr (.eqRefl _) eq) (.eqRefl _) (.eqRefl _)

theorem first_test (hi : Γ ⊢[PRAAx] lt i (rank (keepNonzero K F) N (pairT x y))) :
    Γ ⊢[PRAAx] neg (inst2 F (threeLabel K F G N x y z i) y ≐ zero) := by
  ipra_rw [three_first K F G N x y z hi] using [subst_inst2]
  exact (of_keepNonzero (sel_spec _ hi).andE₂.andE₁).andE₂

theorem middle_test :
    let p := rank (keepNonzero K F) N (pairT x y)
    let q := rank (keepNonzero (keepZero K F) G) N (pairT (pairT x y) z)
    let a := threeLabel K F G N x y z i
    (Γ ⊢[PRAAx] le p i) → (Γ ⊢[PRAAx] lt i (p+q)) →
    (Γ ⊢[PRAAx] (inst2 F a y ≐ zero) ⋏ neg (inst2 G a z ≐ zero)) := by
  intro p q a lo hi
  have eq := eq_add_of_le lo
  have bound := Order.lt_of_add_lt_add_left (lt_congr eq (.eqRefl _) hi)
  have read := (three_label_congr K F G N x y z eq).eqTrans (three_middle K F G N x y z bound)
  have s := of_keepNonzero (sel_spec _ bound).andE₂.andE₁
  dsimp only [a]
  ipra_rw [read] using [subst_inst2]
  exact .andI (of_keepZero s.andE₁).andE₂ s.andE₂

theorem last_test (hi : Γ ⊢[PRAAx] lt i (rank K N x)) :
    let p := rank (keepNonzero K F) N (pairT x y)
    let q := rank (keepNonzero (keepZero K F) G) N (pairT (pairT x y) z)
    let a := threeLabel K F G N x y z i
    (Γ ⊢[PRAAx] le (p+q) i) →
    (Γ ⊢[PRAAx] (inst2 F a y ≐ zero) ⋏ (inst2 G a z ≐ zero)) := by
  intro p q a lo
  let r := rank (keepZero (keepZero K F) G) N (pairT (pairT x y) z)
  have size : Γ ⊢[PRAAx] rank K N x ≐ p+(q+r) :=
    (size_split K F N x y).eqTrans
      (congrAdd (.eqRefl p) (size_split (keepZero K F) G N (pairT x y) z))
  have eq := (eq_add_of_le lo).eqTrans (add_assoc p q _)
  have bound := Order.lt_of_add_lt_add_left (Order.lt_of_add_lt_add_left (lt_congr eq size hi))
  have read := (three_label_congr K F G N x y z eq).eqTrans (three_last K F G N x y z bound)
  have s := of_keepZero (sel_spec _ bound).andE₂.andE₁
  dsimp only [a]
  ipra_rw [read] using [subst_inst2]
  exact .andI (of_keepZero s.andE₁).andE₂ s.andE₂

#print axioms three_label_congr
#print axioms first_test
#print axioms middle_test
#print axioms last_test

end LeanProofs.IPRA.Foundations.FilteredEnumeration
