import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerAssociation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixProducts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTensorPower

/-! # A row test on each tensor slot

Suppose D kills the insertion of C into any one of f slots. Applying
I − C successively at the slots then leaves D fixed. The final factor
of width B is untouched. Neither C nor D needs to be a projector. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalTensorPower

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat matMul_zero_left)
open RationalIndependentColumns (complement subst_complement)
open RationalKroneckerProduct (matKron subst_matKron matKron_id matKron_assoc matMul_matKron
  matKron_congr_matEq matKron_sub_left matKron_sub_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matMul_sub_right
  matSub_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D C l m f B j : PTm n}

/-- The middle index varies, with a choices before it and b choices after it. -/
def slotBlock (C a m b : PTm n) :=
  matKron (identityMat a) (matKron C (identityMat b) m m b b) a a (m*b) (m*b)

/-- The first slot is the most significant digit. The extra factor B
comes after all f digits. -/
def tensorSlot (C m f B j : PTm n) :=
  slotBlock C (pw m j) m (pw m (monus f (succ j))*B)

def killsSlots (D C l m f B : PTm n) :=
  let N := pw (Syn.shift m) (Syn.shift f)*Syn.shift B
  Fm.all (lt (var 0) (Syn.shift f) ⟶
    matEq (matMul (Syn.shift D)
      (tensorSlot (Syn.shift C) (Syn.shift m) (Syn.shift f) (Syn.shift B) (var 0))
      (Syn.shift l) N N)
      (zeroMat (Syn.shift l) N) (Syn.shift l) N)

/-- Apply I − C in the first j slots. -/
def slotPrefix (C m f B j : PTm n) :=
  let a := pw m j
  let b := pw m (monus f j)*B
  matKron (power (complement C m) m j) (identityMat b) a a b b

ipra_subst slotBlock [subst_matKron,subst_identityMat]
ipra_subst tensorSlot [subst_slotBlock,subst_ap2,PTm.subst_monus]
ipra_subst killsSlots [Syn.subst_shift,Syn.shift_subst,subst_matEq,subst_matMul,
  subst_tensorSlot,subst_zeroMat,subst_ap2]
ipra_subst slotPrefix [subst_matKron,subst_power,subst_complement,subst_identityMat,
  subst_ap2,PTm.subst_monus]

theorem killsSlots_at (h : Γ ⊢[PRAAx] killsSlots D C l m f B) (hj : Γ ⊢[PRAAx] lt j f) :
    let N := pw m f*B
    Γ ⊢[PRAAx] matEq (matMul D (tensorSlot C m f B j) l N N) (zeroMat l N) l N := by
  ipra_elim h at j with [hj] using [killsSlots,subst_matEq,subst_matMul,subst_tensorSlot,subst_zeroMat]

private theorem block_step (X C a m b : PTm n) :
    let N := a*(m*b)
    let V := matKron X (identityMat (m*b)) a a (m*b) (m*b)
    let W := matKron (matKron X (complement C m) a a m m) (identityMat b) (a*m) (a*m) b b
    Γ ⊢[PRAAx] matEq W (matSub V (matMul (slotBlock C a m b) V N N N) N N) N N := by
  intro N V W
  let K := matKron C (identityMat b) m m b b
  have eq : Γ ⊢[PRAAx] matEq (matKron (complement C m) (identityMat b) m m b b)
      (complement K (m*b)) (m*b) (m*b) :=
    matEq_trans (matKron_sub_left (identityMat m) C (identityMat b) m m b b)
      (matSub_congr_matEq (matKron_id m b) (matEq_refl K _ _))
  have prod : Γ ⊢[PRAAx] matEq (matMul (slotBlock C a m b) V N N N)
      (matKron X K a a (m*b) (m*b)) N N :=
    matEq_trans (matMul_matKron (identityMat a) K X (identityMat (m*b)) a a a (m*b) (m*b) (m*b))
      (matKron_congr_matEq (matMul_id_left X a a) (matMul_id_right K (m*b) (m*b)))
  exact ipra_chain matEq_trans [
    matEq_congr (.eqRefl _) (.eqRefl _) (mul_assoc a m b) (mul_assoc a m b)
      (matKron_assoc X (complement C m) (identityMat b) a a m b),
    matKron_congr_matEq (matEq_refl X a a) eq,
    matKron_sub_right X (identityMat (m*b)) K a a (m*b) (m*b),
    matSub_congr_matEq (matEq_refl V N N) (matEq_symm prod)]

theorem slotPrefix_zero (C m f B : PTm n) :
    let N := pw m f*B
    Γ ⊢[PRAAx] matEq (slotPrefix C m f B zero) (identityMat N) N N := by
  dsimp only [slotPrefix]
  ipra_rw [power_zero,pw_zero m,monus_zero f] using [subst_matEq,subst_matKron,subst_identityMat,subst_ap2]
  have h := matKron_id (Γ := Γ) one (pw m f*B)
  ipra_rw [one_mul (pw m f*B)] at h using [subst_matEq,subst_identityMat]
  exact h

theorem slotPrefix_succ (C m B : PTm n) (hj : Γ ⊢[PRAAx] lt j f) :
    let N := pw m f*B
    let V := slotPrefix C m f B j
    Γ ⊢[PRAAx] matEq (slotPrefix C m f B (succ j))
      (matSub V (matMul (tensorSlot C m f B j) V N N N) N N) N N := by
  have tail : Γ ⊢[PRAAx] pw m (monus f j)*B ≐ m*(pw m (monus f (succ j))*B) :=
    (congrMul ((congrAp2 powF (Common.monus_succ_of_lt hj) (.eqRefl m)).eqTrans
      ((pw_succ _ _).eqTrans (mul_comm _ _))) (.eqRefl B)).eqTrans (mul_assoc _ _ _)
  have split := (congrAp2 powF (eq_add_of_le (le_of_lt hj)) (.eqRefl m)).eqTrans (pw_add _ _ _)
  have size := ((congrMul split (.eqRefl B)).eqTrans (mul_assoc _ _ _)).eqTrans
    (congrMul (.eqRefl _) tail)
  dsimp only [slotPrefix,tensorSlot]
  ipra_rw [power_succ,pw_succ m j,tail,size] using
    [subst_matEq,subst_matSub,subst_matMul,subst_matKron,subst_identityMat,subst_slotBlock]
  exact block_step _ _ _ _ _

private theorem advance {X Y E N : PTm n}
    (step : Γ ⊢[PRAAx] matEq Y (matSub X (matMul E X N N N) N N) N N)
    (kill : Γ ⊢[PRAAx] matEq (matMul D E l N N) (zeroMat l N) l N)
    (prev : Γ ⊢[PRAAx] matEq (matMul D X l N N) D l N) :
    Γ ⊢[PRAAx] matEq (matMul D Y l N N) D l N :=
  ipra_chain matEq_trans [matMul_congr_right D l N N step, matMul_sub_right _ _ _ _ _ _,
    matSub_congr_matEq prev (matEq_trans (matMul_replace_left X N kill) (matMul_zero_left _ _ _ _)),
    matSub_zero_right _ _ _]

theorem slotPrefix_fixed (h : Γ ⊢[PRAAx] killsSlots D C l m f B) (hj : Γ ⊢[PRAAx] le j f) :
    let N := pw m f*B
    Γ ⊢[PRAAx] matEq (matMul D (slotPrefix C m f B j) l N N) D l N := by
  dsimp only
  ipra_binduct_upto j using [subst_matEq,subst_matMul,subst_slotPrefix,subst_ap2]
  · exact matEq_trans (matMul_congr_right D l _ _ (slotPrefix_zero C m f B)) (matMul_id_right _ _ _)
  · ipra_step [ih,hk] with [h,hj] using
      [subst_matEq,subst_matMul,subst_slotPrefix,subst_killsSlots,subst_ap2]
    have bound := lt_of_lt_of_le hk hj
    exact advance (slotPrefix_succ _ _ _ bound) (killsSlots_at h bound) ih

theorem fixed_of_killsSlots (h : Γ ⊢[PRAAx] killsSlots D C l m f B) :
    let N := pw m f*B
    Γ ⊢[PRAAx] matEq (matMul D (matKron (power (complement C m) m f)
      (identityMat B) (pw m f) (pw m f) B B) l N N) D l N := by
  have e := slotPrefix_fixed h (le_refl f)
  dsimp only [slotPrefix] at e
  ipra_rw [monus_self f,pw_zero m,one_mul B] at e using
    [subst_matEq,subst_matMul,subst_matKron,subst_identityMat,subst_ap2]
  exact e

#print axioms killsSlots_at
#print axioms slotPrefix_succ
#print axioms fixed_of_killsSlots

end LeanProofs.IPRA.Analysis.RationalTensorPower
