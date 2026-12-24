import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOverorderData
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeActionTransport

/-! # Viewing an ideal in the original coordinates

An old integral element X has C X in G. Use those coordinates
for its action on B, then transport the result to G B. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 970000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (chain_full latticeMem subst_latticeMem columnsIn subst_columnsIn
  product_of_code_zero transport_columns)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_mul integer_regular)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalNegacyclic (integer_standard)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A C G X Y T U B m j k : PTm n}

theorem over_old_action (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hc : Γ ⊢[PRAAx] le one C)
    (unit : Γ ⊢[PRAAx] latticeMem A d (scaleMat (natCode C) e d one))
    (b : Γ ⊢[PRAAx] fullIdeal (overTable E (stage E A d C d) d C) B d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) :
    let G := stage E A d C d
    let M := matMul G B d d d
    Γ ⊢[PRAAx] columnsIn M (multiplied E M d X) d d := by
  have f := stage_full ord a hc (le_refl d)
  have g := chain_full f.andE₁ f.andE₂ b.andE₁ b.andE₂.andE₁
  have s := product_of_code_zero f.andE₁ f.andE₂ (integer_scale C ix) (stabilizer_contains ord a hc ix)
  have act := action_data (stabilizer_order ord a hc unit) b s.andE₁
  have eq := over_scalar ord f.andE₁ f.andE₂ hc (stabilizer_closure ord a hc unit) (matEq_symm s.andE₂)
  exact transport_columns g.andE₁ g.andE₂ ord.andE₂.andE₂.andE₂.andE₂
    (integer_mul (integer_regular ord.andE₂.andE₁ ix) g.andE₁) act.andE₁ (matEq_refl _ _ _) eq act.andE₂

theorem over_ideal (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hc : Γ ⊢[PRAAx] le one C)
    (unit : Γ ⊢[PRAAx] latticeMem A d (scaleMat (natCode C) e d one))
    (b : Γ ⊢[PRAAx] fullIdeal (overTable E (stage E A d C d) d C) B d) :
    Γ ⊢[PRAAx] fullIdeal E (matMul (stage E A d C d) B d d d) d := by
  have f := stage_full ord a hc (le_refl d)
  have g := chain_full f.andE₁ f.andE₂ b.andE₁ b.andE₂.andE₁
  refine .andI g.andE₁ (.andI g.andE₂ ?_)
  unfold stableLattice
  ipra_enter [hj] with [ord,a,hc,unit,b] using [subst_orderData,subst_fullIdeal,
    subst_latticeMem,subst_scaleMat,subst_natCode,subst_overTable,subst_stage,
    subst_columnsIn,subst_matMul,subst_basisAction]
  exact over_old_action ord a hc unit b (integer_standard hj)

#print axioms over_old_action
#print axioms over_ideal

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
