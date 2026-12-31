import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeSeparation

/-! # Reading a residue kernel on a coordinate column

For a regular operator its value on the algebra unit determines the
whole operator. Any integral representative of that column modulo p
can therefore be used in the ideal membership test.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect integer_mul integer_regular integral_of_integer)
open RationalIntegralRepresentation (orderData residuePlace idealKernel order_kernel_iff integer_product)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (algCoords regRep inRegAlg inRegAlg_regRep inRegAlg_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a h D T X Z : PTm n}

theorem vanishes_iff_member (hp : Γ ⊢[PRAAx] prime p)
    (ord : Γ ⊢[PRAAx] orderData E a h D) (w : Γ ⊢[PRAAx] residuePlace E h p T)
    (rx : Γ ⊢[PRAAx] inRegAlg E a h X) (iz : Γ ⊢[PRAAx] integerRect Z h one)
    (lift : Γ ⊢[PRAAx] modAt p one (algCoords X a h) Z h one) :
    Γ ⊢[PRAAx] Fm.iff (vanishes p E h T X h) (latticeMem (idealKernel E (identityMat h) h T p) h Z) := by
  have base := ord.andE₂.andE₁
  have alg := ord.andE₁.andE₁.andE₁
  have reg := inRegAlg_mul alg (inRegAlg_regRep E a h T alg) rx
  have unit := integral_of_integer hp ord.andE₂.andE₂.andE₁
  have kernel := order_kernel_iff ord (le_trans Common.one_le_two hp.andE₁) w.andE₁ iz
  have border := border_iff_bound hp ord.andE₂.andE₂.andE₂.andE₂ (integer_product base w.andE₁ iz)
  have mem := Prf.iffTrans kernel border
  have diff := transAt hp (eqAt hp (matMul_assoc (regRep E h T) X a h h h one))
    (leftAt hp (integral_of_integer hp (integer_regular base w.andE₁)) lift)
  refine .iffI ?_ ?_
  · ipra_enter [hit] with [hp,mem,diff,unit]
    exact mem.iffMpr (transfer hp (integral_right hp hit unit) diff)
  · ipra_enter [hit] with [hp,mem,diff,base,reg]
    exact regular_bound hp base reg (from_difference hp diff (mem.iffMp hit))

theorem vanishes_iff_coords (hp : Γ ⊢[PRAAx] prime p)
    (ord : Γ ⊢[PRAAx] orderData E a h D) (w : Γ ⊢[PRAAx] residuePlace E h p T)
    (rx : Γ ⊢[PRAAx] inRegAlg E a h X) (ix : Γ ⊢[PRAAx] integerRect X h h) :
    Γ ⊢[PRAAx] Fm.iff (vanishes p E h T X h)
      (latticeMem (idealKernel E (identityMat h) h T p) h (algCoords X a h)) :=
  vanishes_iff_member hp ord w rx (integer_mul ix ord.andE₂.andE₂.andE₁) (eqAt hp (matEq_refl _ _ _))

#print axioms vanishes_iff_member
#print axioms vanishes_iff_coords

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
