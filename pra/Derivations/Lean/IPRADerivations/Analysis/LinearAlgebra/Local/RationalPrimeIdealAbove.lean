import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelScaledUnit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeKernelFormula

/-! # From a residue annihilator to a prime ideal above p

The kernel contains the unit scaled by p. The unit itself cannot belong
to the kernel because it preserves the given nonzero residue. -/

set_option autoImplicit false
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem subst_latticeMem)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalMatrixAlgebra (identityMat subst_identityMat)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (algMul subst_algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E a h D T : PTm n}

def primeIdealTest (E h K X Y : PTm n) :=
  integerRect X h one ⟶ integerRect Y h one ⟶ neg (latticeMem K h X) ⟶
    latticeMem K h (algMul E h X Y) ⟶ latticeMem K h Y

ipra_subst primeIdealTest [subst_integerRect,subst_latticeMem,subst_algMul]

def primeIdealAbove (E a h p K : PTm n) :=
  let s := fun t : PTm n => Syn.shift (Syn.shift t)
  fullIdeal E K h ⋏ latticeMem K h (scaleMat (natCode p) a h one) ⋏
    neg (latticeMem K h a) ⋏ Fm.all (Fm.all (primeIdealTest (s E) (s h) (s K) (var 1) (var 0)))

ipra_subst primeIdealAbove [subst_fullIdeal,subst_latticeMem,subst_scaleMat,subst_natCode,
  subst_primeIdealTest]

theorem prime_ideal_above (ord : Γ ⊢[PRAAx] orderData E a h D)
    (hp : Γ ⊢[PRAAx] le one p) (w : Γ ⊢[PRAAx] residuePlace E h p T) :
    Γ ⊢[PRAAx] primeIdealAbove E a h p (idealKernel E (identityMat h) h T p) := by
  have it := w.andE₁
  have ia := ord.andE₂.andE₂.andE₁
  have full := order_ideal ord
  have scaled := kernel_scaled_unit ord full hp it (order_member ord it)
    (order_member ord (integer_scale p ia))
  refine .andI (kernel_full ord full it hp) (.andI scaled (.andI ?_ ?_))
  · have nz := w.andE₂.andE₁
    ipra_enter [hit] with [ord,hp,nz,it,ia]
    exact nz.impE (residue_equal ord.andE₂.andE₂.andE₂.andE₂ hp
      (integer_product ord.andE₂.andE₁ it ia) it (unit_multiple_key ord hp it)
      ((order_kernel_iff ord hp it ia).iffMp hit))
  · simp only [Syn.shift,subst_idealKernel,subst_identityMat]
    exact w.andE₂.andE₂

#print axioms subst_primeIdealTest
#print axioms subst_primeIdealAbove
#print axioms prime_ideal_above

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
