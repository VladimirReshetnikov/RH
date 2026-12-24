import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRow
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelSource
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSubidealRowInverse

/-! # Multiplication and division on words of the class table

From the source i, the complementary multiplier S determines the
target address. From the target j, T determines the source. In both
directions the subideal is the T-kernel in the target lattice. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem subst_latticeMem)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E e d D A T S R m H I J L v i j k l : PTm n}

def classPush (E e d D T S m v i k : PTm n) :=
  let B := classBasis d D i
  let C := classBasis d D (kernelAddress E e d D S m i)
  pushRow E e d D (idealKernel E C d T m) B C v k

def classPull (E e d D T m v j l : PTm n) :=
  let B := classBasis d D (kernelAddress E e d D T m j)
  let C := classBasis d D j
  pullRow E e d D (idealKernel E C d T m) B C v l

def rowTest (E e d D T m v j l : PTm n) :=
  let C := classBasis d D j
  latticeMem (idealKernel E C d T m) d (blockValue e d D C v l)

ipra_subst classPush {a} [subst_pushRow,subst_idealKernel,subst_classBasis,subst_kernelAddress]
ipra_subst classPull {a} [subst_pullRow,subst_idealKernel,subst_classBasis,subst_kernelAddress]
ipra_subst rowTest {a} [subst_latticeMem,subst_idealKernel,subst_classBasis,subst_blockValue]

theorem classPush_at (T v k : PTm n) (h : Γ ⊢[PRAAx] kernelAddress E e d D S m i ≐ j) :
    let B := classBasis d D i
    let C := classBasis d D j
    Γ ⊢[PRAAx] classPush E e d D T S m v i k ≐
      pushRow E e d D (idealKernel E C d T m) B C v k := by
  dsimp only [classPush]
  ipra_rw [h] using [subst_pushRow,subst_idealKernel,subst_classBasis]

theorem classPull_at (v l : PTm n) (h : Γ ⊢[PRAAx] kernelAddress E e d D T m j ≐ i) :
    let B := classBasis d D i
    let C := classBasis d D j
    Γ ⊢[PRAAx] classPull E e d D T m v j l ≐
      pullRow E e d D (idealKernel E C d T m) B C v l := by
  dsimp only [classPull]
  ipra_rw [h] using [subst_pullRow,subst_idealKernel,subst_classBasis]

#print axioms subst_classPush
#print axioms subst_classPull
#print axioms subst_rowTest
#print axioms classPush_at
#print axioms classPull_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
