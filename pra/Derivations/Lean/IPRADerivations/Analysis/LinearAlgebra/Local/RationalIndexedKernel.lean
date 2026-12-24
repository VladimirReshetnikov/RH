import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowRecovery
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRowMaps

/-! # Kernel operations on consecutively numbered rows

Read the two coordinates, act on them and take the rank of the
resulting position. The cutoff test will determine when the computed
rank is an occupied product. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D v r i k : PTm n}

def indexPush (E e d D T S m v r : PTm n) :=
  let i := indexClass E e d D v r
  let k := indexWord E e d D v r
  rowIndex E e d D v (kernelAddress E e d D S m i) (classPush E e d D T S m v i k)

def indexPull (E e d D T m v r : PTm n) :=
  let i := indexClass E e d D v r
  let k := indexWord E e d D v r
  rowIndex E e d D v (kernelAddress E e d D T m i) (classPull E e d D T m v i k)

def indexTest (E e d D T m v r : PTm n) :=
  rowTest E e d D T m v (indexClass E e d D v r) (indexWord E e d D v r)

ipra_subst indexPush {a} [subst_indexClass,subst_indexWord,subst_rowIndex,subst_kernelAddress,
  subst_classPush]
ipra_subst indexPull {a} [subst_indexClass,subst_indexWord,subst_rowIndex,subst_kernelAddress,
  subst_classPull]
ipra_subst indexTest {a} [subst_indexClass,subst_indexWord,subst_rowTest]

theorem indexPush_at (T S m : PTm n) (hi : Γ ⊢[PRAAx] indexClass E e d D v r ≐ i)
    (hk : Γ ⊢[PRAAx] indexWord E e d D v r ≐ k) :
    Γ ⊢[PRAAx] indexPush E e d D T S m v r ≐
      rowIndex E e d D v (kernelAddress E e d D S m i) (classPush E e d D T S m v i k) := by
  dsimp only [indexPush]
  ipra_rw [hi,hk] using [subst_rowIndex,subst_kernelAddress,subst_classPush]

theorem indexPull_at (T m : PTm n) (hi : Γ ⊢[PRAAx] indexClass E e d D v r ≐ i)
    (hk : Γ ⊢[PRAAx] indexWord E e d D v r ≐ k) :
    Γ ⊢[PRAAx] indexPull E e d D T m v r ≐
      rowIndex E e d D v (kernelAddress E e d D T m i) (classPull E e d D T m v i k) := by
  dsimp only [indexPull]
  ipra_rw [hi,hk] using [subst_rowIndex,subst_kernelAddress,subst_classPull]

theorem indexTest_at (T m : PTm n) (hi : Γ ⊢[PRAAx] indexClass E e d D v r ≐ i)
    (hk : Γ ⊢[PRAAx] indexWord E e d D v r ≐ k) :
    Γ ⊢[PRAAx] Fm.iff (indexTest E e d D T m v r) (rowTest E e d D T m v i k) := by
  unfold indexTest
  ipra_rw [hi,hk] using [subst_rowTest]
  exact .iffI (.impI Prf.hyp0) (.impI Prf.hyp0)

#print axioms subst_indexPush
#print axioms subst_indexPull
#print axioms subst_indexTest
#print axioms indexPush_at
#print axioms indexPull_at
#print axioms indexTest_at

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
