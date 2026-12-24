import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBezoutLinks
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelNormConstruction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelDegreeGcd

/-! # A paired multiplication kernel has constant index on all full ideals

Use the Bézout witnesses to compute a single multiplier independent of
the input lattice. The gcd of its norm and m^d gives the index for
every full ideal, with no homothety or invertibility assumption on it. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
set_option maxHeartbeats 1600000
open RationalMatrixTraceAndProjectors (matSub subst_matSub)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B T S R m H I J L : PTm n}

def kernelMultiplier (E e d T S m H I : PTm n) :=
  let U := pencil E d T m H I
  let Z := powerValue E e d U (splitExponent E e d U m)
  pencil E d S m Z (matSub e Z d one)

ipra_subst kernelMultiplier [subst_pencil,subst_matSub,subst_powerValue,subst_splitExponent]

theorem kernel_degree_formula (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L) :
    Γ ⊢[PRAAx] kernelDegree E A d T m ≐
      gcd (pw m d) (norm E d (kernelMultiplier E e d T S m H I)) := by
  have c := ord.andE₁.andE₁
  have base := ord.andE₂.andE₁
  have ie := ord.andE₂.andE₂.andE₁
  have h := bezout_links c base ie pair
  have data := pair
  unfold kernelPair at data
  ipra_rcases data as ⟨it,is',ir,hm,st,_⟩
  exact kernel_degree_gcd ord a pair (norm_pair_of_links c base ie it is' ir hm st h.andE₁ h.andE₂)

theorem kernel_degree_uniform (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L) :
    Γ ⊢[PRAAx] kernelDegree E A d T m ≐ kernelDegree E B d T m :=
  (kernel_degree_formula ord a pair).eqTrans (kernel_degree_formula ord b pair).eqSymm

#print axioms subst_kernelMultiplier
#print axioms kernel_degree_formula
#print axioms kernel_degree_uniform

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
