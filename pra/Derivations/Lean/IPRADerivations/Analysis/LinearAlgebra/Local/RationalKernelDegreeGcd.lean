import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedKernelDegree
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelNormDivisor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelNormPair
import IPRADerivations.DiophantineNumberTheory.Divisibility.PairedDivisors

/-! # Computing a kernel index independently of the ideal class

A single norm certificate works on every full ideal. The two indices
divide the corresponding norms, and their product exhausts the part
of the norm product supported on the modulus. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (paired_divisors)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E e d D A B T S R m H I J L X Y U V G W : PTm n}

theorem kernel_degree_gcd (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (p : Γ ⊢[PRAAx] kernelNormPair E e d T S m X Y U V G W) :
    Γ ⊢[PRAAx] kernelDegree E A d T m ≐ gcd (pw m d) (norm E d X) := by
  have hm := pair.andE₂.andE₂.andE₂.andE₁
  have k := kernel_full ord a pair.andE₁ hm
  have h := paired_norms ord.andE₁.andE₁.andE₁ ord.andE₂.andE₁ ord.andE₂.andE₂.andE₁ hm p
  unfold kernelNormPair at p
  ipra_rcases p as ⟨ix,iy,iu,iv,_,_,tx,sy,_,_⟩
  exact paired_divisors (paired_degrees ord a pair) (pw_one_le hm d)
    (kernel_divides_norm ord a pair.andE₁ hm ix iu tx)
    (kernel_divides_norm ord k pair.andE₂.andE₁ hm iy iv sy) h.andE₁ h.andE₂

theorem kernel_degree_of_norm_pair (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (pair : Γ ⊢[PRAAx] kernelPair E e d T S R m H I J L)
    (p : Γ ⊢[PRAAx] kernelNormPair E e d T S m X Y U V G W) :
    Γ ⊢[PRAAx] kernelDegree E A d T m ≐ kernelDegree E B d T m :=
  (kernel_degree_gcd ord a pair p).eqTrans (kernel_degree_gcd ord b pair p).eqSymm

#print axioms kernel_degree_gcd
#print axioms kernel_degree_of_norm_pair

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
