import IPRADerivations.Algebra.FiniteFields.Words.PaddedDegree
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OppositeOrderSquare

/-! # Even field degrees admitting a root of prescribed order

Twice the order of p always works for a unit. If a dyadic divisor
of the period misses p+1, the order of −p itself works. The test
allows another computation to choose the same degree on this branch. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p H j L : PTm n}

def evenExtension (p H c : PTm n) :=
  le two c ⋏ dvd H (size p c) ⋏ dvd two c

ipra_subst evenExtension [subst_size,dvd,rem,subst_ap2]

theorem padded_even_extension (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] le one H)
    (nd : Γ ⊢[PRAAx] neg (dvd p H)) :
    Γ ⊢[PRAAx] evenExtension p H (paddedDegree p H two) := by
  have ext := padded_degree_of_unit hp hH nd Common.one_le_two
  exact .andI ext.andE₁ (.andI ext.andE₂ (dvd_of_multiple (mul_comm (Order.ord p H) two)))

theorem opposite_even_extension (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] le one H)
    (nd : Γ ⊢[PRAAx] neg (dvd p H))
    (small : Γ ⊢[PRAAx] neg (dvd (pw two j) (p+one))) (large : Γ ⊢[PRAAx] dvd (pw two j) H) :
    Γ ⊢[PRAAx] evenExtension p H (OppositeOrder.order p H) := by
  have cop := gcd_prime hp nd
  have even := OppositeOrder.dyadic_even hH cop small large
  have pos : Γ ⊢[PRAAx] le one (OppositeOrder.order p H) := Common.one_le_succ _
  have div := OppositeOrder.dvd_norm_sub_one (le_trans Common.one_le_two hp.andE₁) hH cop even
  exact .andI (dvd_le_of_pos even (Common.pos_of_one_le pos)) (.andI div even)

def testedDegree (p H L : PTm n) :=
  let bit := eqb (rem (p+one) L) zero
  bit*paddedDegree p H two + monus one bit*OppositeOrder.order p H

ipra_subst testedDegree [subst_paddedDegree,OppositeOrder.subst_order,subst_eqb,rem,subst_ap2]

theorem tested_degree_of_dvd (H : PTm n) (hit : Γ ⊢[PRAAx] dvd L (p+one)) :
    Γ ⊢[PRAAx] testedDegree p H L ≐ paddedDegree p H two := by
  dsimp only [testedDegree]
  ipra_rw [eqb_of_eq hit,one_mul,monus_self,zero_mul,add_zero]

theorem tested_degree_of_miss (H : PTm n) (miss : Γ ⊢[PRAAx] neg (dvd L (p+one))) :
    Γ ⊢[PRAAx] testedDegree p H L ≐ OppositeOrder.order p H := by
  dsimp only [testedDegree]
  ipra_rw [eqb_of_ne miss,zero_mul,monus_zero,one_mul,zero_add]

theorem tested_even_extension (hp : Γ ⊢[PRAAx] prime p) (hH : Γ ⊢[PRAAx] le one H)
    (nd : Γ ⊢[PRAAx] neg (dvd p H)) (large : Γ ⊢[PRAAx] dvd (pw two j) H) :
    Γ ⊢[PRAAx] evenExtension p H (testedDegree p H (pw two j)) := by
  ipra_cases (eq_or_ne (rem (p+one) (pw two j)) zero) as [hit,miss] with [hp,hH,nd,large]
  · ipra_rw [tested_degree_of_dvd H hit] using [subst_evenExtension]
    exact padded_even_extension hp hH nd
  ipra_rw [tested_degree_of_miss H miss] using [subst_evenExtension]
  exact opposite_even_extension hp hH nd miss large

#print axioms padded_even_extension
#print axioms opposite_even_extension
#print axioms tested_degree_of_dvd
#print axioms tested_degree_of_miss
#print axioms tested_even_extension

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
