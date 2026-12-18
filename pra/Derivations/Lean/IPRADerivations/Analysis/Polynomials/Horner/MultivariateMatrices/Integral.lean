import IPRADerivations.Analysis.Polynomials.Horner.MultivariateMatrices.Slices
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeTransfer

/-!
# Local integrality and valuation of a multivariate slice

Integral coefficients and points give integral matrix evaluations
and an integral univariate slice. The slice identity therefore
preserves the lattice gauge, including the zero case.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open Polynomials.Valuations (valEq)
open RationalBlockTriangular (integralRect_zeroMat integralRect_matAdd)
open RationalGreedySubspaceSelection (matSum matSum_zero matSum_succ subst_matSum wellFormedRect_matSum)
open RationalLatticeDivisibility (valid gauge gauge_congr)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m P X Y K N s k i W d : PTm n}

def integralPolynomial (p m P K : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    integralRect (Syn.shift p) (coefficient (Syn.shift P) (var 0)) (Syn.shift m) (Syn.shift m))
ipra_subst integralPolynomial [subst_integralRect,subst_coefficient,Syn.subst_shift,Syn.shift_subst]

theorem coefficient_integral (c : Γ ⊢[PRAAx] integralPolynomial p m P K)
    (hi : Γ ⊢[PRAAx] lt i K) : Γ ⊢[PRAAx] integralRect p (coefficient P i) m m := by
  ipra_elim c at i with [hi] using [integralPolynomial,subst_integralRect,subst_coefficient]

theorem terms_integral (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] integralPolynomial p m P K) (a : Γ ⊢[PRAAx] integralPoint p m X s) :
    Γ ⊢[PRAAx] integral terms p m K (data m P X s k) := by
  unfold integral
  ipra_enter [hi] with [hp,c,a] using [subst_prime,subst_integralPolynomial,subst_integralPoint,
    subst_integralRect,subst_data,subst_inst2]
  ipra_rw [terms_at] using [subst_integralRect]
  exact monomial_integral _ _ hp (coefficient_integral c hi) a

theorem slice_integral (N k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] integralPolynomial p m P K) (a : Γ ⊢[PRAAx] integralPoint p m X s) :
    Γ ⊢[PRAAx] integral input p m N (slice m P X s K N k) :=
  Sparse.collect_integral _ _ hp (terms_integral k hp c a)

theorem sum_integral {F : PTm 2} (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] integral F p m K X) :
    Γ ⊢[PRAAx] integralRect p (matSum F K X m) m m := by
  ipra_binduct_upto K using [subst_integralRect,subst_matSum]
  · exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matSum _ _ _ _)
      (matSum_zero _ _ _) (integralRect_zeroMat _ _ _ hp)
  · ipra_step [ih,hi] with [hp,a] using [subst_prime,subst_integral,subst_integralRect,subst_matSum]
    exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matSum _ _ _ _)
      (matSum_succ _ _ _ _) (integralRect_matAdd _ _ _ _ _ hp ih (integral_at a hi))

theorem value_integral (hp : Γ ⊢[PRAAx] prime p)
    (c : Γ ⊢[PRAAx] integralPolynomial p m P K) (a : Γ ⊢[PRAAx] integralPoint p m X s) :
    Γ ⊢[PRAAx] integralRect p (value m P X s K) m m :=
  sum_integral hp (terms_integral s hp c a)

theorem gauge_slice (v : Γ ⊢[PRAAx] valid p W m d) (hN : Γ ⊢[PRAAx] le one N)
    (b : Γ ⊢[PRAAx] bounded P s K N) (c : Γ ⊢[PRAAx] integralPolynomial p m P K)
    (x : Γ ⊢[PRAAx] integralPoint p m X s) (y : Γ ⊢[PRAAx] integralPoint p m Y s)
    (a : Γ ⊢[PRAAx] outside X Y s k) (l : Γ ⊢[PRAAx] later m Y s k)
    (hk : Γ ⊢[PRAAx] lt k s) :
    Γ ⊢[PRAAx] valEq (gauge p W m d (value m P Y s K))
      (gauge p W m d (point m N (slice m P X s K N k) (entry Y k) N)) :=
  by
    have f := slice_integral N k v.andE₁ c x
    have q := point_integral N v.andE₁ hN (integralPoint_at y hk) f
    have e := value_slice hN b a l hk
    exact gauge_congr v (value_integral v.andE₁ c y) q e

#print axioms coefficient_integral
#print axioms terms_integral
#print axioms slice_integral
#print axioms sum_integral
#print axioms value_integral
#print axioms gauge_slice

end LeanProofs.IPRA.Analysis.RationalMatrixHorner.Multivariate
