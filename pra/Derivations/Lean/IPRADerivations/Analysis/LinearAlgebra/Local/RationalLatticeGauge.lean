import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeOrder
import IPRADerivations.Analysis.Polynomials.Valuations.ExtendedRationalValuation

/-!
# Extended rational values of lattice depth

The gauge of X is depth(X)/d and the zero matrix has infinite gauge.
For integral matrices it recovers the entire filtration and satisfies
the ultrametric inequality. No irreducibility or rank hypothesis on
the coefficients is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalLatticeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open Polynomials.Valuations
open RationalBlockTriangular (matAdd zeroMat subst_zeroMat integralRect_zeroMat matMul_zero_left)
open RationalCyclicAction (power)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalMatrixValuation (nilpotentAt subst_nilpotentAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m W X Y Z r s t d u v z k : PTm n}

def valid (p W m d : PTm n) :=
  prime p ⋏ le one d ⋏ basis p W m ⋏ nilpotentAt p W m d
ipra_subst valid [subst_prime,subst_basis,subst_nilpotentAt]

def gauge (p W m d X : PTm n) :=
  let k := order p W m X d
  valIte (monus (height p X m*d) k) valInf (valFin k d)
ipra_subst gauge [subst_order,subst_height,subst_valIte,subst_valInf,subst_valFin]

/-- A valuation certificate allowing arbitrary representations of k/d. -/
def measured (p W m d X u k : PTm n) :=
  (valIsInf u ⋏ matEq X (zeroMat m m) m m) ⋎
    (valEq u (valFin k d) ⋏ depth p W m X k ⋏ neg (depth p W m X (succ k)))
ipra_subst measured [subst_valIsInf,subst_matEq,subst_zeroMat,subst_valEq,subst_valFin,
  subst_depth,neg]

theorem gauge_measured (a : Γ ⊢[PRAAx] valid p W m d) (x : Γ ⊢[PRAAx] integralRect p X m m) :
    Γ ⊢[PRAAx] measured p W m d X (gauge p W m d X) (order p W m X d) := by
  have q := order_spec a.andE₁ a.andE₂.andE₂.andE₁ a.andE₂.andE₂.andE₂ x
  ipra_cases q as [zeroCase,hit]
  · have c := valIte_zero valInf (valFin (order p W m X d) d)
      (monus_eq_zero_of_eq zeroCase.andE₁)
    exact .orI₁ (.andI ((valIsInf_congr c.eqSymm).impE valInf_isInf) zeroCase.andE₂)
  · have c := valIte_pos valInf (valFin (order p W m X d) d)
      (Common.one_le_monus_of_lt _ _ hit.andE₁)
    exact .orI₂ (.andI (valEq_of_eq c) hit.andE₂)

theorem zero_depth (W k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (zeroX : Γ ⊢[PRAAx] matEq X (zeroMat m m) m m) :
    Γ ⊢[PRAAx] depth p W m X k :=
  transfer hp zeroX (integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matMul_zero_left _ _ _ _) (integralRect_zeroMat _ _ _ hp))

theorem zero_inf (a : Γ ⊢[PRAAx] valid p W m d) (b : Γ ⊢[PRAAx] measured p W m d X u r)
    (zeroX : Γ ⊢[PRAAx] matEq X (zeroMat m m) m m) : Γ ⊢[PRAAx] valIsInf u := by
  ipra_cases b as [inf,fin] with [a,zeroX]
  · exact inf.andE₁
  · exact (fin.andE₂.andE₂.impE (zero_depth W (succ r) a.andE₁ zeroX)).botE _

theorem depth_of_le (a : Γ ⊢[PRAAx] valid p W m d)
    (b : Γ ⊢[PRAAx] measured p W m d X u r) (l : Γ ⊢[PRAAx] valLE (valFin k d) u) :
    Γ ⊢[PRAAx] depth p W m X k := by
  ipra_cases b as [inf,fin] with [l,a]
  · exact zero_depth _ _ a.andE₁ inf.andE₂
  · have h := valLE_valFin_elim a.andE₂.andE₁ a.andE₂.andE₁ (valLE_trans l fin.andE₁.andE₁)
    exact depth_mono a.andE₁ a.andE₂.andE₂.andE₁ fin.andE₂.andE₁
      (Common.mul_cancel_le a.andE₂.andE₁ (le_congr (mul_comm _ _) (mul_comm _ _) h))

theorem depth_of_lt (a : Γ ⊢[PRAAx] valid p W m d)
    (b : Γ ⊢[PRAAx] measured p W m d X u r) (l : Γ ⊢[PRAAx] valLT (valFin k d) u) :
    Γ ⊢[PRAAx] depth p W m X (succ k) := by
  ipra_cases b as [inf,fin] with [l,a]
  · exact zero_depth _ _ a.andE₁ inf.andE₂
  · have h := valLT_valFin_elim a.andE₂.andE₁ a.andE₂.andE₁ (valLT_of_lt_of_le l fin.andE₁.andE₁)
    exact depth_mono a.andE₁ a.andE₂.andE₂.andE₁ fin.andE₂.andE₁ (Order.lt_of_mul_lt_mul_right h)

theorem le_of_depth (a : Γ ⊢[PRAAx] valid p W m d)
    (b : Γ ⊢[PRAAx] measured p W m d X u r) (l : Γ ⊢[PRAAx] depth p W m X k) :
    Γ ⊢[PRAAx] valLE (valFin k d) u := by
  ipra_cases b as [inf,fin] with [l,a]
  · exact valLE_inf_right _ inf.andE₁
  · ipra_cases (lt_or_le r k) as [bad,ok] with [l,a,fin]
    · exact (fin.andE₂.andE₂.impE (depth_mono a.andE₁ a.andE₂.andE₂.andE₁ l bad)).botE _
    · exact valLE_trans (valLE_valFin _ _ _ _ a.andE₂.andE₁ a.andE₂.andE₁
        (mul_le_mul_right _ ok)) fin.andE₁.andE₂

theorem ultrametric (a : Γ ⊢[PRAAx] valid p W m d)
    (b : Γ ⊢[PRAAx] measured p W m d X u r)
    (c : Γ ⊢[PRAAx] measured p W m d Y v s)
    (e : Γ ⊢[PRAAx] measured p W m d Z z t)
    (op : Γ ⊢[PRAAx] matEq Z (matAdd X Y m m) m m ⋎ matEq Z (matSub X Y m m) m m) :
    Γ ⊢[PRAAx] valLE (valMin u v) z := by
  ipra_cases e as [inf,fin] with [a,b,c,op]
  · exact valLE_inf_right _ inf.andE₁
  · ipra_cases (valLE_or_valLT (valMin u v) z) as [yes,bad] with [a,b,c,op,fin]
    · exact yes
    · have h := valLT_of_le_of_lt fin.andE₁.andE₂ bad
      have x := depth_of_lt a b (valLT_of_lt_of_le h (valMin_le_left _ _))
      have y := depth_of_lt a c (valLT_of_lt_of_le h (valMin_le_right _ _))
      refine (fin.andE₂.andE₂.impE ?_).botE _
      ipra_cases op as [plus,minus] with [a,x,y]
      · exact transfer a.andE₁ plus (add a.andE₁ x y)
      · exact transfer a.andE₁ minus (sub a.andE₁ x y)

#print axioms gauge_measured
#print axioms depth_of_le
#print axioms le_of_depth
#print axioms ultrametric

end LeanProofs.IPRA.Analysis.RationalLatticeDivisibility
