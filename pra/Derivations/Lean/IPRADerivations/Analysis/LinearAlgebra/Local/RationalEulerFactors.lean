import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeUnitDistance
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeGaugeExact
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicInverse
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicIntegral

/-!
# A pair of local Euler factors in a cyclotomic block

Let A and Q be units and V the inverse of A. Suppose A is close
to B and Q is close to I, at precision strictly greater than
v(B−I). Then I−AX and I−VX both have valuation v(B−I) for every
integer power X of Q. Their product in a primitive cyclotomic
block has valuation exactly twice this value.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalLocalEuler

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open Polynomials.Valuations
open RationalCyclicAction (difference subst_difference difference_integral commutes commute_difference
  commute_inverse commute_power commute_mul flip)
open RationalCyclotomicLattice (action localValue valid_of_action localValue_mul)
open RationalLatticeDivisibility (valid gauge distance distance_move distance_symm distance_times
  distance_inverse signedPower signedPower_integral distance_signedPower)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p W m d U H A V B Q R X M : PTm n}

theorem shifted_value (a : Γ ⊢[PRAAx] valid p W m d)
    (x : Γ ⊢[PRAAx] integralRect p X m m) (b : Γ ⊢[PRAAx] integralRect p A m m)
    (lt : Γ ⊢[PRAAx] valLT (distance p W m d A (identityMat m)) M)
    (small : Γ ⊢[PRAAx] valLE M (distance p W m d X (identityMat m))) :
    Γ ⊢[PRAAx] valEq (gauge p W m d (difference (matMul A X m m m) m))
      (distance p W m d A (identityMat m)) := by
  have z := integralRect_identityMat p m a.andE₁
  have s := distance_symm a z b
  exact valEq_trans (distance_move a z b (integralRect_matMul _ _ _ _ _ _ a.andE₁ b x)
    (valLT_of_lt_of_le (valLT_of_le_of_lt s.andE₁ lt) (valLE_trans small (distance_times a b x)))) s

theorem both_values (a : Γ ⊢[PRAAx] valid p W m d)
    (v : Γ ⊢[PRAAx] unimodular p A V m) (b : Γ ⊢[PRAAx] integralRect p B m m)
    (x : Γ ⊢[PRAAx] integralRect p X m m) (lt : Γ ⊢[PRAAx] valLT (distance p W m d B (identityMat m)) M)
    (near : Γ ⊢[PRAAx] valLE M (distance p W m d A B))
    (small : Γ ⊢[PRAAx] valLE M (distance p W m d X (identityMat m))) :
    let t := distance p W m d B (identityMat m)
    Γ ⊢[PRAAx] valEq (gauge p W m d (difference (matMul A X m m m) m)) t ⋏
      valEq (gauge p W m d (difference (matMul V X m m m) m)) t := by
  have z := integralRect_identityMat p m a.andE₁
  have e := distance_symm a z b
  have r := valEq_trans (distance_symm a v.andE₁ z) (valEq_trans
    (distance_move a z b v.andE₁ (valLT_of_lt_of_le (valLT_of_le_of_lt e.andE₁ lt) near)) e)
  have s := valEq_trans (valEq_symm (distance_inverse a v)) r
  exact .andI (valEq_trans (shifted_value a x v.andE₁ (valLT_of_le_of_lt r.andE₁ lt) small) r)
    (valEq_trans (shifted_value a x v.andE₂.andE₁ (valLT_of_le_of_lt s.andE₁ lt) small) s)

def pair (A V m X : PTm n) :=
  matMul (difference (matMul A X m m m) m) (difference (matMul V X m m m) m) m m m
ipra_subst pair [subst_matMul,subst_difference]

theorem pair_integral (hp : Γ ⊢[PRAAx] prime p) (v : Γ ⊢[PRAAx] unimodular p A V m)
    (x : Γ ⊢[PRAAx] integralRect p X m m) : Γ ⊢[PRAAx] integralRect p (pair A V m X) m m :=
  integralRect_matMul _ _ _ _ _ _ hp
    (difference_integral _ _ _ hp (integralRect_matMul _ _ _ _ _ _ hp v.andE₁ x))
    (difference_integral _ _ _ hp (integralRect_matMul _ _ _ _ _ _ hp v.andE₂.andE₁ x))

theorem central_inverse (v : Γ ⊢[PRAAx] unimodular p A V m) (c : Γ ⊢[PRAAx] commutes A W m) :
    Γ ⊢[PRAAx] commutes V W m :=
  flip (commute_inverse (flip c) v.andE₂.andE₂.andE₁ v.andE₂.andE₂.andE₂)

theorem central_signedPower (k l : PTm n) (q : Γ ⊢[PRAAx] unimodular p Q R m)
    (c : Γ ⊢[PRAAx] commutes Q W m) :
    Γ ⊢[PRAAx] commutes (signedPower Q R m k l) W m :=
  flip (commute_mul (commute_power k (flip c)) (commute_power l (flip (central_inverse q c))))

theorem central_difference (c : Γ ⊢[PRAAx] commutes A W m) (y : Γ ⊢[PRAAx] commutes X W m) :
    Γ ⊢[PRAAx] commutes (difference (matMul A X m m m) m) W m :=
  flip (commute_difference (commute_mul (flip c) (flip y)))

theorem central_pair (v : Γ ⊢[PRAAx] unimodular p A V m)
    (c : Γ ⊢[PRAAx] commutes A W m) (y : Γ ⊢[PRAAx] commutes X W m) :
    Γ ⊢[PRAAx] commutes (pair A V m X) W m :=
  flip (commute_mul (flip (central_difference c y)) (flip (central_difference (central_inverse v c) y)))

theorem pair_value (k l : PTm n) (hp : Γ ⊢[PRAAx] prime p) (u : Γ ⊢[PRAAx] action p U m H)
    (dim : Γ ⊢[PRAAx] m ≐ pred p*pw p H)
    (v : Γ ⊢[PRAAx] unimodular p A V m) (q : Γ ⊢[PRAAx] unimodular p Q R m)
    (c : Γ ⊢[PRAAx] commutes A (difference U m) m) (cq : Γ ⊢[PRAAx] commutes Q (difference U m) m)
    (b : Γ ⊢[PRAAx] integralRect p B m m)
    (lt : Γ ⊢[PRAAx] valLT (localValue p U m H (difference B m)) M)
    (near : Γ ⊢[PRAAx] valLE M (distance p (difference U m) m (pred p*pw p H) A B))
    (small : Γ ⊢[PRAAx] valLE M (localValue p U m H (difference Q m))) :
    let t := localValue p U m H (difference B m)
    Γ ⊢[PRAAx] valEq (localValue p U m H (pair A V m (signedPower Q R m k l))) (valAdd t t) := by
  have a := valid_of_action hp u
  have z := integralRect_identityMat p m hp
  have x := signedPower_integral k l hp q
  have t := distance_symm a b z
  have r := both_values a v b x (valLT_of_le_of_lt t.andE₁ lt) near
    (valLE_trans small (valLE_trans (distance_symm a z q.andE₁).andE₁ (distance_signedPower k l a q)))
  exact valEq_trans (localValue_mul hp u dim (central_difference (central_inverse v c)
    (central_signedPower k l q cq))
    (difference_integral _ _ _ hp (integralRect_matMul _ _ _ _ _ _ hp v.andE₁ x))
    (difference_integral _ _ _ hp (integralRect_matMul _ _ _ _ _ _ hp v.andE₂.andE₁ x)))
    (valAdd_congr (valEq_trans r.andE₁ t) (valEq_trans r.andE₂ t))

#print axioms shifted_value
#print axioms both_values
#print axioms pair_integral
#print axioms central_inverse
#print axioms central_signedPower
#print axioms central_difference
#print axioms central_pair
#print axioms pair_value

end LeanProofs.IPRA.Analysis.RationalLocalEuler
