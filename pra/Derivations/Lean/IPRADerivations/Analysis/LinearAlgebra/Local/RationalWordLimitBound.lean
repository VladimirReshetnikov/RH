import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassRow
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.BoxSurface

/-! # Linear growth of the common class word bound

The side length grows at most as the integer root of the cutoff
times a fixed factor. Raising this estimate to the dimension
gives a bound linear in the cutoff. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.IntegerRoot (root bounds)
open RationalColumnSearch (radix subst_radix)
open RationalGaugeMinimum (balanceBound subst_balanceBound)

variable {n : ℕ} {Γ : List (Fm PTm n)} {d v : PTm n}

def wordFactor (e d D : PTm n) :=
  pw (radix (balanceBound d D e * two) * classBound d D) d

ipra_subst wordFactor [subst_radix,subst_balanceBound,subst_classBound]

theorem wordLimit_bound (e D : PTm n) (hd : Γ ⊢[PRAAx] le one d) (hv : Γ ⊢[PRAAx] le one v) :
    Γ ⊢[PRAAx] le (wordLimit e d D v) (wordFactor e d D * v) := by
  let C := balanceBound d D e
  let B := classBound d D
  have side : Γ ⊢[PRAAx] le (radix (rowRadius d C v)) (radix (C*two) * root v d) :=
    LatticeCount.box_side C hv hd
  have wide : Γ ⊢[PRAAx] le (radix (rowRadius d C v) * B) (radix (C*two) * B * root v d) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right B side)
  exact le_trans (le_congr (.eqRefl _) (pw_mul_bases _ _ _) (pw_le_pw d wide))
    (mul_le_mul_left (wordFactor e d D) (bounds v hd).andE₁)

#print axioms subst_wordFactor
#print axioms wordLimit_bound

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
