import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianNamedVectorScale

/-! # Escape bounds after scaling a vector by a nonzero name

All entries use the same one-by-one inverse. Neither the length of
the vector nor a phase count enters the additional bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianNamedVectorScale

open_ipra

open GaussianEnergyShell (vector threshold)
open GaussianNamedAxisAction (address)
open GaussianNamedAxisOperator (Op scale subst_scale earlier positive)
open GaussianNamedScalarMatrix (operator table of_apart subst_table)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def op (g : PR 2) : Op := operator g (GaussianNameReciprocal.nameF g)

def limit (g : PR 2) (h y B : PTm n) :=
  two*scale (op g) one one (table one (GaussianNameReciprocal.nameData h y)) B

ipra_subst limit [subst_scale,subst_table,GaussianNameReciprocal.subst_nameData,one,two]

theorem limit_positive (g : PR 2) (h y B : PTm n) (hb : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] le one (limit g h y B) :=
  Common.one_le_two_mul _ (positive _ _ _ _ _ hb)

theorem earlier_cut (g : PR 2) (h y B s : PTm n) :
    Γ ⊢[PRAAx] le (threshold s (two*B)) (threshold s (limit g h y B)) :=
  earlier (op g) one one _ B s

theorem transport (f g : PR 2) (t : PTm 2) (N x h y r B s base : PTm n)
    (hy : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN g y)
    (ha : Γ ⊢[PRAAx] GaussianNameReciprocal.apart g h y) (hb : Γ ⊢[PRAAx] le one B)
    (cut : Γ ⊢[PRAAx] le (threshold s (limit g h y B)) (fstT base))
    (src : Γ ⊢[PRAAx] vector f t N x r base (two*B)) :
    Γ ⊢[PRAAx] vector (nameF f g t) address N (data x y) r base (limit g h y B) :=
  GaussianNamedAxisOperator.transport (op g) f t N one one one N x _ _ r B s base
    (by ipra_ring) (le_refl one) (of_apart g one h y hy ha) hb cut src

#print axioms limit_positive
#print axioms earlier_cut
#print axioms transport

end LeanProofs.IPRA.Analysis.GaussianNamedVectorScale
