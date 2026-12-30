import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianNamedQuadraticTable
import IPRADerivations.Combinatorics.SignedBoxGrid

/-! # Quadratic polynomials read from a signed box

Each row supplies a polynomial in a common quadratic generator. The
second block of digits controls the error in approximating the generator
in every coefficient, uniformly even before the shell filter is applied. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianQuadraticBoxTable

open_ipra

open LeanProofs.IPRA.Combinatorics.SignedBoxGrid (block offset subst_block subst_offset bounded)
open GaussianNamedQuadraticTable (bounds subst_bounds slot table subst_table)
open GaussianNamedQuadraticPolynomial (caps subst_caps coefficients)
open GaussianEuclideanDistanceName (pointCN)
open GaussianGeneralCoefficientNames (generalCN)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rows (L m r w x : PTm n) :=
  table r x (block L m r w zero) (offset L m r) (block L m r w (L*m)) (offset L m r)

ipra_subst rows [subst_table,subst_block,subst_offset]

theorem bounds_of_block (L m r w s : PTm n) :
    Γ ⊢[PRAAx] bounds L m r (block L m r w s) (offset L m r) := by
  ipra_enter [hj] using [subst_caps,subst_block,subst_offset,Foundations.MasterCertificate.subst_entry]
  ipra_enter [hi] with [hj] using [subst_block,subst_offset,Foundations.MasterCertificate.subst_entry,Common.ad]
  exact bounded _ _ _ _ _ _ _ hj hi

theorem regular (f : PR 2) (L m r w x : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] pointCN f x) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift L) ⟶ generalCN (coefficients f) (Syn.shift (pred m))
      (inst2 slot (var 0) (Syn.shift (rows L m r w x)))) := by
  refine GaussianNamedQuadraticTable.regular f L (pred m) r x _ _ _ _ hf ?_
  ipra_rw [(Common.pos_of_one_le hm).eqSymm] using [subst_bounds]
  exact bounds_of_block L m r w (L*m)

#print axioms bounds_of_block
#print axioms regular

end LeanProofs.IPRA.Analysis.GaussianQuadraticBoxTable
