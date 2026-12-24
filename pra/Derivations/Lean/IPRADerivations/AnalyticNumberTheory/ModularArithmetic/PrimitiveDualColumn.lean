import IPRADerivations.Analysis.LinearAlgebra.Local.RationalEigenComplement
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiRowSeparation

/-! # Dual columns for normalized residue rows

At a row with eigenvalue g^(hu) sending X to 1, the column indexed by i
reads 1 if u = i and zero otherwise, modulo q. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalIntegralBlocks (integerRect integer_mul integer_add integer_neg integer_identity
  integral_of_integer)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub)
open RationalMatrixValuation (modAt actsLeft actsLeft_selector actsLeft_complement read_normalized
  rowSelector_integer)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q h M T X m L u i s : PTm n}

def dualColumn (q h T X m i : PTm n) :=
  matMul (matSub (identityMat m) (placeSelector q h T m i) m m) X m m one

ipra_subst dualColumn [subst_matMul,subst_matSub,subst_identityMat,subst_placeSelector]

theorem dualColumn_integer (q h i : PTm n) (ht : Γ ⊢[PRAAx] integerRect T m m)
    (hx : Γ ⊢[PRAAx] integerRect X m one) :
    Γ ⊢[PRAAx] integerRect (dualColumn q h T X m i) m one :=
  integer_mul (integer_add (integer_identity m) (integer_neg (rowSelector_integer q _ ht))) hx

theorem dualColumn_integral (h i : PTm n) (hq : Γ ⊢[PRAAx] prime q)
    (ht : Γ ⊢[PRAAx] integerRect T m m) (hx : Γ ⊢[PRAAx] integralRect q X m one) :
    Γ ⊢[PRAAx] integralRect q (dualColumn q h T X m i) m one :=
  integralRect_matMul _ _ _ _ _ _ hq (integral_of_integer hq
    (integer_add (integer_identity m) (integer_neg (rowSelector_integer q _ ht)))) hx

theorem selector_complement (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hu : Γ ⊢[PRAAx] lt u M) (hi : Γ ⊢[PRAAx] lt i M) (ht : Γ ⊢[PRAAx] integerRect T m m)
    (il : Γ ⊢[PRAAx] integralRect q L s m)
    (act : Γ ⊢[PRAAx] actsLeft q one T L m s (pw (primitiveSeed q) (h*u))) :
    Γ ⊢[PRAAx] actsLeft q one (matSub (identityMat m) (placeSelector q h T m i) m m)
      L m s (eqb u i) := by
  ipra_cases (eq_or_ne u i) as [hit,miss] with [hq,hh,level,hu,hi,ht,il,act]
  · refine actsLeft_complement hq ((add_zero _).eqTrans (eqb_of_eq hit))
      (actsLeft_selector hq ht il act ?_)
    ipra_rw [hit] using [pw,rem]
    exact selector_zero _ hq
  · exact actsLeft_complement hq
      ((congrAdd (eqb_of_ne miss) (.eqRefl one)).eqTrans (zero_add _))
      (actsLeft_selector hq ht il act (selector_one hq hh level hu hi miss))

theorem dualColumn_read (hq : Γ ⊢[PRAAx] prime q)
    (hh : Γ ⊢[PRAAx] le one h) (level : Γ ⊢[PRAAx] pred q ≐ h*M)
    (hu : Γ ⊢[PRAAx] lt u M) (hi : Γ ⊢[PRAAx] lt i M)
    (ht : Γ ⊢[PRAAx] integerRect T m m) (hx : Γ ⊢[PRAAx] integralRect q X m one)
    (il : Γ ⊢[PRAAx] integralRect q L one m)
    (act : Γ ⊢[PRAAx] actsLeft q one T L m one (pw (primitiveSeed q) (h*u)))
    (norm : Γ ⊢[PRAAx] modAt q one (matMul L X one m one) (identityMat one) one one) :
    Γ ⊢[PRAAx] modAt q one (matMul L (dualColumn q h T X m i) one m one)
      (scaleMat (natCode (eqb u i)) (identityMat one) one one) one one :=
  read_normalized hq hx (selector_complement hq hh level hu hi ht il act) norm

#print axioms subst_dualColumn
#print axioms dualColumn_integer
#print axioms dualColumn_integral
#print axioms selector_complement
#print axioms dualColumn_read

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
