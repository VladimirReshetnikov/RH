import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLevelDifference
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingGenerators
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalPairing

/-! # Primewise lift test from two representatives with a common reduction

F and F′ lift the same matrix E, with integral corrections C and C′.
The right inverse R of F′ turns F into the relative transformation F R.
For the generating columns, use the identity of the two differences
before making any prime-dependent change of columns. -/

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 8500

namespace LeanProofs.IPRA.Analysis.RationalLocalQuotient

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open PairedDiscriminants (pairingDifference liftDifference difference_on_lifts)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram matSub)
open RationalMetricPairing (level_difference difference_of_common_reduction integral_level_correction)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p a b m r M J F F' R E C C' N W G H U V P Q X Y A B L T : PTm n}

def commonReduction (p a M F F' E C C' R : PTm n) :=
  matEq F (matAdd E (scaleMat (natCode M) C a a) a a) a a ⋏
  matEq F' (matAdd E (scaleMat (natCode M) C' a a) a a) a a ⋏
  matEq (matMul F' R a a a) (identityMat a) a a ⋏
  integralRect p C a a ⋏ integralRect p C' a a ⋏ integralRect p R a a

ipra_subst commonReduction [subst_matEq,subst_matAdd,subst_scaleMat,subst_natCode,
  subst_matMul,subst_identityMat,subst_integralRect]

theorem lift_of_reduction {D : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (red : Γ ⊢[PRAAx] commonReduction p a M F F' E C C' R)
    (hj : Γ ⊢[PRAAx] integralRect p J a a)
    (hx : Γ ⊢[PRAAx] integralRect p N a m) (hy : Γ ⊢[PRAAx] integralRect p W a m)
    (eq : Γ ⊢[PRAAx] matEq (liftDifference J (matMul F R a a a) N W a m) D m m) :
    Γ ⊢[PRAAx] liftAt D a m M p J N (matMul F R a a a)
      (matMul (matSub C' C a a) R a a a) W := by
  unfold commonReduction at red
  ipra_rcases red as ⟨f,g,inv,hc,hc',hr⟩
  have cong := level_difference F F' R _ a M inv (difference_of_common_reduction F F' E C C' a M f g)
  exact .andI hj (.andI hx (.andI (integral_level_correction p C C' R a hp hc hc' hr)
    (.andI hy (.andI cong eq))))

theorem lift_from_generators (hp : Γ ⊢[PRAAx] prime p)
    (red : Γ ⊢[PRAAx] commonReduction p a M F F' E C C' R)
    (hj : Γ ⊢[PRAAx] integralRect p J a a)
    (hx : Γ ⊢[PRAAx] integralRect p (matMul N L a r m) a m)
    (hy : Γ ⊢[PRAAx] integralRect p (matMul W T a r m) a m)
    (hu : Γ ⊢[PRAAx] matEq (metricGram G U b b) H b b)
    (hv : Γ ⊢[PRAAx] matEq (metricGram G V b b) H b b)
    (base : Γ ⊢[PRAAx] matEq (liftDifference J (matMul F R a a a) N W a r)
      (pairingDifference G H U V P Q b r) r r)
    (x : Γ ⊢[PRAAx] matEq (matMul P L b r m) (matAdd X A b m) b m)
    (y : Γ ⊢[PRAAx] matEq (matMul Q T b r m) (matAdd Y B b m) b m)
    (ha : Γ ⊢[PRAAx] matEq (matMul U A b b m) (matMul V A b b m) b m)
    (hb : Γ ⊢[PRAAx] matEq (matMul U B b b m) (matMul V B b b m) b m) :
    Γ ⊢[PRAAx] liftAt (pairingDifference G H U V X Y b m) a m M p J (matMul N L a r m)
      (matMul F R a a a) (matMul (matSub C' C a a) R a a a) (matMul W T a r m) :=
  lift_of_reduction hp red hj hx hy
    (difference_on_lifts J _ N W G H U V P Q X Y A B L T a b r m hu hv base x y ha hb)

#print axioms lift_of_reduction
#print axioms lift_from_generators

end LeanProofs.IPRA.Analysis.RationalLocalQuotient
