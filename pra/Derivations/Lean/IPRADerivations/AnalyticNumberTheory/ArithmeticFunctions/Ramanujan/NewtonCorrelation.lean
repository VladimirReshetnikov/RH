import IPRADerivations.Algebra.FiniteAlgebra.CyclicCorrelation
import IPRADerivations.Algebra.FiniteAlgebra.CyclicRingConjugation
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonNormalizedTests
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonProjectedRecurrence
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.RamanujanDilation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.RationalResidueTranslation

/-! # Translated tests against a projected cyclic factor

The correlation has zero weighted sum for every multiplier coprime
to the modulus. On the unit indices it reads a product of projected
vectors. The translated weights vanish on the remaining indices. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry entry_congr)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)
open RationalResidueCorrelation (correlation translatedBody translatedPayload translated_at
  translated_weighted_zero subst_translatedPayload)
open Ramanujan (rationalProjector dilation_rationalProjector)
open CyclicRing
  (ofVector times subst_times of_dilate of_product of_conjugate adjoint_involutive product_eq)
open NewtonUnitMatrix (tests)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m t u x T : PTm n} {f : PTm 2}

def pairing (N m T u : PTm n) :=
  entry (times N T (dilate N u (projected N m))) zero
ipra_subst pairing [subst_entry,subst_times,subst_dilate,subst_projected]

theorem correlation_projected (m : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (hu : Γ ⊢[PRAAx] gcd u N ≐ one)
    (fixed : ofVector Γ N (rationalProjector N) * ofVector Γ N T = ofVector Γ N T) :
    Γ ⊢[PRAAx] correlation N (cyclicConjugate N T) (vector N m) u ≐ pairing N m T u := by
  refine (correlation_eq_product _ _ _ hn).eqTrans (entry_congr (product_eq Γ N ?_) (.eqRefl zero))
  rw [of_conjugate _ hn,of_conjugate _ hn,adjoint_involutive,of_dilate _ hn hu,
    of_dilate _ hn hu,projected,of_product,map_mul,dilation_rationalProjector,
    ← _root_.mul_assoc,_root_.mul_comm (ofVector Γ N T) (ofVector Γ N (rationalProjector N)),fixed]

def testData (N m T x t : PTm n) :=
  translatedPayload N (cyclicConjugate N T) (vector N m) x t
ipra_subst testData [subst_translatedPayload,subst_cyclicConjugate,subst_vector]

theorem pairing_zero (T : PTm n) (hn : Γ ⊢[PRAAx] le two N) (ht : Γ ⊢[PRAAx] gcd t N ≐ one)
    (h : Γ ⊢[PRAAx] tests f N m x) :
    Γ ⊢[PRAAx] sum (translatedBody f) N (testData N m T x t) ≐ scalarZero :=
  translated_weighted_zero f N _ _ x t hn ht (test_rows (le_trans Common.one_le_two hn) h)

theorem pairing_at (f : PTm 2) (m x t : PTm n) (hn : Γ ⊢[PRAAx] le two N)
    (hu : Γ ⊢[PRAAx] gcd u N ≐ one)
    (fixed : ofVector Γ N (rationalProjector N) * ofVector Γ N T = ofVector Γ N T) :
    Γ ⊢[PRAAx] inst2 (translatedBody f) u (testData N m T x t) ≐
      multiply (inst2 f (rem (t*u) N) x) (pairing N m T u) :=
  (translated_at f N _ _ x t u).eqTrans
    (multiply_congr (.eqRefl _) (correlation_projected m hn hu fixed))

theorem translated_off_unit (t : PTm n) (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] tests f N m x) (off : Γ ⊢[PRAAx] neg (gcd u N ≐ one)) :
    Γ ⊢[PRAAx] inst2 f (rem (t*u) N) x ≐ scalarZero := by
  refine NewtonWeightedKernel.supported_at h.andE₁
    (div_mod_at (x := t*u) (Common.pos_of_one_le hn)).andE₂ (.impI ?_)
  ipra_branch unit with [off]
  exact off.impE (Gcd.coprime_divisors ((Gcd.gcd_rem (t*u) N).eqSymm.eqTrans unit)
    (dvd_of_multiple (mul_comm t u)) (dvd_refl N))

#print axioms correlation_projected
#print axioms pairing_zero
#print axioms pairing_at
#print axioms translated_off_unit

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
