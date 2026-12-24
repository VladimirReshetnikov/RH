import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalScaledNumerators
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonMassInitial
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.PrimitiveMomentScale

/-! # Strict comparisons for a variable index of the Newton moments

The first two positive numerators supply the hypotheses of the
log-convexity argument. Its two ratio bounds apply to any three
consecutive moments written over the same denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Algebra.FiniteAlgebra.CyclicRing (skewMoment_nonnegative)
open LeanProofs.IPRA.Analysis
open RationalArgmin (rationalLE)
open RationalArithmetic (represents)
open RationalCommonScale (positive_of_numerator numerator_positive product_le)
open RationalGaussianEmbedding (scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N E u v w x y z : PTm n}

theorem mass_nonnegative (j : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] rationalLE scalarZero (mass N j) :=
  skewMoment_nonnegative (projected N zero) (skew N) j hn

theorem mass_compare (j : PTm n) (large : Γ ⊢[PRAAx] le (num 6) N) (he : Γ ⊢[PRAAx] le one E)
    (hu : Γ ⊢[PRAAx] represents (mass N zero) (ZT.ofNat u) (N*E))
    (hv : Γ ⊢[PRAAx] represents (mass N one) (ZT.ofNat v) (N*E))
    (hw : Γ ⊢[PRAAx] represents (mass N two) (ZT.ofNat w) (N*E))
    (hx : Γ ⊢[PRAAx] represents (mass N j) (ZT.ofNat x) (N*E))
    (hy : Γ ⊢[PRAAx] represents (mass N (succ j)) (ZT.ofNat y) (N*E))
    (hz : Γ ⊢[PRAAx] represents (mass N (succ (succ j))) (ZT.ofNat z) (N*E)) :
    Γ ⊢[PRAAx] lt ((u+v)*x) (E*(x+two*y+z)) ⋏ lt (v*x+u*y) (E*(two*(y+z))) := by
  have hn : Γ ⊢[PRAAx] le two N := le_trans (by ipra_le 4) large
  have hd := Common.one_le_mul _ _ (le_trans Common.one_le_two hn) he
  have init := mass_initial large he hu hv hw
  have seeds := init.positive_pair
  have hp := positive_of_numerator hu seeds.andE₁
  have hq := positive_of_numerator hv seeds.andE₂
  have r := mass_ratio j hn hp hq
  have s := mass_shift_ratio j hn hp hq
  exact init.compare_scaled (numerator_positive hd hx r.andE₁)
    (numerator_positive hd hy s.andE₁) (product_le hd hv hx hu hy r.andE₂.andE₂)
    (product_le hd hw hy hv hz s.andE₂.andE₂)

#print axioms mass_nonnegative
#print axioms mass_compare

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
