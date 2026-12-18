import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalConvolutionError
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalAverageAllowance

/-! # Convolution bounds from average norm estimates

Only the projected mass on sampled rows is used for the lower
bound. The rows may differ from exact isometric translates. An
additive sum of squared errors can be paid at the raw mass scale. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalMatrixFamilies

open_ipra
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative subst_natCode)
open RationalArgmin (rationalLE subst_rationalLE transitive)
open RationalArithmetic (multiply add multiply_monotone subst_multiply subst_add)
open RationalEnergyComparison (average_allowance average_product)
open RationalMatrixAlgebra
open RationalMatrixAverages (weightedDefect)
open RationalMetricTraceInequalities (hsNormSq subst_hsNormSq rectMetricAdjoint)
open RationalProjectedEnergy (smallError)
open RationalSignedPairing (moved)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X F R c U B : PTm 2}
variable {G H M A s N J x α k ε d D a m b w y t : PTm n}

def sampledMass (X F : PTm 2) (G H M s N J x α : PTm n) :=
  mass (moved F (output X)) G H s J (pairT α (parameters M N s x))

def averageLower (X F : PTm 2) (G H M A s N J x α k ε : PTm n) :=
  rationalLE (multiply (natCode J) (hsNormSq G H A s s))
    (multiply (natCode k) (add (sampledMass X F G H M s N J x α) ε))

ipra_subst sampledMass [subst_mass,subst_parameters]
ipra_subst averageLower [subst_rationalLE,subst_multiply,subst_natCode,subst_hsNormSq,subst_add,
  subst_sampledMass]

theorem sampled_mass_bound
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (sym : Γ ⊢[PRAAx] symmetric M N)
    (idem : Γ ⊢[PRAAx] matEq (matMul M M N N N) M N N)
    (pos : Γ ⊢[PRAAx] le one J) (hj : Γ ⊢[PRAAx] embeds F R J N α)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (mass X G H s N x)) (natCode (J*a))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (sampledMass X F G H M s N J x α))
      (natCode (J*a)) := by
  have total := contraction gs gp hs hp sym idem (mixes_output X M N s x)
  exact bound_embedded gs gp hs hp pos hj
    (transitive (multiply_monotone _ _ _ (natCode_nonnegative D) total) bound)

theorem weighted_bound_of_average
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (sym : Γ ⊢[PRAAx] symmetric M N)
    (idem : Γ ⊢[PRAAx] matEq (matMul M M N N N) M N N)
    (pos : Γ ⊢[PRAAx] le one J) (hj : Γ ⊢[PRAAx] embeds F R J N α)
    (hd : Γ ⊢[PRAAx] le one D) (room : Γ ⊢[PRAAx] le (k*d) D)
    (lower : Γ ⊢[PRAAx] rationalLE (multiply (natCode J) (hsNormSq G H A s s))
      (multiply (natCode k) (sampledMass X F G H M s N J x α)))
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (mass X G H s N x)) (natCode (J*a))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode d) (hsNormSq G H A s s)) (natCode a) :=
  average_product pos hd room lower (sampled_mass_bound gs gp hs hp sym idem pos hj bound)

theorem approximate_weighted_bound
    (gs : Γ ⊢[PRAAx] symmetric G s) (gp : Γ ⊢[PRAAx] positivePivots G s)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (sym : Γ ⊢[PRAAx] symmetric M N)
    (idem : Γ ⊢[PRAAx] matEq (matMul M M N N N) M N N)
    (pos : Γ ⊢[PRAAx] le one J) (hj : Γ ⊢[PRAAx] embeds F R J N α)
    (hd : Γ ⊢[PRAAx] le one D) (room : Γ ⊢[PRAAx] le (two*k*d) D)
    (lower : Γ ⊢[PRAAx] averageLower X F G H M A s N J x α k ε)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (mass X G H s N x)) (natCode (J*a)))
    (error : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) ε) (natCode (J*a))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode d) (hsNormSq G H A s s)) (natCode a) :=
  average_allowance pos hd room lower (sampled_mass_bound gs gp hs hp sym idem pos hj bound) error

theorem convolution_room (hb : Γ ⊢[PRAAx] le two b) :
    Γ ⊢[PRAAx] le (two*two*pw b (num 12)) (pw b (num 30)) := by
  have h := le_congr (Common.pw_two _ ) (.eqRefl _) (pw_le_pw two hb)
  refine le_trans (le_congr (.eqRefl _) (pw_add b two (num 12)).eqSymm
    (mul_le_mul_right (pw b (num 12)) h)) ?_
  exact pw_le_pw_exp (le_trans Common.one_le_two hb) (by ipra_le!)

theorem approximate_defect_bound
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (sym : Γ ⊢[PRAAx] symmetric M N)
    (idem : Γ ⊢[PRAAx] matEq (matMul M M N N N) M N N)
    (pos : Γ ⊢[PRAAx] le one J) (hj : Γ ⊢[PRAAx] embeds F R J N α)
    (hb : Γ ⊢[PRAAx] le two b)
    (lower : Γ ⊢[PRAAx] averageLower X F H H M
      (weightedDefect c U B (rectMetricAdjoint G H A m s) A s m N w x y) s N J t α two ε)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b (num 30))) (mass X H H s N t))
      (natCode (J*s)))
    (error : Γ ⊢[PRAAx] rationalLE (multiply (natCode (pw b (num 30))) ε) (natCode (J*s))) :
    Γ ⊢[PRAAx] smallError H
      (weightedDefect c U B (rectMetricAdjoint G H A m s) A s m N w x y) s b :=
  approximate_weighted_bound hs hp hs hp sym idem pos hj
    (pw_one_le (le_trans Common.one_le_two hb) _) (convolution_room hb) lower bound error

#print axioms weighted_bound_of_average
#print axioms approximate_weighted_bound
#print axioms approximate_defect_bound

end LeanProofs.IPRA.Analysis.RationalMatrixFamilies
