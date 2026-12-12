import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexDilation

/-! Convert two integral lattice inclusions into weighted coordinates.
For a change determinant D the inclusion goes from c B into D B.
For the changed Gram action Y it goes from c Y B into B. -/

set_option autoImplicit false
set_option maxHeartbeats 66000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalSyntheticDivision (qone)
open Primes (prime)
open RationalAlgebra (multiply_commutative)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integralMatrix subst_integralMatrix)
open RationalGaussianEmbedding (embed embed_congr embed_one embed_multiply scalarOne)
open TerminalIndexedMatrix (same lift mul assoc trans symm compose refl subst_lift subst_mul subst_same)
open TerminalLatticeMap (carries unit_matrix)
open TerminalWeightedScalar (matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inside (p c D B U m : PTm n) :=
  integralMatrix p U m ⋏ same (mul D (mul (lift B m) (lift U m) m) m)
    (mul (scaleMatrix c m) (lift B m) m) m

ipra_subst inside [subst_integralMatrix,subst_same,subst_mul,subst_lift,subst_scaleMatrix]

private theorem cancel_scales (p c d B m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (inv : Γ ⊢[PRAAx] multiply c d ≐ scalarOne) :
    Γ ⊢[PRAAx] same (mul (scaleMatrix d m) (mul (scaleMatrix c m) (lift B m) m) m)
      (lift B m) m := by
  have e := (embed_multiply (Γ := Γ) d c).eqSymm.eqTrans
    ((embed_congr ((multiply_commutative d c).eqTrans inv)).eqTrans embed_one)
  have k := TerminalIndexedScale.combine (embed d) (embed c) qone m e
  have a := symm (assoc (Γ := Γ) (scaleMatrix d m) (scaleMatrix c m) (lift B m) m)
  have z := TerminalIndexedMatrix.symm (unit_matrix (Γ := Γ) m)
  have t := TerminalIndexedMatrix.trans k z
  have b := compose t (refl (lift B m) m)
  have f := TerminalIndexedMatrix.trans (TerminalLatticeMap.identity p B m hp).andE₂ (TerminalLatticeNeutral.right B m)
  have r := TerminalIndexedMatrix.trans a b
  exact TerminalIndexedMatrix.trans r f

theorem pull_of_inside (p c d D B U m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (inv : Γ ⊢[PRAAx] multiply c d ≐ scalarOne)
    (h : Γ ⊢[PRAAx] inside p c D B U m) :
    Γ ⊢[PRAAx] pullback D B (dilate d U m) m ⋏ matrix p c (dilate d U m) m := by
  refine .andI ?_ (dilate_weight p c d U m hp inv h.andE₁)
  have a := compose (refl D m) (scaled_coordinates (Γ := Γ) B d U m)
  have b := commute_scale (Γ := Γ) D d (mul (lift B m) (lift U m) m) m
  have e := compose (refl (scaleMatrix d m) m) h.andE₂
  have t := cancel_scales p c d B m hp inv
  have r := TerminalIndexedMatrix.trans a b
  have u := TerminalIndexedMatrix.trans e t
  exact TerminalIndexedMatrix.trans r u

theorem gain_of_inside (p c d Y B T m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (inv : Γ ⊢[PRAAx] multiply c d ≐ scalarOne)
    (h : Γ ⊢[PRAAx] carries p (mul (scaleMatrix c m) Y m) B B T m) :
    Γ ⊢[PRAAx] coordinates Y B (dilate d T m) m ⋏ matrix p c (dilate d T m) m := by
  refine .andI ?_ (dilate_weight p c d T m hp inv h.andE₁)
  have a := scaled_coordinates (Γ := Γ) B d T m
  have b := compose (refl (scaleMatrix d m) m) (symm h.andE₂)
  have e := compose (TerminalIndexedScale.commute (Γ := Γ) (embed c) Y m) (refl (lift B m) m)
  have f := TerminalIndexedMatrix.trans e (assoc Y (scaleMatrix c m) (lift B m) m)
  have g := compose (refl (scaleMatrix d m) m) f
  have j := symm (commute_scale (Γ := Γ) Y d (mul (scaleMatrix c m) (lift B m) m) m)
  have k := compose (refl Y m) (cancel_scales p c d B m hp inv)
  have r := TerminalIndexedMatrix.trans a b
  have t := TerminalIndexedMatrix.trans g j
  have s := TerminalIndexedMatrix.trans r t
  have u := TerminalIndexedMatrix.trans s k
  exact TerminalIndexedMatrix.symm u

#print axioms pull_of_inside
#print axioms gain_of_inside

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexSplit
