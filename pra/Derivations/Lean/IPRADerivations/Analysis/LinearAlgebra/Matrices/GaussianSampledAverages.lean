import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixAverage

/-! # Rotation estimates from the Gaussian residual averages

The projected output row is the Gaussian average with the same
rational coefficients. Only the input families and the fixed target
need to be identified with their realifications. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalMatrixAlgebra
open RationalMatrixFamilies (uniformDefects rowDiscrepancies rowBody parameters subst_parameters
  output output_at mass)
open RationalSignedPairing (moved moved_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {V T Z R F U : PTm 2}
  {G H W M s J N v t r u α D a c : PTm n}

def mixed (U : PTm 2) : PTm 2 :=
  let mn := fstT (var 1)
  let su := sndT (var 1)
  average rowBody U (sndT mn) (pairT (fstT mn) (var 0)) (sndT su) (fstT su)

theorem mixed_at (U : PTm 2) (M N s u i : PTm n) :
    Γ ⊢[PRAAx] inst2 (mixed U) i (parameters M N s u) ≐
      average rowBody U N (pairT M i) u s := by
  change Γ ⊢[PRAAx] Syn.subst ![i,parameters M N s u] (mixed U) ≐ _
  simp only [mixed,subst_average,subst_pairT,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [parameters,subst_average,subst_pairT]

theorem realizes_mixed (M J : PTm n) (F : PTm 2) (α : PTm n)
    (h : Γ ⊢[PRAAx] realizes R U s N r u) :
    Γ ⊢[PRAAx] realizes (moved F (output R)) (moved F (mixed U)) s J
      (pairT α (parameters M N (s*two) r)) (pairT α (parameters M N s u)) := by
  unfold realizes
  ipra_enter [_hi] with [h] using [subst_matEq,subst_realizes,subst_inst2,subst_parameters,
    subst_realified]
  ipra_rw [moved_at F (output R) _ _ _,moved_at F (mixed U) _ _ _,output_at _ _ _ _ _ _,
    mixed_at _ _ _ _ _ _] using [subst_matEq,subst_realified]
  exact weighted_of_realizes _ _ h

theorem mass_of_realizes
    (h : Γ ⊢[PRAAx] matEq H (identityMat (s*two)) (s*two) (s*two))
    (raw : Γ ⊢[PRAAx] realizes R U s N r u)
    (bound : Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (secondMoment U s N u)) (natCode (a*s))) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode D) (mass R H H (s*two) N r)) (natCode (a*(s*two))) :=
  mass_of_secondMoment h (paired_of_realizes raw) (family_coordinates _ _ _ _) bound

theorem uniformDefects_of_gaussian
    (h : Γ ⊢[PRAAx] matEq H (identityMat (s*two)) (s*two) (s*two))
    (rot : Γ ⊢[PRAAx] realizes V T s J v t)
    (bound : Γ ⊢[PRAAx] levelBounds (defects T) s J (pairT s t) (two*(c*c)) one) :
    Γ ⊢[PRAAx] uniformDefects V H c (s*two) J v :=
  uniformDefects_of_totals h (paired_of_realizes rot)
    (defects_of_parts (family_coordinates T s J t)) bound

def residualBounds (T U F : PTm 2) (M W s N J t u α D : PTm n) :=
  levelBounds (residuals T (moved F (mixed U))) s J
    (residualData s W t (pairT α (parameters M N s u))) D s

ipra_subst residualBounds [subst_levelBounds,subst_residualData,subst_parameters]

theorem rowDiscrepancies_of_gaussian {Y : PTm n}
    (h : Γ ⊢[PRAAx] matEq H (identityMat (s*two)) (s*two) (s*two))
    (rot : Γ ⊢[PRAAx] realizes V T s J v t)
    (w : Γ ⊢[PRAAx] matEq Y (realified W s s) (s*two) (s*two))
    (raw : Γ ⊢[PRAAx] realizes R U s N r u)
    (bound : Γ ⊢[PRAAx] residualBounds T U F M W s N J t u α D) :
    Γ ⊢[PRAAx] rowDiscrepancies R F V H H M Y (s*two) N J r α v D (s*two) :=
  rowDiscrepancies_of_totals h (paired_of_realizes rot) w
    (paired_of_realizes (realizes_mixed M J F α raw))
    (residuals_of_parts (family_coordinates T s J t) (coordinates W s s)
      (family_coordinates _ _ _ _)) bound

#print axioms realizes_mixed
#print axioms mass_of_realizes
#print axioms uniformDefects_of_gaussian
#print axioms rowDiscrepancies_of_gaussian

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
