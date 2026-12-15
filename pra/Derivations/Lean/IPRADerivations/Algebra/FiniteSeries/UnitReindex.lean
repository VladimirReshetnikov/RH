import IPRADerivations.Algebra.FiniteSeries.GeometricCoefficients
import IPRADerivations.Algebra.FiniteSeries.ProductPermutation
import IPRADerivations.Algebra.FiniteSeries.RootPowers
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResiduePermutation

/-! # Replacing a cyclic generator by an invertible power

A product indexed by residues is unchanged by multiplying the index
by a unit. In particular, a product over all powers of Z can use any
generator Z^a with a invertible modulo the period. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
  (residuePermutation subst_residuePermutation residue_permutation residue_permutation_digit)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_product_unit_reindex (f g : PTm 2) (q F R S N m a b x y : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m) (inv : Γ ⊢[PRAAx] rem (a*b) m ≐ one)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 g (var 0) (Syn.shift y) ≐
        inst2 f (rem (Syn.shift a * var 0) (Syn.shift m)) (Syn.shift x))) :
    Γ ⊢[PRAAx] jetProduct g q F R S N m y ≐ jetProduct f q F R S N m x := by
  have perm := residue_permutation m a b hm inv
  refine jet_product_permutation f g _ _ _ _ _ _ _ _ _ hq hF hR perm.andE₁ perm.andE₂ ?_
  ipra_enter [hi] with [hm] using [subst_residuePermutation]
  exact (rows.allOpen.wk.impE hi).eqTrans
    (congrInst2 _ (residue_permutation_digit _ _ _ hm hi).eqSymm (.eqRefl _))

theorem power_reindex (q F R S Z m a i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S Z m ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffPower q F R S Z a) i ≐
      coeffPower q F R S Z (rem (a*i) m) :=
  (coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans (root_power_rem _ _ _ _ _ _ _ root)

def orbitRow (f : PTm 2) : PTm 2 :=
  let x := fstT (var 1)
  let a := fstT x
  let b := fstT (sndT x)
  let Z := sndT (sndT x)
  inst2 f (coeffPower (fstT a) (sndT a) (fstT b) (sndT b) Z (var 0)) (sndT (var 1))

def orbitProductData (q F R S Z x : PTm n) := pairT (geomArgs q F R S Z) x
omit [Coefficients] in
ipra_subst orbitProductData [subst_geomArgs]

theorem orbit_row_at (f : PTm 2) (q F R S Z x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (orbitRow f) i (orbitProductData q F R S Z x) ≐
      inst2 f (coeffPower q F R S Z i) x := by
  unfold orbitProductData geomArgs
  ipra_eval [orbitRow,subst_inst2,subst_coeffPower]
  refine congrInst2 f ?_ (snd_pair _ _)
  ipra_eval [subst_coeffPower]

def orbitProduct (f : PTm 2) (q F R S N m Z x : PTm n) :=
  jetProduct (orbitRow f) q F R S N m (orbitProductData q F R S Z x)
omit [Coefficients] in
ipra_subst orbitProduct [subst_jetProduct,subst_orbitProductData]

theorem orbit_product_power (f : PTm 2) (q F R S N m Z a b x : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m) (inv : Γ ⊢[PRAAx] rem (a*b) m ≐ one)
    (root : Γ ⊢[PRAAx] coeffPower q F R S Z m ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] orbitProduct f q F R S N m (coeffPower q F R S Z a) x ≐
      orbitProduct f q F R S N m Z x := by
  refine jet_product_unit_reindex _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR hm inv ?_
  ipra_enter [_hi] with [hq,hF,hR,root] using [subst_orbitProductData,subst_coeffPower,subst_coeffUnit,pw]
  refine (orbit_row_at _ _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (orbit_row_at _ _ _ _ _ _ _ _).eqSymm)
  exact congrInst2 _ (power_reindex _ _ _ _ _ _ _ _ hq hF hR root) (.eqRefl _)

#print axioms jet_product_unit_reindex
#print axioms power_reindex
#print axioms orbit_row_at
#print axioms orbit_product_power

end LeanProofs.IPRA.Algebra.FiniteSeries
