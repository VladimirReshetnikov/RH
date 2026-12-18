import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalTwistFactor
import IPRADerivations.Analysis.RationalArithmetic.ProportionalProducts
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalScaledIntegerDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Expanding the normalized Euler factors into inverse powers -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.RationalTwistFactor

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_represents subst_natCode)
open RationalAlgebra (positive_product)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (add_guard multiply multiply_guard subst_multiply)
open RationalDeterminantPrimeIntegral (power_natCode)
open RationalDivision (divide_of_product multiply_one_left multiply_rationalEq_congr
  rationalEq_of_eq reciprocal reciprocal_guard recode_eq_of_rationalEq subtract
  subst_reciprocal subst_subtract)
open RationalFiniteSum (canonical_equal)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalLiftChainExchange (ratProd_congr_bounded)
open RationalNormalForm (normalize_well_formed normalize_fixed_point)
open RationalRepresentations (represents_add represents_multiply represents_negative)
open RationalScalarDeterminantGaussianEmbedding (product subst_product)
open RationalScalarPowerGaussianEmbedding (power subst_power)
open private nz_ratio from IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalTwistFactor

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q : PTm 2} {q N x : PTm n}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk _ t)

theorem reciprocal_natCode (h : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] reciprocal (natCode q) ≐ normalize (ZT.ofNat one) q := by
  have e : Γ ⊢[PRAAx] multiply (normalize (ZT.ofNat one) q) (natCode q) ≐ scalarOne := by
    refine canonical_equal _ _ _ _ _ _ (multiply_guard _ _) (normalize_well_formed _ _ (le_refl one))
      (represents_multiply _ _ _ _ _ _ (normalize_preserves_value _ _ h) (natCode_represents _))
      (natCode_represents one) (positive_product h (le_refl one)) (le_refl one) ?_
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat]
    ipra_simps
    ring
  have d := divide_of_product (nz_ratio h (le_refl one)) (rationalEq_of_eq e.eqSymm)
  have r := (multiply_one_left (Γ := Γ) (reciprocal (natCode q))).eqTrans
    (normalize_fixed_point _ (reciprocal_guard _))
  exact (r.eqSymm.eqTrans (normalize_fixed_point _ (multiply_guard _ _)).eqSymm).eqTrans
    ((recode_eq_of_rationalEq d).eqTrans (normalize_fixed_point _ (normalize_well_formed _ _ h)))

theorem one_sub_reciprocal (h : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] normalize (ZT.ofNat (pred q)) q ≐ subtract scalarOne (reciprocal (natCode q)) := by
  ipra_rw [reciprocal_natCode h] using [subst_subtract]
  refine canonical_equal _ _ _ _ _ _ (normalize_well_formed _ _ h) (add_guard _ _)
    (normalize_preserves_value _ _ h) (represents_add _ _ _ _ _ _ (natCode_represents one)
      (represents_negative _ _ _ (normalize_preserves_value _ _ h)))
    h (positive_product (le_refl one) h) ?_
  ipra_lc -𝔞 q * natEq (Common.pos_of_one_le h)

def inverseFactor (q k : PTm n) :=
  subtract scalarOne (reciprocal (power (natCode q) (succ k)))

ipra_subst inverseFactor [subst_subtract,subst_reciprocal,subst_power,subst_natCode]

theorem factor_eq (k : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] factor q k ≐ inverseFactor q k := by
  unfold inverseFactor
  ipra_rw [power_natCode] using [subst_subtract,subst_reciprocal]
  exact one_sub_reciprocal (pw_one_le hq _)

def inverseBody : PTm 2 := inverseFactor (fstT (var 1)) (sndT (var 1)+var 0)

def inversePlace (q r t : PTm n) := product inverseBody r (pairT q t)

def inversePlaceBody (Q : PTm 2) : PTm 2 :=
  inversePlace (inst2 Q (var 0) (fstT (var 1))) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

/-- (∏ Qw)^(r t) ∏w ∏_{j<r} (1 − 1/Qw^(t+j+1)). -/
def expansion (Q : PTm 2) (N x r t : PTm n) :=
  multiply (power (natCode (ap2 (prodF Q) N x)) (r*t))
    (product (inversePlaceBody Q) N (pairT x (pairT r t)))

ipra_subst inversePlace [subst_product,subst_pairT]
ipra_subst expansion [subst_multiply,subst_power,subst_natCode,subst_product,subst_pairT]

theorem inverse_at (q t j : PTm n) :
    Γ ⊢[PRAAx] inst2 inverseBody j (pairT q t) ≐ inverseFactor q (t+j) := by
  unfold inverseBody
  rw [inst2,subst_inverseFactor]
  simp only [subst_fstT,subst_sndT,PTm.subst_add,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair] using [subst_inverseFactor]

theorem inverse_place_at (Q : PTm 2) (x r t w : PTm n) :
    Γ ⊢[PRAAx] inst2 (inversePlaceBody Q) w (pairT x (pairT r t)) ≐
      inversePlace (inst2 Q w x) r t := by
  unfold inversePlaceBody
  rw [inst2,subst_inversePlace]
  simp only [subst_inst2,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_rw [fst_pair,snd_pair,fst_pair,snd_pair] using [subst_inversePlace,subst_inst2]

theorem place_eq (r t : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rationalEq (place q r t) (inversePlace q r t) := by
  refine ratProd_congr_bounded factorBody inverseBody r (pairT q t) (pairT q t) ?_
  ipra_enter [_hi] with [hq] using [subst_pairT]
  ipra_rw [factor_at,inverse_at] using [subst_rationalEq]
  exact rationalEq_of_eq (factor_eq _ hq)

theorem twistFactor_eq (r t : PTm n) (hn : Γ ⊢[PRAAx] norms Q N x) :
    Γ ⊢[PRAAx] twistFactor Q N x r t ≐ expansion Q N x r t := by
  refine multiply_rationalEq_congr (rationalEq_of_eq (power_natCode _ _).eqSymm)
    (ratProd_congr_bounded (placeBody Q) (inversePlaceBody Q) N
      (pairT x (pairT r t)) (pairT x (pairT r t)) ?_)
  ipra_enter [hi] using [subst_pairT]
  ipra_rw [place_at,inverse_place_at] using [subst_rationalEq]
  exact place_eq _ _ (le_trans Common.one_le_two (hn.allOpen.wk.impE hi))

#print axioms place_eq
#print axioms twistFactor_eq
#print axioms reciprocal_natCode
#print axioms one_sub_reciprocal
#print axioms factor_eq

end LeanProofs.IPRA.Analysis.RationalTwistFactor
