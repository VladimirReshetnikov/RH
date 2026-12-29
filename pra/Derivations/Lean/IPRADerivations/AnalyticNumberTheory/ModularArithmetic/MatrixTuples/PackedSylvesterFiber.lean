import IPRADerivations.Combinatorics.FiberTranslations
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCosetAlgebra
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedIntertwinerCount

/-! # Counting solutions of an affine Sylvester equation

Translation by one solution identifies the intertwiners with all
solutions of W X + Y = X T over any positive modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Algebra.WordTranslations (translate translate_at permutations)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds subst_embeds identifies_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m t W T Y Z : PTm n}

def affineHomData (p m t W T Y : PTm n) := pairT (homData p m t W T) Y

def affineHomTest : PTm 2 :=
  let a := fstT (fstT (var 1))
  let p := fstT a
  let m := fstT (sndT a)
  let t := sndT (sndT a)
  let b := sndT (fstT (var 1))
  eqb (add p m t (mul p m m t (fstT b) (var 0)) (sndT (var 1)))
    (mul p m t t (var 0) (sndT b))

def affineHomCount (p m t W T Y : PTm n) :=
  ap2 (sumF affineHomTest) (size p m t) (affineHomData p m t W T Y)

ipra_subst affineHomData [subst_homData]
ipra_subst affineHomCount [subst_size,subst_affineHomData]

theorem affineHomTest_at (p m t W T Y X : PTm n) :
    Γ ⊢[PRAAx] inst2 affineHomTest X (affineHomData p m t W T Y) ≐
      eqb (add p m t (mul p m m t W X) Y) (mul p m t t X T) := by
  unfold affineHomData homData shape
  ipra_eval [affineHomTest,subst_eqb,subst_add,subst_mul]

theorem translate_affineHomTest (X : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hz : Γ ⊢[PRAAx] add p m t (mul p m m t W Z) Y ≐ mul p m t t Z T) :
    Γ ⊢[PRAAx] inst2 affineHomTest (add p m t X Z) (affineHomData p m t W T Y) ≐
      inst2 homTest X (homData p m t W T) := by
  have e := (add_eq p m t (mul_add m m t W X Z hp) (.eqRefl Y)).eqTrans
    ((add_assoc m t _ _ _ hp).eqTrans (add_eq p m t (.eqRefl _) hz))
  refine (affineHomTest_at _ _ _ _ _ _ _).eqTrans ?_
  refine (Common.congrEqb e (add_mul m t t X Z T hp)).eqTrans ?_
  exact (eqb_add _ hp (mul_lt _ _ _ _ _ hp) (mul_lt _ _ _ _ _ hp)).eqTrans
    (homTest_at _ _ _ _ _ _).eqSymm

theorem affine_homCount (hp : Γ ⊢[PRAAx] le one p)
    (hz : Γ ⊢[PRAAx] add p m t (mul p m m t W Z) Y ≐ mul p m t t Z T) :
    Γ ⊢[PRAAx] affineHomCount p m t W T Y ≐ homCount p m t W T := by
  have perm : Γ ⊢[PRAAx] embeds (translate false (var 0)) (translate true (var 0))
      (size p m t) (size p m t) (pairT Z (pairT zero (Algebra.WordTranslations.args p (t*m) zero))) := by
    ipra_rw [size_eq] using [subst_embeds]
    exact permutations _ _ _ _ _ hp
  unfold affineHomCount homCount
  refine Prf.eqSymm (identifies_sum (.andI perm ?_))
  ipra_enter [_hi] with [hp,hz] using [subst_size,subst_homData,subst_affineHomData,
    subst_inst2,subst_add,subst_mul,Algebra.WordTranslations.subst_args]
  refine Prf.eqSymm (Prf.eqTrans ?_ (translate_affineHomTest _ hp hz))
  exact congrInst2 _ (translate_at false (var 0) _ _ zero zero _ _) (.eqRefl _)

#print axioms affineHomTest_at
#print axioms translate_affineHomTest
#print axioms affine_homCount

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
