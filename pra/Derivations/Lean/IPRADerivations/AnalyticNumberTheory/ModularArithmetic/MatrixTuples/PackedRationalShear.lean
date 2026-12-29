import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedAffineSolution
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalScaling
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearDistribution

/-! # Counting shears from an integral rational solution

Lift each residue digit to a natural number in the rational table.
Packing at any prime power gives the same entries as changing the
base of the original word. The natural multiplier on W X therefore
becomes exactly the right scalar action in the shear target. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.Table (cell subst_cell table subst_table)
open RationalBlockTriangular (matAdd)
open RationalDeterminantPrimeIntegral (subst_integral)
open RationalMatrixAlgebra (matMul integralRect integralRectRow integral_congr integralRect_matMul)
open RationalMatrixScaling (scaleMat integralRect_scaleMat)
open RationalMatrixValuation (modAt)
open RationalPrimeDivisibility (nat_integral scalar_residue scalar_residue_lt subst_scalarResidue
  residues q_agree_embed)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q k m t W T X Z R i j : PTm n}

private def liftDigit : PTm 3 :=
  let a := sndT (var 2)
  natCode (entry (fstT (var 2)) (fstT a) (sndT a) (var 0) (var 1))

def rationalLift (q m t R : PTm n) := table liftDigit m t (pairT q (pairT m R))

ipra_subst rationalLift [subst_table,subst_pairT]

theorem rationalLift_at (q R : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] cell (rationalLift q m t R) i j ≐ natCode (entry q m R i j) := by
  ipra_table hi hj [liftDigit,subst_natCode,subst_entry]

theorem integral_rationalLift (q m t R : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p (rationalLift q m t R) m t := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [hp] using [Fermat.subst_prime,subst_cell,subst_rationalLift,subst_integral]
  exact integral_congr (.eqRefl _) (rationalLift_at _ _ hi hj).eqSymm (nat_integral _ _ hp)

theorem localPack_rationalLift (q k m t R : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] localPack p k m t (rationalLift q m t R) ≐ changeBase q (pw p k) m t R := by
  have h := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  refine ext h (localPack_lt _ _ _ _ hp) (changeBase_lt _ _ _ _ h) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,h] using [Fermat.subst_prime,subst_ap2,subst_entry,subst_localPack,
    subst_changeBase,subst_rationalLift]
  refine ipra_chain [localPack_at _ _ hp hi hj,?_,← changeBase_at _ _ h hi hj]
  ipra_rw [rationalLift_at _ _ hi hj] using [subst_scalarResidue,rem]
  exact ipra_chain [← (Division.div_mod_of_lt (Common.pos_of_one_le h)
    (scalar_residue_lt _ _ _ hp)).andE₂,
    ← residues hp (q_agree_embed hp (scalar_residue _ _ _ hp (nat_integral _ _ hp)))]

theorem localPack_shearTarget (H : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (iw : Γ ⊢[PRAAx] integralRect p W m m) (ix : Γ ⊢[PRAAx] integralRect p X m t)
    (hx : Γ ⊢[PRAAx] localPack p k m t X ≐ changeBase q (pw p k) m t R) :
    Γ ⊢[PRAAx] localPack p k m t (scaleMat (natCode H) (matMul W X m m t) m t) ≐
      shearTarget q (pw p k) m t (localPack p k m m W) H R := by
  have e := (localPack_mul k hp iw ix).eqTrans (mul_eq _ _ _ _ (.eqRefl _) hx)
  exact ipra_chain [localPack_natScale H hp hk (integralRect_matMul _ _ _ _ _ _ hp iw ix),
    scalarMatrix_slide H (le_trans hp.andE₁ (le_base_pw hk)) (localPack_lt _ _ _ _ hp),
    mul_eq _ _ _ _ e (.eqRefl _)]

theorem shearCount_of_modAt (H : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (iw : Γ ⊢[PRAAx] integralRect p W m m) (it : Γ ⊢[PRAAx] integralRect p T t t)
    (ix : Γ ⊢[PRAAx] integralRect p X m t) (iz : Γ ⊢[PRAAx] integralRect p Z m t)
    (hx : Γ ⊢[PRAAx] localPack p k m t X ≐ changeBase q (pw p k) m t R)
    (eq : Γ ⊢[PRAAx] modAt p k
      (matAdd (matMul W Z m m t) (scaleMat (natCode H) (matMul W X m m t) m t) m t)
      (matMul Z T m t t) m t) :
    let A := localPack p k m m W
    let B := localPack p k t t T
    Γ ⊢[PRAAx] shearCount q (pw p k) m t A B H R ≐ homCount (pw p k) m t A B := by
  intro A B
  have iy := integralRect_scaleMat _ _ _ _ _ hp (nat_integral p H hp)
    (integralRect_matMul _ _ _ _ _ _ hp iw ix)
  refine Prf.eqTrans ?_ (affine_count_modAt hp iw it iy iz eq)
  unfold shearCount affineHomCount affineHomData
  exact congrAp2 _ (.eqRefl _)
    (congrPairT (.eqRefl _) (localPack_shearTarget H hp hk iw ix hx).eqSymm)

theorem shearCount_lift_modAt (H R : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (iw : Γ ⊢[PRAAx] integralRect p W m m) (it : Γ ⊢[PRAAx] integralRect p T t t)
    (iz : Γ ⊢[PRAAx] integralRect p Z m t)
    (eq : let X := rationalLift p m t R
      Γ ⊢[PRAAx] modAt p k
        (matAdd (matMul W Z m m t) (scaleMat (natCode H) (matMul W X m m t) m t) m t)
        (matMul Z T m t t) m t) :
    let A := localPack p k m m W
    let B := localPack p k t t T
    Γ ⊢[PRAAx] shearCount p (pw p k) m t A B H R ≐ homCount (pw p k) m t A B :=
  shearCount_of_modAt H hp hk iw it (integral_rationalLift p m t R hp) iz
    (localPack_rationalLift p k m t R hp) eq

#print axioms rationalLift_at
#print axioms integral_rationalLift
#print axioms localPack_rationalLift
#print axioms localPack_shearTarget
#print axioms shearCount_of_modAt
#print axioms shearCount_lift_modAt

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
