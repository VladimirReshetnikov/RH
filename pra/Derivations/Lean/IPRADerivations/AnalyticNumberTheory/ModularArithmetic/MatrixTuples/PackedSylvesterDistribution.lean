import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSylvesterFiber
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSylvesterBlock
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorner

/-! # Equal Sylvester fiber counts from a separating polynomial

Let P kill W and take the value hI on T. Then every hX occurs as
Z T − W Z with multiplicity equal to the number of intertwiners.
The residue of h need not be a unit and no inverse is computed. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m t W X T Z H D y k h : PTm n} {F : PTm 2}

theorem triangular_affine_count (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ m+t)
    (comm : Γ ⊢[PRAAx] mul p N N N (triangular p N m t W X T) (triangular p N m t zero Z H) ≐
      mul p N N N (triangular p N m t zero Z H) (triangular p N m t W X T)) :
    Γ ⊢[PRAAx] affineHomCount p m t W T (mul p m t t X H) ≐ homCount p m t W T :=
  affine_homCount (le_trans Common.one_le_two hp) (triangular_sylvester_equation hp hn comm)

theorem horner_affine_count (hp : Γ ⊢[PRAAx] le two p)
    (hx : Γ ⊢[PRAAx] lt X (size p m t)) (ht : Γ ⊢[PRAAx] lt T (size p t t))
    (hw : Γ ⊢[PRAAx] horner F p m W y k ≐ zero) :
    Γ ⊢[PRAAx] affineHomCount p m t W T (mul p m t t X (horner F p t T y k)) ≐ homCount p m t W T :=
  affine_homCount (le_trans Common.one_le_two hp) (horner_sylvester_equation hp hx ht hw)

/-- A left multiple of the value on T suffices. Multiplying X by D
first avoids any commutation or invertibility condition on D. -/
theorem multiple_affine_count (X : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (ht : Γ ⊢[PRAAx] lt T (size p t t)) (hw : Γ ⊢[PRAAx] horner F p m W y k ≐ zero)
    (hd : Γ ⊢[PRAAx] mul p t t t D (horner F p t T y k) ≐ H) :
    Γ ⊢[PRAAx] affineHomCount p m t W T (mul p m t t X H) ≐ homCount p m t W T := by
  have l := le_trans Common.one_le_two hp
  have e := (mul_assoc m t t t X D (horner F p t T y k) l).eqTrans
    (mul_eq _ _ _ _ (.eqRefl _) hd)
  ipra_rw [e.eqSymm] using [subst_affineHomCount]
  exact horner_affine_count hp (mul_lt _ _ _ _ _ l) ht hw

theorem scalar_affine_count (hp : Γ ⊢[PRAAx] le two p)
    (hx : Γ ⊢[PRAAx] lt X (size p m t)) (ht : Γ ⊢[PRAAx] lt T (size p t t))
    (hw : Γ ⊢[PRAAx] horner F p m W y k ≐ zero)
    (hs : Γ ⊢[PRAAx] horner F p t T y k ≐ scalarMatrix p t h) :
    Γ ⊢[PRAAx] affineHomCount p m t W T (mul p m t t X (scalarMatrix p t h)) ≐ homCount p m t W T := by
  ipra_rw [hs.eqSymm] using [subst_affineHomCount,subst_mul]
  exact horner_affine_count hp hx ht hw

#print axioms triangular_affine_count
#print axioms horner_affine_count
#print axioms multiple_affine_count
#print axioms scalar_affine_count

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
