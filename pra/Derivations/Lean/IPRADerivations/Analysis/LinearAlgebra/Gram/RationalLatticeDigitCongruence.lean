import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeResidue

/-! # Integral congruence implies equality of lattice digits -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open RationalArgmin (rationalEq)
open RationalArithmetic (represents multiply add_guard multiply_guard)
open RationalDivision (subtract)
open RationalSignedInteger (code_of_value represents_one)
open RationalIntegerNormalization (integerCode)
open RationalSupMetric (numeratorOf denominatorOf)
open private whole read_whole integral_value from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeResidue

variable {n : ℕ} {Γ : List (Fm PTm n)} {q x y z : PTm n}

private theorem unique_integer {u v : ZT n}
    (eq : Γ ⊢[PRAAx] rationalEq (integerCode u) (integerCode v)) : Γ ⊢[PRAAx] ZT.eq u v := by
  have den (a : ZT n) : Γ ⊢[PRAAx] denominatorOf (integerCode a) ≐ one :=
    congrSucc (snd_pair _ zero)
  have first := ZT.toZ_eq (represents_one (Γ := Γ) u)
  have last := ZT.toZ_eq (represents_one (Γ := Γ) v)
  have cross := ZT.toZ_eq (RationalGaussianEmbedding.rational_cross _ _ eq)
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat,Q.sound (den u),Q.sound (den v),Q.mk_one,map_one,mul_one]
    at first last cross
  exact first.trans (cross.trans last.symm)

private theorem digit_unique (w : ZT n) (hx : Γ ⊢[PRAAx] lt x q) (hy : Γ ⊢[PRAAx] lt y q)
    (h : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat x - ZT.ofNat y) (ZT.ofNat q * w)) : Γ ⊢[PRAAx] x ≐ y := by
  have sum : Γ ⊢[PRAAx] q * w.neg + x ≐ q * w.pos + y := by
    change Γ ⊢[PRAAx] x+zero+(q*w.neg+zero*w.pos) ≐ q*w.pos+zero*w.neg+(zero+y) at h
    ipra_lc natEq h
  exact (euclid_unique sum hx hy).andE₂

theorem digit_congruent (hq : Γ ⊢[PRAAx] le one q)
    (ix : Γ ⊢[PRAAx] denominatorOf x ≐ one) (iy : Γ ⊢[PRAAx] denominatorOf y ≐ one)
    (iz : Γ ⊢[PRAAx] denominatorOf z ≐ one)
    (e : Γ ⊢[PRAAx] rationalEq (subtract x y) (multiply (natCode q) z)) :
    Γ ⊢[PRAAx] digit q x ≐ digit q y := by
  have sub := code_of_value (add_guard _ _) (GaussianRationalHorner.scalar_add_same _ _ _ _ _
    (le_refl one) (integral_value ix) (RationalRepresentations.represents_negative _ _ _ (integral_value iy)))
  have mul := code_of_value (multiply_guard _ _) (GaussianRationalHorner.scalar_congr
    (.eqRefl _) (ZT.derive rfl) (one_mul _)
    (RationalRepresentations.represents_multiply _ _ _ _ _ _ (natCode_represents q) (integral_value iz)))
  have h := unique_integer (RationalArgmin.rationalEq_congr sub mul e)
  refine digit_unique (numeratorOf z - whole q x + whole q y) (digit_lt x hq) (digit_lt y hq) ?_
  ipra_lc ZT.toZ_eq h - ZT.toZ_eq (read_whole x hq) + ZT.toZ_eq (read_whole y hq)

#print axioms digit_congruent

end LeanProofs.IPRA.Analysis.RationalLatticeBox
