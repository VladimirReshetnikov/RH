import IPRADerivations.Foundations.BlockCoordinates
import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianRationalLagrangeCardinals
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianSignedScalar

/-! # Kronecker delta in block coordinates -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianBlockDelta

open_ipra
open LeanProofs.IPRA.Foundations.BlockCoordinates (coordinates)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SourceCoefficientReductionSignedScalar
  (signed signed_congr_parts subst_signed signed_zero signed_one)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def axes : PTm 3 := eqb (var 1) (var 0)

theorem axis (i j z : PTm n) :
    Γ ⊢[PRAAx] signed (inst3 axes i j z) zero ≐ GaussianRationalFiberVandermonde.delta j i := by
  change Γ ⊢[PRAAx] signed (Syn.subst ![i,j,z] axes) zero ≐ _
  simp only [axes,subst_eqb,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
  ipra_rcases eq_or_ne j i as h | h
  · ipra_rw [eqb_of_eq h,signed_one,delta_equal _ _ h] using [subst_signed]
  · ipra_rw [eqb_of_ne h,signed_zero,delta_unequal _ _ h] using [subst_signed]

theorem unit_entry (i j m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] signed (eqb (quo i m) (quo j m)*eqb (rem i m) (rem j m)) zero ≐
      GaussianRationalFiberVandermonde.delta i j := by
  refine (signed_congr_parts (coordinates i j m hm).eqSymm (.eqRefl _)).eqTrans ?_
  have e := axis (Γ := Γ) j i zero
  change Γ ⊢[PRAAx] signed (Syn.subst ![j,i,zero] axes) zero ≐ _ at e
  simpa only [axes,subst_eqb,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero] using e

#print axioms unit_entry

end LeanProofs.IPRA.Analysis.GaussianBlockDelta
