import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSylvesterFiber
import IPRADerivations.Foundations.FiniteFiberGrouping
import IPRADerivations.Foundations.FilteredEnumerationCode

/-! # A packed solution from a nonempty affine Sylvester fiber

The selector uses rank zero in the same filtered enumeration that
counts the fiber. The witness is available at composite moduli too. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports


open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank sel sel_spec)
open LeanProofs.IPRA.Foundations.FilteredEnumerationCode (subst_sel)
open LeanProofs.IPRA.Foundations.BoundedReflection (inst2_sgB)
open LeanProofs.IPRA.Foundations.FiniteFiberGrouping (sg_eqb)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m t W T Y : PTm n}

def affineChoice (p m t W T Y : PTm n) :=
  sel affineHomTest zero (size p m t) (affineHomData p m t W T Y)

ipra_subst affineChoice [subst_sel,subst_size,subst_affineHomData]

theorem affineHomCount_rank (p m t W T Y : PTm n) :
    Γ ⊢[PRAAx] affineHomCount p m t W T Y ≐
      rank affineHomTest (size p m t) (affineHomData p m t W T Y) := by
  refine sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_affineHomData]
  rw [inst2_sgB]
  ipra_scope i sh Δ shifting [p,m,t,W,T,Y]
  have e := affineHomTest_at (Γ := Δ) p' m' t' W' T' Y' i
  exact e.eqTrans ((Common.congrSg e).eqTrans (sg_eqb _ _)).eqSymm

theorem affineChoice_spec (pos : Γ ⊢[PRAAx] le one (affineHomCount p m t W T Y)) :
    let Z := affineChoice p m t W T Y
    Γ ⊢[PRAAx] lt Z (size p m t) ⋏ add p m t (mul p m m t W Z) Y ≐ mul p m t t Z T := by
  have a := sel_spec (r := zero) affineHomTest
    (le_congr (.eqRefl _) (affineHomCount_rank p m t W T Y) pos)
  exact .andI a.andE₁ (eq_of_eqb_ne (.impI
    (a.andE₂.andE₁.wk.impE ((affineHomTest_at _ _ _ _ _ _ _).eqTrans .hyp0))))

#print axioms affineHomCount_rank
#print axioms affineChoice_spec

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
