import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisLift

/-! # Lifting a basis change between two powers of the same base

Lift the forward matrix entrywise and compute its inverse at the
higher precision. Uniqueness recovers the original inverse after
reduction, even when the exponents do not divide one another. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 19200

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d s m K L U V q Q : PTm n}

theorem basisChange.of_reduction (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (hs : Γ ⊢[PRAAx] le one s)
    (hu : Γ ⊢[PRAAx] lt U (size (pw p s) m m))
    (red : Γ ⊢[PRAAx] changeBase (pw p s) (pw p d) m m U ≐ K)
    (b : Γ ⊢[PRAAx] basisChange (pw p d) m K L) :
    Γ ⊢[PRAAx] basisChange (pw p s) m U (frameInverse (pw p s) m m U) := by
  have pos := le_trans Common.one_le_two hp
  have div := Common.dvd_pw p hd
  have low := changeBase_basis hp (le_trans hp (le_base_pw hd)) div b
  have e := changeBase_comp (pw p s) m m U pos (pw_one_le pos d) div
  exact basisChange_lift hp hs hu (e.eqSymm.eqTrans (changeBase_eq _ _ _ _ red)) low

theorem basisChange.higher (hp : Γ ⊢[PRAAx] le two p)
    (hd : Γ ⊢[PRAAx] le one d) (higher : Γ ⊢[PRAAx] le d s)
    (b : Γ ⊢[PRAAx] basisChange (pw p d) m K L) :
    let P := pw p d
    let H := pw p s
    let A := changeBase P H m m K
    let B := frameInverse H m m A
    Γ ⊢[PRAAx] basisChange H m A B ⋏ changeBase H P m m A ≐ K ⋏ changeBase H P m m B ≐ L := by
  have pos := le_trans Common.one_le_two hp
  have hs := le_trans hd higher
  have k := changeBase_section (pw_one_le pos d) (pw_le_pw_exp pos higher) b.andE₁
  have hi := basisChange.of_reduction hp hd hs
    (changeBase_lt (pw p d) m m K (pw_one_le pos s)) k b
  exact .andI hi (.andI k (changeBase_inverse (le_trans hp (le_base_pw hd))
    (le_trans hp (le_base_pw hs)) (Common.pw_dvd_of_le p higher) hi k b))

theorem changeBase_conjugate (i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hQ : Γ ⊢[PRAAx] le one Q) (div : Γ ⊢[PRAAx] dvd q Q)
    (ku : Γ ⊢[PRAAx] changeBase Q q m m U ≐ K) (lv : Γ ⊢[PRAAx] changeBase Q q m m V ≐ L) :
    Γ ⊢[PRAAx] changeBase Q q m m (conjugate Q m U V i) ≐
      conjugate q m K L (changeBase Q q m m i) := by
  have e := (changeBase_mul m m m U i hq hQ div).eqTrans (mul_eq _ _ _ _ ku (.eqRefl _))
  exact (changeBase_mul m m m (mul Q m m m U i) V hq hQ div).eqTrans (mul_eq _ _ _ _ e lv)

#print axioms basisChange.of_reduction
#print axioms basisChange.higher
#print axioms changeBase_conjugate

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
