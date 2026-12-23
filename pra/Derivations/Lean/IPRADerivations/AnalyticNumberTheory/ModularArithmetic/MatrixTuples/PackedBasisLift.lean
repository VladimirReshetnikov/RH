import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCongruenceGain
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBasisChange
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRightUnits
import IPRADerivations.Core.InductTactics

/-! # A square matrix invertible modulo p is invertible modulo every p^a

For XU = 0, multiply by a lift of the residue inverse on the right.
The result XW = 0 has W congruent to the identity. Each step from
p^i to p^(i+1) now just replaces W by the identity in that product.
Once the entire left kernel vanishes, the existing frame search gives
a certified inverse. The base need only be at least two. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {Q p a r t X W U V L R : PTm n}

theorem changeBase_basis (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q)
    (div : Γ ⊢[PRAAx] dvd p Q) (u : Γ ⊢[PRAAx] basisChange Q t U V) :
    Γ ⊢[PRAAx] basisChange p t (changeBase Q p t t U) (changeBase Q p t t V) := by
  have h := le_trans Common.one_le_two hp
  refine .andI (changeBase_lt _ _ _ _ h) (.andI (changeBase_lt _ _ _ _ h) ?_)
  exact (changeBase_mul _ _ _ _ _ h (le_trans Common.one_le_two hQ) div).eqSymm.eqTrans
    ((changeBase_eq _ _ _ _ u.andE₂.andE₂).eqTrans (changeBase_unit _ hp hQ))

theorem changeBase_inverse (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q)
    (div : Γ ⊢[PRAAx] dvd p Q) (u : Γ ⊢[PRAAx] basisChange Q t U V)
    (e : Γ ⊢[PRAAx] changeBase Q p t t U ≐ L) (b : Γ ⊢[PRAAx] basisChange p t L R) :
    Γ ⊢[PRAAx] changeBase Q p t t V ≐ R := by
  have v := (changeBase_basis hp hQ div u).andE₂
  have left := (mul_eq p t t t (.eqRefl _) e.eqSymm).eqTrans v.andE₂
  exact (mul_restore hp (basisChange_reverse hp b) v.andE₁).eqSymm.eqTrans
    ((mul_eq _ _ _ _ left (.eqRefl _)).eqTrans (unit_mul hp b.andE₂.andE₁))

private theorem annihilator_next (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q)
    (div : Γ ⊢[PRAAx] dvd (pw p (succ a)) Q) (hx : Γ ⊢[PRAAx] lt X (size Q r t))
    (hw : Γ ⊢[PRAAx] changeBase Q p t t W ≐ unit p t) (z : Γ ⊢[PRAAx] mul Q r t t X W ≐ zero)
    (ih : Γ ⊢[PRAAx] changeBase Q (pw p a) r t X ≐ zero) :
    Γ ⊢[PRAAx] changeBase Q (pw p (succ a)) r t X ≐ zero := by
  have h := le_trans Common.one_le_two hp
  have q := le_trans Common.one_le_two hQ
  have gain := changeBase_mul_gain (pw_one_le h a) h q (dvd_congr_left (pw_succ p a) div)
    ih (hw.eqTrans (changeBase_unit t hp hQ).eqSymm)
  ipra_rw [pw_succ] using [subst_changeBase]
  exact (changeBase_eq _ _ _ _ (mul_unit hQ hx)).eqSymm.eqTrans
    (gain.eqSymm.eqTrans ((changeBase_eq _ _ _ _ z).eqTrans
      (changeBase_zero _ _ (Common.one_le_mul _ _ (pw_one_le h a) h) q)))

theorem annihilator_precision (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q)
    (div : Γ ⊢[PRAAx] dvd (pw p a) Q) (hx : Γ ⊢[PRAAx] lt X (size Q r t))
    (hw : Γ ⊢[PRAAx] changeBase Q p t t W ≐ unit p t) (z : Γ ⊢[PRAAx] mul Q r t t X W ≐ zero) :
    Γ ⊢[PRAAx] changeBase Q (pw p a) r t X ≐ zero := by
  ipra_induct_upto a using [subst_changeBase]
  · ipra_rw [pw_zero] using [subst_changeBase]
    exact changeBase_one _ _ _ _
  ipra_step [ih,hi] with [hp,hQ,div,hx,hw,z] using
    [subst_changeBase,subst_size,subst_unit,subst_mul,dvd]
  exact annihilator_next hp hQ (dvd_trans_all (Common.pw_dvd_of_le _ hi) div) hx hw z ih

theorem zero_of_mul_lift (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] le one a)
    (hx : Γ ⊢[PRAAx] lt X (size (pw p a) r t))
    (e : Γ ⊢[PRAAx] changeBase (pw p a) p t t U ≐ L)
    (b : Γ ⊢[PRAAx] basisChange p t L R) (z : Γ ⊢[PRAAx] mul (pw p a) r t t X U ≐ zero) :
    Γ ⊢[PRAAx] X ≐ zero := by
  let Q := pw p a
  let V := changeBase p Q t t R
  have h := le_trans Common.one_le_two hp
  have hQ := le_trans hp (le_base_pw ha)
  have q := le_trans Common.one_le_two hQ
  have right := (changeBase_mul t t t U V h q (Common.dvd_pw p ha)).eqTrans
    ((mul_eq _ _ _ _ e (changeBase_section h (le_base_pw ha) b.andE₂.andE₁)).eqTrans
      (basisChange_reverse hp b))
  have kill := (mul_assoc r t t t X U V q).eqSymm.eqTrans
    ((mul_eq _ _ _ _ z (.eqRefl V)).eqTrans (zero_mul_matrix _ _ _ _ q))
  exact (changeBase_self q hx).eqSymm.eqTrans
    (annihilator_precision hp hQ (dvd_refl Q) hx right kill)

theorem basisChange_lift (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] le one a)
    (hu : Γ ⊢[PRAAx] lt U (size (pw p a) t t))
    (e : Γ ⊢[PRAAx] changeBase (pw p a) p t t U ≐ L) (b : Γ ⊢[PRAAx] basisChange p t L R) :
    let Q := pw p a
    Γ ⊢[PRAAx] basisChange Q t U (frameInverse Q t t U) := by
  have q := le_trans (le_trans Common.one_le_two hp) (le_base_pw ha)
  refine .andI hu (frameInverse_spec (frame_of_trivial_target q (trivial_of_zero q ?_)))
  ipra_enter [hx,z] with [hp,ha,q,e,b] using [subst_size,subst_mul,subst_changeBase,subst_basisChange]
  exact zero_of_mul_lift hp ha hx e b (z.eqSymm.eqTrans (zero_mul_matrix _ _ _ _ q))

theorem basisChange_section (hp : Γ ⊢[PRAAx] le two p) (ha : Γ ⊢[PRAAx] le one a)
    (b : Γ ⊢[PRAAx] basisChange p t L R) :
    let Q := pw p a
    let U := changeBase p Q t t L
    Γ ⊢[PRAAx] basisChange Q t U (frameInverse Q t t U) := by
  have h := le_trans Common.one_le_two hp
  exact basisChange_lift hp ha (changeBase_lt _ _ _ _ (pw_one_le h a))
    (changeBase_section h (le_base_pw ha) b.andE₁) b

#print axioms changeBase_basis
#print axioms changeBase_inverse
#print axioms annihilator_precision
#print axioms zero_of_mul_lift
#print axioms basisChange_lift
#print axioms basisChange_section

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
