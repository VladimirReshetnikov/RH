import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.Smooth
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFiniteSum
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentations
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.SignedSums

/-! Finite rational sums can retain a common positive denominator and
accumulate only the actual signed numerators. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalSignedCommonDenominator

open_ipra
open RationalArithmetic (add represents subst_represents)
open RationalIntegerNormalization (normalize normalize_preserves_value normalize_integer)
open RationalNormalForm (wellFormed normalize_well_formed)
open RationalSupMetric (denominatorOf)
open RationalRepresentations (represents_add)
open RationalFiniteSum (sum subst_sum)
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (rem_one)
open LeanProofs.IPRA.AnalyticNumberTheory.Smooth (dvd_mul_mul)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_trans' dvd_le')
open RationalArgmin (denominator_positive)
open RationalIntegerNormalization (positive_form)
open RationalFiniteSum (term denominator denominator_zero denominator_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk _ t)

theorem rescale (a D R : PTm n) (u : ZT n) (h : Γ ⊢[PRAAx] represents a u D) :
    Γ ⊢[PRAAx] represents a (ZT.ofNat R*u) (R*D) := by
  ipra_lc [represents] 𝔞(R)*ZT.toZ_eq h

theorem add_same (a b D : PTm n) (u v : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (ha : Γ ⊢[PRAAx] represents a u D) (hb : Γ ⊢[PRAAx] represents b v D) :
    Γ ⊢[PRAAx] represents (add a b) (u+v) D := by
  apply DiophantineNumberTheory.MinkowskiCenters.integer_cancel D _ _ hD
  ipra_lc [represents] ZT.toZ_eq (represents_add a b u v D D ha hb)

theorem represented_normalize (a D : PTm n) (u : ZT n)
    (hD : Γ ⊢[PRAAx] le one D) (canonical : Γ ⊢[PRAAx] wellFormed a)
    (h : Γ ⊢[PRAAx] represents a u D) :
    Γ ⊢[PRAAx] a ≐ normalize u D :=
  RationalFiniteSum.canonical_equal _ _ _ _ _ _ canonical (normalize_well_formed u D hD)
    h (normalize_preserves_value u D hD) hD hD (.eqRefl _)

private theorem subst_signed_sum {m : ℕ} (σ : Fin n → PTm m) (b : ZB) (N x : PTm n) :
    ZT.subst σ (b.sum N x) = b.sum (Syn.subst σ N) (Syn.subst σ x) := by
  simp only [ZB.sum,ZT.subst,subst_ap2]

theorem sum_represents (f : PTm 2) (b : ZB) (N x y D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      represents (inst2 f (var 0) (Syn.shift x)) (b.val (var 0) (Syn.shift y)) (Syn.shift D))) :
    Γ ⊢[PRAAx] represents (sum f N x) (b.sum N y) D := by
  ipra_induct_upto N (by trivial) using [subst_represents,subst_sum,subst_signed_sum]
  · have e : Γ ⊢[PRAAx] normalize (b.sum zero y) D ≐ sum f zero x :=
      (normalize_integer _ _ _ hD (by ipra_lc [ZB.toZ_sum_zero])).eqTrans (RationalFiniteSum.sum_zero f x).eqSymm
    ipra_rw [← e]
    exact normalize_preserves_value _ _ hD
  · let i : PTm (n+1) := var 0
    let y' := Syn.shift y
    let D' := Syn.shift D
    let x' := Syn.shift x
    let Δ := lt i (Syn.shift N) :: represents (sum f i x') (b.sum i y') D' :: Γ.map Fm.shift
    have h := add_same (Γ := Δ) (sum f i x') (inst2 f i x') D' (b.sum i y') (b.val i y')
      (Order.shift_one_le hD).wk.wk Prf.hyp1 (Prf.impE rows.allOpen.wk.wk Prf.hyp0)
    have e := RationalFiniteSum.sum_succ (Γ := Δ) f i x'
    ipra_rw [e]
    change Δ ⊢[PRAAx] represents (add (sum f i x') (inst2 f i x')) (b.sum (succ i) y') D'
    apply ZT.derive
    rw [ZT.toZ_mul,ZB.toZ_sum_succ]
    simpa only [represents,ZT.toZ_mul,ZT.toZ_add] using ZT.toZ_eq h

theorem sum_normalize (f : PTm 2) (b : ZB) (N x y D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      represents (inst2 f (var 0) (Syn.shift x)) (b.val (var 0) (Syn.shift y)) (Syn.shift D))) :
    Γ ⊢[PRAAx] sum f N x ≐ normalize (b.sum N y) D :=
  represented_normalize _ _ _ hD (RationalFiniteSum.sum_well_formed f N x)
    (sum_represents f b N x y D hD rows)

theorem integer_mul_denominator_dvd (a z : PTm n) (h : Γ ⊢[PRAAx] denominatorOf a ≐ one) :
    Γ ⊢[PRAAx] dvd (denominatorOf (RationalArithmetic.multiply a z)) (denominatorOf z) :=
  dvd_congr ((congrMul h (.eqRefl _)).eqTrans (one_mul _))
    (RationalNormalForm.normalize_denominator_dvd _ _ (RationalArithmetic.product_denominator_positive a z))

theorem integer_mul_denominator_le (a z : PTm n) (h : Γ ⊢[PRAAx] denominatorOf a ≐ one) :
    Γ ⊢[PRAAx] le (denominatorOf (RationalArithmetic.multiply a z)) (denominatorOf z) :=
  dvd_le' (positive_form (denominator_positive _)) (integer_mul_denominator_dvd a z h)
    (positive_form (denominator_positive z))

/-- Per-index divisibility gives a common denominator for the reduced sum.
The second program may use different data from the first. -/
theorem sum_dvd (A B : PTm 2) (m x y : PTm n)
    (rows : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift m) ⟶
      dvd (denominatorOf (term A (var 0) (Syn.shift x)))
        (denominatorOf (term B (var 0) (Syn.shift y))))) :
    Γ ⊢[PRAAx] dvd (denominatorOf (sum A m x)) (denominator B m y) := by
  have h := RationalFiniteSum.denominator_positive (Γ := Γ) A m x
  refine dvd_trans' (positive_form (denominator_positive _)) (positive_form h) (RationalNormalForm.normalize_denominator_dvd _ _ h) ?_
  ipra_induct_upto m
  · ipra_rw [denominator_zero A,denominator_zero B]
    exact rem_one _
  · ipra_step [ih,hj]
    ipra_rw [denominator_succ A,denominator_succ B]
    exact dvd_mul_mul (positive_form (RationalFiniteSum.denominator_positive _ _ _))
      (positive_form (denominator_positive _)) ih (rows.allOpen.wk2.impE hj)

#print axioms integer_mul_denominator_le
#print axioms sum_dvd
#print axioms sum_normalize

end LeanProofs.IPRA.Analysis.RationalSignedCommonDenominator
