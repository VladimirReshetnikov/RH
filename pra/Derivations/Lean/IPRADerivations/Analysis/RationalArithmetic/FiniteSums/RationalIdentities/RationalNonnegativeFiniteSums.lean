import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalFiniteCauchySchwarz
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumSegments
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.BinderTactics

/-! Finite rational sums of nonnegative rows and their prefix order. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalNonnegativeFiniteSums

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_multiply subst_natCode add_monotone)
open RationalArgmin (rationalLE rationalLE_congr reflexive)
open RationalConvexSecants (nonnegative)
open RationalFiniteSum (sum sum_well_formed)
open RationalFiniteCauchySchwarz (nonnegativeRows)
open RationalSumConstants (sum_nat_codes)
open RationalSumSegments (sum_congr split)
open RationalReciprocalPowerTail (add_zero_right)
open RationalArithmetic (add multiply order_of_representations)
open RationalSupMetric (numeratorOf denominatorOf)
open GaussianRationalFiniteProduct (offset_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sum_nonnegative (f : PTm 2) (N x : PTm n) (rows : Γ ⊢[PRAAx] nonnegativeRows f N x) :
    Γ ⊢[PRAAx] nonnegative (sum f N x) := by
  let zeroBody : PTm 2 := natCode (var 1)
  have zeroRead : Γ ⊢[PRAAx] sum zeroBody N zero ≐ natCode zero :=
    (sum_nat_codes (var 1) N zero).eqTrans (natCode_congr ((sum_const_param N zero).eqTrans (mul_zero _)))
  have order : Γ ⊢[PRAAx] rationalLE (sum zeroBody N zero) (sum f N x) := by
    ipra_qsum_congr [hi]
    have read := Prf.impE rows.allOpen.wk hi
    simpa only [RationalFiniteSum.term, zeroBody, inst2, subst_natCode, Syn.subst_var,
      Matrix.cons_val_one, Matrix.cons_val_zero, Syn.shift, nonnegative] using read
  exact rationalLE_congr zeroRead (.eqRefl _) order

/-- A prefix of a finite positive-row fold is bounded by the full fold. -/
theorem prefix_le (f : PTm 2) (D X x : PTm n) (hD : Γ ⊢[PRAAx] le D X)
    (rows : Γ ⊢[PRAAx] nonnegativeRows f X x) :
    Γ ⊢[PRAAx] rationalLE (sum f D x) (sum f X x) := by
  let L := monus X D
  let tail := sum (offB f) L (pairT D x)
  have endpoint := eq_add_of_le hD
  have shift_under_binder (t : PTm n) :
      Syn.subst (Syn.up (fun j : Fin n => (var j.succ : PTm (n+1)))) (Syn.shift t) =
        Syn.shift (Syn.shift t) := by
    rw [Syn.subst_shift]
    simp only [Syn.up_succ]
    exact (Syn.shift_subst (fun j : Fin n => (var j.succ : PTm (n+1))) t).symm
  have shifted : Γ.map Fm.shift ⊢[PRAAx] nonnegativeRows f (Syn.shift X) (Syn.shift x) := by
    simpa only [nonnegativeRows, nonnegative, Fm.shift, Fm.subst_all, Fm.subst_imp, lt, subst_le, PTm.subst_succ,
      RationalArgmin.subst_rationalLE, subst_natCode, PTm.subst_zero, subst_inst2,
      Syn.subst_var, Syn.up_zero, shift_under_binder] using rows.shift
  have rest : Γ ⊢[PRAAx] nonnegative tail := by
    apply sum_nonnegative
    unfold nonnegativeRows
    ipra_enter [hi] with [endpoint] using [L, subst_pairT]
    let d := Syn.shift D
    let e := Syn.shift X
    let Δ := lt (var 0) (monus e d) :: Γ.map Fm.shift
    have index : Δ ⊢[PRAAx] lt (d+var 0) e :=
      le_congr (add_succ d (var 0)) endpoint.eqSymm (add_le_add_left d hi)
    have atIndex : Δ ⊢[PRAAx] lt (d+var 0) e ⟶ nonnegative (inst2 f (d+var 0) (Syn.shift x)) := by
      simpa only [nonnegativeRows, nonnegative, Fm.subst_imp, RationalArgmin.subst_rationalLE, lt, subst_le, PTm.subst_succ,
        subst_inst2, subst_natCode, PTm.subst_zero, Syn.subst_var, Syn.subst_inst_shift, Syn.inst_zero, Δ, e]
        using (shifted.wk (ψ := lt (var 0) (monus e d))).allE (d+var 0)
    have seen := offset_at (Γ := Δ) f d (var 0) (Syn.shift x)
    exact rationalLE_congr (.eqRefl _) seen.eqSymm (atIndex.impE index)
  have combined : Γ ⊢[PRAAx] sum f X x ≐ add (sum f D x) tail :=
    (sum_congr f endpoint (.eqRefl _)).eqTrans (split f D L x)
  exact rationalLE_congr (add_zero_right _ (sum_well_formed _ _ _)) combined.eqSymm
    (add_monotone _ _ _ _ (reflexive (sum f D x)) rest)

/-- Nonnegative rational values are closed under multiplication. -/
theorem product_nonnegative (a b : PTm n) (ha : Γ ⊢[PRAAx] nonnegative a)
    (hb : Γ ⊢[PRAAx] nonnegative b) : Γ ⊢[PRAAx] nonnegative (multiply a b) := by
  let z := natCode (zero : PTm n)
  have sign := GaussianRationalL1.nonnegative_of_lower z a (GaussianRationalSyntheticBounds.natCode_nonnegative zero) ha
  have ord := RationalAlgebra.multiply_monotone₂ z z a b
    (GaussianRationalSyntheticBounds.natCode_nonnegative zero) sign ha hb
  exact rationalLE_congr ((natCode_multiply zero zero).eqTrans (natCode_congr (mul_zero zero)))
    (.eqRefl _) ord

private theorem le_zero_add (v : PTm n) : Γ ⊢[PRAAx] rationalLE v (add (natCode zero) v) := by
  let Z := natCode (zero : PTm n)
  let a := numeratorOf v
  let D := denominatorOf v
  have raw := RationalRepresentations.represents_self (Γ := Γ) v
  have repr := RationalRepresentations.represents_add Z v (ZT.ofNat zero) a one D
    (GaussianRationalSyntheticBounds.natCode_represents zero) raw
  have added : Γ ⊢[PRAAx] RationalArithmetic.represents (add Z v) a D := by
    apply GaussianRationalHorner.scalar_congr (.eqRefl _) ?_ (one_mul D) repr
    apply ZT.derive
    simp only [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, IPRA.Q.mk_zero, IPRA.Q.mk_one,
      map_zero, map_one]
    ring
  have hD := RationalArgmin.denominator_positive (Γ := Γ) v
  exact order_of_representations _ _ a a D D raw added hD hD (le_refl _)

/-- Any contiguous segment of a finite nonnegative fold is bounded
by the full fold, including a segment that starts beyond index zero. -/
theorem segment_le (f : PTm 2) (a L N x : PTm n) (inside : Γ ⊢[PRAAx] le (a+L) N)
    (rows : Γ ⊢[PRAAx] nonnegativeRows f N x) :
    Γ ⊢[PRAAx] rationalLE (sum (offB f) L (pairT a x)) (sum f N x) := by
  let part := sum (offB f) L (pairT a x)
  let before := sum f a x
  have start := le_trans (le_add_right a L) inside
  have positive : Γ ⊢[PRAAx] nonnegative before := by
    apply sum_nonnegative
    unfold nonnegativeRows
    ipra_enter [hi] with [start]
    exact Prf.impE rows.allOpen.wk (lt_of_lt_of_le hi start)
  have included := RationalArgmin.transitive (le_zero_add part)
    (add_monotone _ _ _ _ positive (reflexive part))
  exact RationalArgmin.transitive (rationalLE_congr (.eqRefl _) (split f a L x).eqSymm included)
    (prefix_le f (a+L) N x inside rows)

/-- Each literal entry is bounded by the finite sum of nonnegative entries. -/
theorem entry_le_sum (f : PTm 2) (i N x : PTm n) (hi : Γ ⊢[PRAAx] lt i N)
    (rows : Γ ⊢[PRAAx] nonnegativeRows f N x) :
    Γ ⊢[PRAAx] rationalLE (inst2 f i x) (sum f N x) := by
  let v := inst2 f i x
  let s := sum f i x
  have before : Γ ⊢[PRAAx] nonnegative s := by
    apply sum_nonnegative
    unfold nonnegativeRows
    ipra_enter [hj] with [hi]
    exact Prf.impE rows.allOpen.wk (lt_of_lt_of_le hj (le_of_lt hi))
  have step : Γ ⊢[PRAAx] sum f (succ i) x ≐ add s v := RationalFiniteSum.sum_succ f i x
  have added : Γ ⊢[PRAAx] rationalLE v (add s v) :=
    RationalArgmin.transitive (le_zero_add v) (add_monotone _ _ _ _ before (reflexive v))
  exact RationalArgmin.transitive (rationalLE_congr (.eqRefl _) step.eqSymm added)
    (prefix_le f (succ i) N x hi rows)

#print axioms sum_nonnegative
#print axioms prefix_le
#print axioms segment_le
#print axioms entry_le_sum
#print axioms product_nonnegative

end LeanProofs.IPRA.Analysis.RationalNonnegativeFiniteSums
