import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianJacobiGain

/-! # Turning an imaginary pivot into a real one

Use the convention ⟨u,v⟩ = ∑ conj(uᵣ)vᵣ. Multiplying the first
column by i makes the real pairing equal to the original imaginary
pairing. Every squared column length stays unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.GaussianJacobi

open_ipra
open GaussianMatrixEnergy (column entry_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open GaussianRationalMetric (qnormSq)
open GaussianRationalProductWitness (qnormSq_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply negative)
open RationalDivision (subtract rationalEq_of_eq rationalEq_trans)
open RationalFiniteSum (term termwiseEq sum_ext subst_sum subst_term)
open RationalMatrixAlgebra (isEq condVal condVal_one condVal_zero isEq_self isEq_of_ne)
open RationalScalarRing

variable {n : ℕ} {Γ : List (Fm PTm n)} {T m k i j r x : PTm n}

def quarter (u : PTm n) := pairT (negative (sndT u)) (fstT u)

def imagPair (u v : PTm n) :=
  subtract (multiply (fstT u) (sndT v)) (multiply (sndT u) (fstT v))

ipra_subst quarter
ipra_subst imagPair

theorem quarter_norm (u : PTm n) : Γ ⊢[PRAAx] rationalEq (qnormSq (quarter u)) (qnormSq u) := by
  apply derive
  ipra_scalar_norm [qnormSq,quarter]
  rw [exactEq (fst_pair _ _),exactEq (snd_pair _ _),value_neg]
  ring

theorem quarter_pair (u v : PTm n) :
    Γ ⊢[PRAAx] rationalEq (realPair (quarter u) v) (imagPair u v) := by
  apply derive
  ipra_scalar_norm [realPair,quarter,imagPair]
  rw [exactEq (fst_pair _ _),exactEq (snd_pair _ _),value_neg]
  ring

def phaseAt (T i r x : PTm n) :=
  let z := cell T r x
  condVal (isEq i x) (quarter z) z

ipra_subst phaseAt [subst_quarter,subst_cell]

private def phaseBody : PTm 3 :=
  phaseAt (fstT (var 2)) (sndT (var 2)) (var 0) (var 1)

def phase (T m k i : PTm n) := table phaseBody m k (pairT T i)

ipra_subst phase [subst_table]

theorem phase_at (T i : PTm n) (hr : Γ ⊢[PRAAx] lt r m) (hx : Γ ⊢[PRAAx] lt x k) :
    Γ ⊢[PRAAx] cell (phase T m k i) r x ≐ phaseAt T i r x := by
  ipra_table hr hx [phaseBody,subst_phaseAt]

theorem phase_first (T : PTm n) (hr : Γ ⊢[PRAAx] lt r m) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] cell (phase T m k i) r i ≐ quarter (cell T r i) :=
  (phase_at _ _ hr hi).eqTrans (condVal_one (isEq_self _))

theorem phase_other (T : PTm n) (hr : Γ ⊢[PRAAx] lt r m)
    (hx : Γ ⊢[PRAAx] lt x k) (hne : Γ ⊢[PRAAx] neg (i ≐ x)) :
    Γ ⊢[PRAAx] cell (phase T m k i) r x ≐ cell T r x :=
  (phase_at _ _ hr hx).eqTrans (condVal_zero (isEq_of_ne hne))

theorem phase_norm (T i : PTm n) (hr : Γ ⊢[PRAAx] lt r m) (hx : Γ ⊢[PRAAx] lt x k) :
    Γ ⊢[PRAAx] rationalEq (qnormSq (cell (phase T m k i) r x)) (qnormSq (cell T r x)) := by
  have e := phase_at T i hr hx
  ipra_cases (eq_or_ne i x) as [hit,miss] with [e]
  · exact rationalEq_trans (rationalEq_of_eq (qnormSq_congr (e.eqTrans (condVal_one
      (RationalMatrixAlgebra.isEq_of_eq hit))))) (quarter_norm _)
  · exact rationalEq_of_eq (qnormSq_congr (e.eqTrans (condVal_zero (isEq_of_ne miss))))

theorem phase_column (T m i : PTm n) (hx : Γ ⊢[PRAAx] lt x k) :
    Γ ⊢[PRAAx] column (phase T m k i) m x ≐ column T m x := by
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hr] with [hx] using [subst_rationalEq,subst_term,subst_phase]
  exact rationalEq_trans (rationalEq_of_eq (entry_at _ _ _))
    (rationalEq_trans (phase_norm _ _ hr hx) (rationalEq_of_eq (entry_at _ _ _).eqSymm))

def imagBody : PTm 2 :=
  let t := fstT (var 1)
  let ij := sndT (var 1)
  imagPair (cell t (var 0) (fstT ij)) (cell t (var 0) (sndT ij))

def imagCross (T m i j : PTm n) := RationalFiniteSum.sum imagBody m (pairT T (pairT i j))

ipra_subst imagCross [subst_sum]

theorem imag_at (T i j r : PTm n) :
    Γ ⊢[PRAAx] term imagBody r (pairT T (pairT i j)) ≐ imagPair (cell T r i) (cell T r j) := by
  simp only [term,imagBody,inst2,subst_imagPair,subst_cell,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_imagPair,subst_cell]

theorem phase_cross (T m : PTm n) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k)
    (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] cross (phase T m k i) m i j ≐ imagCross T m i j := by
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hr] with [hi,hj,hne] using [subst_rationalEq,subst_term,subst_phase]
  have eq := realPair_congr (phase_first (Syn.shift T) hr hi) (phase_other (Syn.shift T) hr hj hne)
  exact rationalEq_trans (rationalEq_of_eq ((cross_at _ _ _ _).eqTrans eq))
    (rationalEq_trans (quarter_pair _ _) (rationalEq_of_eq (imag_at _ _ _ _).eqSymm))

#print axioms subst_quarter
#print axioms subst_imagPair
#print axioms subst_phaseAt
#print axioms subst_phase
#print axioms subst_imagCross
#print axioms quarter_norm
#print axioms quarter_pair
#print axioms phase_at
#print axioms phase_first
#print axioms phase_other
#print axioms phase_norm
#print axioms phase_column
#print axioms imag_at
#print axioms phase_cross

end LeanProofs.IPRA.Analysis.GaussianJacobi
