import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderTwistColumnGuards
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums

/-! Finite quadratic progression projection using the original generated
character columns of the product modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 150000
set_option pp.maxSteps 2000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTwistColumnFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.GaussLemma (rb)
open LeanProofs.IPRA.AnalyticNumberTheory.PowerResidue (inv)
open StandardGaussianFiniteFolds (naturalPoint)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open GeneratedExponentTables (count subst_count)
open GaussianRationalHorner (qmul qzero canonical subst_qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalRiemannRefinement (sum_distance termsDistance)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open RetainedCharacterColumn (characterColumn columnData columnBody)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RetainedCharacterColumnCancellation (relativeColumnPrecision)
open PrimeRemainderTwistColumnGuards (signedFiberWeight weighted_inverse_column signed_fiber_at_residue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def columnInput (x q d p : PTm n) : PTm n := pairT (pairT q d) (pairT x p)

private def referenceAt (positive : Bool) (j q d : PTm n) : PTm n :=
  qmul (naturalPoint (signedFiberWeight positive j q d)) (naturalPoint (succ (count (q*d))))

private def observedAt (positive : Bool) (j x q d p : PTm n) : PTm n :=
  qmul (naturalPoint (signedFiberWeight positive j q d)) (characterColumn (q*d) p (x*inv j (q*d)))

private theorem subst_fiberWeight {m : ℕ} (σ : Fin n → PTm m) (positive : Bool) (j q d : PTm n) :
    Syn.subst σ (signedFiberWeight positive j q d) =
      signedFiberWeight positive (Syn.subst σ j) (Syn.subst σ q) (Syn.subst σ d) := by
  cases positive <;> simp only [signedFiberWeight,PTm.subst_mul,subst_eqb,subst_ex2,subst_ap2,PTm.subst_succ,
    PTm.subst_zero,subst_inst2,Bool.false_eq_true,if_false,if_true]

private theorem subst_inverse {m : ℕ} (σ : Fin n → PTm m) (g Q : PTm n) :
    Syn.subst σ (inv g Q) = inv (Syn.subst σ g) (Syn.subst σ Q) := by
  simp only [PowerResidue.inv,PowerResidue.bC,PowerResidue.bS,PowerResidue.bT,Bezout.subst_cur,
    PTm.subst_mul,PTm.subst_add,PTm.subst_monus,subst_eqb,subst_ex2,PTm.subst_pred,PTm.subst_succ,
    PTm.subst_zero,one]

private theorem subst_characterColumn {m : ℕ} (σ : Fin n → PTm m) (Q p x : PTm n) :
    Syn.subst σ (characterColumn Q p x) =
      characterColumn (Syn.subst σ Q) (Syn.subst σ p) (Syn.subst σ x) := by
  simp only [characterColumn,columnData,GaussianRationalHorner.subst_qadd,subst_naturalPoint,subst_eqb,
    subst_ex2,subst_sum,subst_count,subst_pairT,PTm.subst_succ,PTm.subst_zero]

private theorem subst_observedAt {m : ℕ} (σ : Fin n → PTm m) (positive : Bool) (j x q d p : PTm n) :
    Syn.subst σ (observedAt positive j x q d p) =
      observedAt positive (Syn.subst σ j) (Syn.subst σ x) (Syn.subst σ q) (Syn.subst σ d) (Syn.subst σ p) := by
  simp only [observedAt,subst_qmul,subst_fiberWeight,subst_characterColumn,subst_inverse,subst_naturalPoint,PTm.subst_mul]

private theorem subst_referenceAt {m : ℕ} (σ : Fin n → PTm m) (positive : Bool) (j q d : PTm n) :
    Syn.subst σ (referenceAt positive j q d) =
      referenceAt positive (Syn.subst σ j) (Syn.subst σ q) (Syn.subst σ d) := by
  simp only [referenceAt,subst_qmul,subst_fiberWeight,subst_count,subst_naturalPoint,PTm.subst_mul,PTm.subst_succ]
ipra_subst columnInput [subst_pairT]

/-- Actual generated columns, multiplied by their signed source bit. -/
def observedBody (positive : Bool) : PTm 2 :=
  observedAt positive (var 0) (fstT (sndT (var 1))) (fstT (fstT (var 1))) (sndT (fstT (var 1))) (sndT (sndT (var 1)))

/-- Canonical values selected by the reference delta. -/
def referenceBody (positive : Bool) : PTm 2 :=
  referenceAt positive (var 0) (fstT (fstT (var 1))) (sndT (fstT (var 1)))

private theorem observed_read (positive : Bool) (i x q d p : PTm n) :
    Γ ⊢[PRAAx] inst2 (observedBody positive) i (columnInput x q d p) ≐ observedAt positive i x q d p := by
  let y := columnInput x q d p
  simp only [observedBody,inst2,subst_observedAt,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  change Γ ⊢[PRAAx] observedAt positive i (fstT (sndT y)) (fstT (fstT y)) (sndT (fstT y)) (sndT (sndT y)) ≐ _
  have left : Γ ⊢[PRAAx] fstT y ≐ pairT q d := fst_pair (pairT q d) (pairT x p)
  have right : Γ ⊢[PRAAx] sndT y ≐ pairT x p := snd_pair (pairT q d) (pairT x p)
  have qRead := (congrFst left).eqTrans (fst_pair q d)
  have dRead := (congrSnd left).eqTrans (snd_pair q d)
  have xRead := (congrFst right).eqTrans (fst_pair x p)
  have pRead := (congrSnd right).eqTrans (snd_pair x p)
  ipra_congr (observedAt positive (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl i,xRead,qRead,dRead,pRead] using [subst_observedAt]

private theorem reference_read (positive : Bool) (i x q d p : PTm n) :
    Γ ⊢[PRAAx] inst2 (referenceBody positive) i (columnInput x q d p) ≐ referenceAt positive i q d := by
  let y := columnInput x q d p
  simp only [referenceBody,inst2,subst_referenceAt,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  change Γ ⊢[PRAAx] referenceAt positive i (fstT (fstT y)) (sndT (fstT y)) ≐ _
  have left : Γ ⊢[PRAAx] fstT y ≐ pairT q d := fst_pair (pairT q d) (pairT x p)
  have qRead := (congrFst left).eqTrans (fst_pair q d)
  have dRead := (congrSnd left).eqTrans (snd_pair q d)
  ipra_congr (referenceAt positive (var 0) (var 1) (var 2) : PTm 3)
    with [.eqRefl i,qRead,dRead] using [subst_referenceAt]

private theorem split_delta_product (z j C w : PTm n) :
    Γ ⊢[PRAAx] qmul (naturalPoint w) (naturalPoint (C*eqb z j)) ≐
      qmul (delta z j) (qmul (naturalPoint w) (naturalPoint C)) := by
  refine (eq_or_ne z j).orE ?_ ?_
  · have z1 := eqb_of_eq (Prf.hyp0 : (z ≐ j)::Γ ⊢[PRAAx] z ≐ j)
    have naturalEq : (z ≐ j)::Γ ⊢[PRAAx] naturalPoint (C*eqb z j) ≐ naturalPoint C := by
      ipra_congr (naturalPoint (var 0) : PTm 1)
        with [(congrMul (.eqRefl _) z1).eqTrans (Common.mul_one_right C)] using [subst_naturalPoint]
    have target := delta_equal z j (Prf.hyp0 : (z ≐ j)::Γ ⊢[PRAAx] z ≐ j)
    let r := qmul (naturalPoint w) (naturalPoint C)
    have oneLeft : (z ≐ j)::Γ ⊢[PRAAx] qmul GaussianRationalSyntheticDivision.qone r ≐ r :=
      (GaussianRationalFiniteProduct.raw_one_left r).eqTrans
        (GaussianTranslatedNonconstant.recode_eq r (GaussianRationalHorner.qmul_canonical _ _))
    exact (qmul_congr (.eqRefl _) naturalEq).eqTrans (((qmul_congr target (.eqRefl _)).eqTrans oneLeft).eqSymm)
  · let Δ := neg (z ≐ j)::Γ
    have ze : Δ ⊢[PRAAx] naturalPoint (C*eqb z j) ≐ qzero := by
      have e : Δ ⊢[PRAAx] naturalPoint (C*eqb z j) ≐ naturalPoint zero := by
        ipra_congr (naturalPoint (var 0) : PTm 1)
          with [(congrMul (.eqRefl _) (eqb_of_ne Prf.hyp0)).eqTrans (mul_zero C)] using [subst_naturalPoint]
      exact e.eqTrans (by simp only [naturalPoint]; exact .eqRefl _)
    exact ((qmul_congr (.eqRefl _) ze).eqTrans (qmul_zero_right _)).eqTrans
      ((qmul_congr (delta_unequal z j Prf.hyp0) (.eqRefl _)).eqTrans (qmul_zero_left _)).eqSymm

open GaussianRationalMatrixFiniteSums (delta_body_at sum_delta_canonical)
open GaussianCoefficientNameBounds (unit_positive)

/-- Sum the actual signed quadratic residue rows against the original
generated columns. The exact reference is obtained by selecting the
single original product residue. -/
theorem signed_coefficient_projection (positive : Bool) (x q d p s : PTm n)
    (hx : Γ ⊢[PRAAx] le one x) (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] le one d)
    (hQ : Γ ⊢[PRAAx] le two (q*d))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision (q*d) s)) p) :
    let Q := q*d
    let C := succ (count Q)
    let w := eqb (rem x q) (rem one q)*inst2 (if positive then quadP else quadM) x d
    Γ ⊢[PRAAx] distanceBounded (sum (observedBody positive) Q (columnInput x q d p))
      (qmul (naturalPoint w) (naturalPoint C)) (Q*C) (pw two s) := by
  intro Q C w
  let y := columnInput x q d p
  let z := rem x Q
  let f := observedBody positive
  let g := referenceBody positive
  have zIn : Γ ⊢[PRAAx] lt z Q := Euler.rem_lt hQ x
  have rows : Γ ⊢[PRAAx] termsDistance f (GaussianRationalMatrixFiniteSums.deltaBody g) Q y (pairT z y) C (pw two s) := by
    refine .allI (.impI ?_)
    let i : PTm (n+1) := var 0
    let X := Syn.shift x
    let A := Syn.shift q
    let B := Syn.shift d
    let P := Syn.shift p
    let S := Syn.shift s
    let Y := columnInput X A B P
    let Δ := lt i (Syn.shift Q)::Γ.map Fm.shift
    have readY : Syn.shift y = Y := by simp only [Y,y,X,A,B,P,Syn.shift,subst_columnInput]
    have readZ : Syn.shift z = rem X (A*B) := by simp only [z,Q,X,A,B,Syn.shift,subst_ap2,PTm.subst_mul]
    have atQ : Δ ⊢[PRAAx] le two (A*B) := by
      simpa only [A,B,Q,Syn.shift,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,one,two] using (Order.shift_le hQ).wk
    have atX : Δ ⊢[PRAAx] le one X := (Order.shift_one_le hx).wk
    have atI : Δ ⊢[PRAAx] lt i (A*B) := by
      simpa only [Δ,A,B,Q,Syn.shift,PTm.subst_mul] using (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift Q))
    have atP : Δ ⊢[PRAAx] le (phasePrecisionFloor (relativeColumnPrecision (A*B) S)) P := by
      simpa only [P,S,A,B,Syn.shift,PTm.subst_mul,CharacterRootPhaseCutoffs.subst_phasePrecisionFloor,
        RetainedCharacterColumnCancellation.subst_relativeColumnPrecision] using (Order.shift_le hp).wk
    have left := observed_read (Γ := Δ) positive i X A B P
    have right := (delta_body_at (Γ := Δ) g (rem X (A*B)) i Y).eqTrans
      (qmul_congr (.eqRefl _) (reference_read (Γ := Δ) positive i X A B P))
    have target := split_delta_product (Γ := Δ) (rem X (A*B)) i (succ (count (A*B))) (signedFiberWeight positive i A B)
    have atRow := weighted_inverse_column positive X i A B P S atX atQ atI atP
    have out : Δ ⊢[PRAAx] distanceBounded (inst2 f i Y)
        (inst2 (GaussianRationalMatrixFiniteSums.deltaBody g) i (pairT (rem X (A*B)) Y))
        (succ (count (A*B))) (pw two S) :=
      distance_congr left.eqSymm (target.eqTrans right.eqSymm) (.eqRefl _) (.eqRefl _) atRow
    rw [show Syn.shift (pairT z y) = pairT (rem X (A*B)) Y by
      rw [show Syn.shift (pairT z y) = pairT (Syn.shift z) (Syn.shift y) from subst_pairT _ z y,readZ,readY],
      readY]
    simpa only [Δ,C,A,B,Q,S,Syn.shift,subst_count,PTm.subst_succ,PTm.subst_mul,subst_ap2,
      one,two,PTm.subst_zero] using out
  have fold := sum_distance f (GaussianRationalMatrixFiniteSums.deltaBody g) Q y (pairT z y) C (pw two s) (unit_positive s) rows
  have value : Γ ⊢[PRAAx] canonical (referenceAt positive z q d) :=
    GaussianRationalHorner.qmul_canonical _ _
  have canonicalRef : Γ ⊢[PRAAx] canonical (inst2 g z y) :=
    GaussianRationalHorner.canonical_congr (reference_read positive z x q d p) value
  have selected := (sum_delta_canonical g Q z y zIn canonicalRef).eqTrans (reference_read positive z x q d p)
  have weightEq : Γ ⊢[PRAAx] naturalPoint (signedFiberWeight positive z q d) ≐ naturalPoint w := by
    ipra_congr (naturalPoint (var 0) : PTm 1)
      with [signed_fiber_at_residue positive x q d hx hq hd] using [subst_naturalPoint]
  exact distance_congr (.eqRefl _) (selected.eqTrans (qmul_congr weightEq (.eqRefl _)))
    (.eqRefl _) (.eqRefl _) fold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderTwistColumnFold
